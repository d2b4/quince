(** One linear self-attention layer takes one step of gradient descent.
    Tokens are pairs [e = (x, y)] in [Fin (nx + ny)], built by
    [fin_app]. A linear self-attention layer with key, query and value
    matrices [W_K], [W_Q], [W_V] and projection [P] maps a token [z] to
    [z + P Σ_{i<N} ⟨W_K e_i, W_Q z⟩ W_V e_i] ([lsa]), the keys and
    values taken from the [N] context tokens only. With von Oswald et
    al.'s block weights ([block]) [W_K = W_Q = [[I, 0], [0, 0]]]
    ([icl_key]), [W_V = [[0, 0], [W_0, -I]]] ([icl_value]) and
    [P = (η/N) I], every token [(x, y)] goes to [(x, y - ΔW x)]
    ([lsa_gd_step], their Proposition 1), where [ΔW = -η ∇L(W_0)]
    ([icl_delta]) is one gradient step on
    [L(W) = (1/N) Σ_i ½ ‖W x_i - y_i‖²] ([icl_loss], whose gradient
    [(1/N) Σ_i (W x_i - y_i) x_iᵀ] is [icl_loss_grad]). With the test
    token's [y] set to [-W_0 x], minus the updated [y] is the
    prediction [(W_0 + ΔW) x] ([lsa_readout]).

    The step holds for every projection [P = c I] with [ΔW] scaled by
    [c] ([lsa_step]); [P = (η/N) I] is the paper's choice, and at
    [N = 0] the identity holds with [η/0] whatever that real is.

    Written here, following von Oswald et al., *Transformers Learn
    In-Context by Gradient Descent*, ICML 2023, arXiv 2212.07677v2,
    the loss (2) and step (3) (p. 3), Proposition 1 and "Reading out
    predictions" (p. 4), and Appendix A.1, (6)-(8) (p. 13). The paper
    writes the loss as [(1/2N) Σ_i ‖W x_i - y_i‖²] and its sums over
    [i = 1, …, N]; here they run over [i < N].

    Contents:
    1. Block matrices and vectors
    2. The linear self-attention layer
    3. The loss and its gradient
    4. Proposition 1
    5. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations RangeSum FinBlocks CRingTactic.
From Quince.Reals Require Import Axioms Laws.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct BlockVector.
From Quince.LinearAlgebra Require Import MatrixApplyLinear.
From Quince.Analysis Require Import Gradient.
From Quince.Tensor Require Import TensorArray ArrayGradient.
From Quince.DeepLearning Require Import LinearAttention.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section InContext.
  Context `{ua : Univalence}.

  (** * 1. Block matrices and vectors *)

  Lemma fin_app_plus {a b : nat} (u u' : fvec (R := R) a) (v v' : fvec (R := R) b)
    : fin_app a b u v + fin_app a b u' v' = fin_app a b (u + u') (v + v').
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - change (fin_app a b u v (fin_l a b i) + fin_app a b u' v' (fin_l a b i)
              = fin_app a b (u + u') (v + v') (fin_l a b i)).
      rewrite !fin_app_l. reflexivity.
    - change (fin_app a b u v (fin_r a b j) + fin_app a b u' v' (fin_r a b j)
              = fin_app a b (u + u') (v + v') (fin_r a b j)).
      rewrite !fin_app_r. reflexivity.
  Qed.

  Lemma fin_app_scalar {a b : nat} (c : R) (u : fvec (R := R) a) (v : fvec (R := R) b)
    : scalar c (fin_app a b u v) = fin_app a b (scalar c u) (scalar c v).
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - change (c * fin_app a b u v (fin_l a b i)
              = fin_app a b (scalar c u) (scalar c v) (fin_l a b i)).
      rewrite !fin_app_l. reflexivity.
    - change (c * fin_app a b u v (fin_r a b j)
              = fin_app a b (scalar c u) (scalar c v) (fin_r a b j)).
      rewrite !fin_app_r. reflexivity.
  Qed.

  Lemma fin_app_zero {a b : nat} : fin_app a b (0 : fvec (R := R) a) (0 : fvec (R := R) b) = 0.
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - exact (fin_app_l a b _ _ i).
    - exact (fin_app_r a b _ _ j).
  Qed.

  (** The square matrix of side [a + b] with blocks [[A, B], [C, D]]. *)
  Definition block {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) : matrix (a + b) (a + b)
    := fin_app a b (fun i => fin_app a b (A i) (B i)) (fun j => fin_app a b (C j) (D j)).

  (** A block matrix against a vector in two blocks. *)
  Lemma block_apply {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) (u : fvec (R := R) a)
    (v : fvec (R := R) b)
    : matrix_apply (block A B C D) (fin_app a b u v)
      = fin_app a b (matrix_apply A u + matrix_apply B v) (matrix_apply C u + matrix_apply D v).
  Proof.
    apply path_forall; refine (fin_split_ind a b _ (fun i => _) (fun j => _)).
    - change (dot (block A B C D (fin_l a b i)) (fin_app a b u v)
              = fin_app a b (matrix_apply A u + matrix_apply B v)
                  (matrix_apply C u + matrix_apply D v) (fin_l a b i)).
      unfold block. rewrite !fin_app_l, dot_app. reflexivity.
    - change (dot (block A B C D (fin_r a b j)) (fin_app a b u v)
              = fin_app a b (matrix_apply A u + matrix_apply B v)
                  (matrix_apply C u + matrix_apply D v) (fin_r a b j)).
      unfold block. rewrite !fin_app_r, dot_app. reflexivity.
  Qed.

  (** * 2. The linear self-attention layer *)

  (** One head of linear self-attention, softmax omitted, keys and values
      from the context tokens [e i], [i < N] (their (6), p. 13):
      [z ↦ z + P Σ_i ⟨W_K e_i, W_Q z⟩ W_V e_i]. *)
  Definition lsa {d : nat} (WK WQ WV P : matrix (R := R) d d) (e : nat -> fvec (R := R) d)
    (N : nat) (z : fvec d) : fvec d
    := z + matrix_apply P (lin_attn (fun i => matrix_apply WK (e i))
                             (fun i => matrix_apply WV (e i)) N (matrix_apply WQ z)).

  (** Appendix A.1's weights: [W_K = W_Q = [[I, 0], [0, 0]]] ... *)
  Definition icl_key (nx ny : nat) : matrix (R := R) (nx + ny) (nx + ny)
    := block (identity_matrix nx) 0 0 0.

  (** ... and [W_V = [[0, 0], [W_0, -I]]]. *)
  Definition icl_value {nx ny : nat} (W0 : matrix (R := R) ny nx)
    : matrix (R := R) (nx + ny) (nx + ny)
    := block 0 0 W0 (- identity_matrix ny).

  (** Keys [(x_i, 0)] and values [(0, d_i)] against a query [(x, 0)]. *)
  Lemma lin_attn_blocks {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (dlt : nat -> fvec (R := R) ny) (N : nat) (xz : fvec (R := R) nx)
    : lin_attn (fun i => fin_app nx ny (x i) 0) (fun i => fin_app nx ny 0 (dlt i)) N
        (fin_app nx ny xz 0)
      = fin_app nx ny 0 (lin_attn x dlt N xz).
  Proof.
    induction N as [|N IH]; [exact fin_app_zero^|].
    change (lin_attn (fun i => fin_app nx ny (x i) 0) (fun i => fin_app nx ny 0 (dlt i)) N
              (fin_app nx ny xz 0)
            + scalar (dot (fin_app nx ny (x N) 0) (fin_app nx ny xz 0)) (fin_app nx ny 0 (dlt N))
            = fin_app nx ny 0 (lin_attn x dlt N xz + scalar (dot (x N) xz) (dlt N))).
    rewrite IH, dot_app, dot_zero_l, fin_app_scalar, fin_app_plus.
    apply ap011; apply path_forall; intro l.
    - change (0 + (dot (x N) xz + 0) * 0 = (0 : R)). cring_paths.
    - change (lin_attn x dlt N xz l + (dot (x N) xz + 0) * dlt N l
              = lin_attn x dlt N xz l + dot (x N) xz * dlt N l).
      cring_paths.
  Qed.

  Lemma icl_key_apply {nx ny : nat} (u : fvec (R := R) nx) (v : fvec (R := R) ny)
    : matrix_apply (icl_key nx ny) (fin_app nx ny u v) = fin_app nx ny u 0.
  Proof.
    unfold icl_key. rewrite block_apply, matrix_apply_identity, !matrix_apply_mat_zero.
    apply ap011; apply path_forall; intro l.
    - change (u l + 0 = u l). cring_paths.
    - change ((0 : R) + 0 = 0). cring_paths.
  Qed.

  Lemma icl_value_apply {nx ny : nat} (W0 : matrix (R := R) ny nx) (u : fvec (R := R) nx)
    (v : fvec (R := R) ny)
    : matrix_apply (icl_value W0) (fin_app nx ny u v) = fin_app nx ny 0 (matrix_apply W0 u - v).
  Proof.
    unfold icl_value. rewrite block_apply, matrix_apply_mat_neg, matrix_apply_identity,
      !matrix_apply_mat_zero.
    apply ap011; apply path_forall; intro l.
    - change ((0 : R) + 0 = 0). cring_paths.
    - reflexivity.
  Qed.

  (** The layer with [P = c I] moves [(x, y)] to [(x, y - ΔW x)], for
      [ΔW = -c Σ_i (W_0 x_i - y_i) x_iᵀ]. *)
  Theorem lsa_step {nx ny : nat} (x : nat -> fvec (R := R) nx) (y : nat -> fvec (R := R) ny)
    (N : nat) (W0 : matrix (R := R) ny nx) (c : R) (xz : fvec (R := R) nx)
    (yz : fvec (R := R) ny)
    : lsa (icl_key nx ny) (icl_key nx ny) (icl_value W0) (scalar c (identity_matrix (nx + ny)))
          (fun i => fin_app nx ny (x i) (y i)) N (fin_app nx ny xz yz)
      = fin_app nx ny xz
          (yz - matrix_apply (scalar (- c)
                  (sum_range (fun i => outer (matrix_apply W0 (x i) - y i) (x i)) N)) xz).
  Proof.
    unfold lsa. cbv beta. rewrite icl_key_apply.
    rewrite (path_forall _ _ (fun i => icl_key_apply (x i) (y i))).
    rewrite (path_forall _ _ (fun i => icl_value_apply W0 (x i) (y i))).
    rewrite lin_attn_blocks, matrix_apply_mat_scalar, matrix_apply_identity, fin_app_scalar,
      fin_app_plus, matrix_apply_mat_scalar, outer_sum_attn.
    apply ap011; apply path_forall; intro l.
    - change (xz l + c * 0 = xz l). cring_paths.
    - set (L := lin_attn x (fun i => matrix_apply W0 (x i) - y i) N xz).
      change (yz l + c * L l = yz l - (- c * L l)). cring_paths.
  Qed.

  (** * 3. The loss and its gradient *)

  (** A sum of functions has the sum of their gradients. *)
  Lemma array_grad_sum_range `{lem : ExcludedMiddle} {s : list nat}
    (f : nat -> tensor_array (R := R) s -> R) (G : nat -> tensor_array (R := R) s)
    (a : tensor_array (R := R) s) (N : nat) (h : forall i, HasArrayGradientAt (f i) a (G i))
    : HasArrayGradientAt (fun V => sum_range (fun i => f i V) N) a (sum_range G N).
  Proof.
    induction N as [|N IH].
    - exact (grad_const 0 (array_flat a)).
    - exact (grad_plus _ _ _ _ _ IH (h N)).
  Qed.

  Lemma array_of_matrix_sum_range {m n : nat} (A : nat -> matrix (R := R) m n) (N : nat)
    : array_of_matrix (sum_range A N) = sum_range (fun i => array_of_matrix (A i)) N.
  Proof.
    induction N as [|N IH]; [reflexivity|].
    exact (ap (fun B => B + array_of_matrix (A N)) IH).
  Qed.

  (** Their (2): [L(W) = (1/N) Σ_i ½ ‖W x_i - y_i‖²], with [W] as an array. *)
  Definition icl_loss `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W : tensor_array (R := R) (ny :: nx :: nil)) : R
    := / INR N * sum_range (fun i => / 2 * dot (matrix_apply (matrix_of_array W) (x i) - y i)
                                               (matrix_apply (matrix_of_array W) (x i) - y i)) N.

  (** The gradient in their (3): [(1/N) Σ_i (W x_i - y_i) x_iᵀ]. *)
  Definition icl_grad `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W : matrix (R := R) ny nx) : matrix ny nx
    := scalar (/ INR N) (sum_range (fun i => outer (matrix_apply W (x i) - y i) (x i)) N).

  Theorem icl_loss_grad `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W : tensor_array (R := R) (ny :: nx :: nil))
    : HasArrayGradientAt (icl_loss x y N) W (array_of_matrix (icl_grad x y N (matrix_of_array W))).
  Proof.
    unfold icl_grad.
    assert (e : array_of_matrix (scalar (/ INR N)
                  (sum_range (fun i => outer (matrix_apply (matrix_of_array W) (x i) - y i) (x i))
                     N))
                = scalar (/ INR N) (sum_range (fun i => array_of_matrix
                    (outer (matrix_apply (matrix_of_array W) (x i) - y i) (x i))) N)).
    { rewrite <- array_of_matrix_sum_range. reflexivity. }
    rewrite e.
    exact (grad_scal (/ INR N) _ _ _
             (array_grad_sum_range _ _ W N (fun i => sq_loss_grad W (x i) (y i)))).
  Qed.

  (** * 4. Proposition 1 *)

  (** Their (3): one gradient step [ΔW = -η ∇L(W_0)]. *)
  Definition icl_delta `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W0 : matrix (R := R) ny nx) (eta : R)
    : matrix ny nx
    := scalar (- eta) (icl_grad x y N W0).

  (** von Oswald et al., Proposition 1: with [P = (η/N) I] the layer
      moves every token [(x, y)] to [(x, y - ΔW x)]. *)
  Theorem lsa_gd_step `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W0 : matrix (R := R) ny nx) (eta : R)
    (xz : fvec (R := R) nx) (yz : fvec (R := R) ny)
    : lsa (icl_key nx ny) (icl_key nx ny) (icl_value W0)
          (scalar (eta / INR N) (identity_matrix (nx + ny)))
          (fun i => fin_app nx ny (x i) (y i)) N (fin_app nx ny xz yz)
      = fin_app nx ny xz (yz - matrix_apply (icl_delta x y N W0 eta) xz).
  Proof.
    rewrite lsa_step. unfold icl_delta, icl_grad.
    do 3 apply ap. apply (ap (fun A => matrix_apply A xz)).
    apply path_forall; intro i; apply path_forall; intro j.
    set (S := sum_range (fun i => outer (matrix_apply W0 (x i) - y i) (x i)) N).
    change (- (eta / INR N) * S i j = - eta * (/ INR N * S i j)). cring_paths.
  Qed.

  (** "Reading out predictions" (p. 4): with the test token's [y] set
      to [-W_0 x], minus its updated [y] is [(W_0 + ΔW) x]. *)
  Corollary lsa_readout `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W0 : matrix (R := R) ny nx) (eta : R)
    (xz : fvec (R := R) nx)
    : (fun j => - lsa (icl_key nx ny) (icl_key nx ny) (icl_value W0)
                      (scalar (eta / INR N) (identity_matrix (nx + ny)))
                      (fun i => fin_app nx ny (x i) (y i)) N
                      (fin_app nx ny xz (- matrix_apply W0 xz)) (fin_r nx ny j))
      = matrix_apply (W0 + icl_delta x y N W0 eta) xz.
  Proof.
    rewrite lsa_gd_step, matrix_apply_mat_plus. apply path_forall; intro j.
    rewrite fin_app_r.
    set (D := matrix_apply (icl_delta x y N W0 eta) xz).
    change (- (- matrix_apply W0 xz j - D j) = matrix_apply W0 xz j + D j). cring_paths.
  Qed.

  (** * 5. Examples *)

  (** The top-left block of [block A B C D] is [A]. *)
  Example block_top_left {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) (i j : Fin.Fin a)
    : block A B C D (fin_l a b i) (fin_l a b j) = A i j.
  Proof. unfold block. rewrite !fin_app_l. reflexivity. Qed.

  (** The bottom-left block of [W_V] is [W_0]. *)
  Example icl_value_bottom_left {nx ny : nat} (W0 : matrix (R := R) ny nx)
    (i : Fin.Fin ny) (j : Fin.Fin nx)
    : icl_value W0 (fin_r nx ny i) (fin_l nx ny j) = W0 i j.
  Proof. unfold icl_value, block. rewrite fin_app_r, fin_app_l. reflexivity. Qed.

  (** The key matrix keeps the [x] block of a token. *)
  Example icl_key_top_left {nx ny : nat} (i j : Fin.Fin nx)
    : icl_key nx ny (fin_l nx ny i) (fin_l nx ny j) = identity_matrix (R := R) nx i j.
  Proof. unfold icl_key, block. rewrite !fin_app_l. reflexivity. Qed.

  (** With no context tokens the layer adds [P 0]. *)
  Example lsa_no_context {d : nat} (WK WQ WV P : matrix (R := R) d d)
    (e : nat -> fvec (R := R) d) (z : fvec d)
    : lsa WK WQ WV P e 0 z = z + matrix_apply P 0
    := idpath.

  (** With no context tokens the loss is [/ 0] times the empty sum. *)
  Example icl_loss_empty `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (W : tensor_array (R := R) (ny :: nx :: nil))
    : icl_loss x y 0 W = / INR 0 * 0
    := idpath.

  Example icl_grad_one `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (W : matrix (R := R) ny nx)
    : icl_grad x y 1 W = scalar (/ INR 1) (0 + outer (matrix_apply W (x 0%nat) - y 0%nat) (x 0%nat))
    := idpath.

  Example icl_delta_at `{lem : ExcludedMiddle} {nx ny : nat} (x : nat -> fvec (R := R) nx)
    (y : nat -> fvec (R := R) ny) (N : nat) (W0 : matrix (R := R) ny nx) (eta : R)
    (i : Fin.Fin ny) (j : Fin.Fin nx)
    : icl_delta x y N W0 eta i j = - eta * icl_grad x y N W0 i j
    := idpath.

End InContext.
