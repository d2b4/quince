(** Linear attention and gradient descent. Unnormalised linear attention
    over keys [k_t], values [v_t] and a query [q] is
    [Σ_{t<T} ⟨k_t, q⟩ v_t] ([lin_attn]); it is [W q] for the sum of
    outer products [W = Σ_t v_t k_tᵀ] ([outer_sum_attn], Irie et al.,
    Proposition 1). A linear layer [y = W x] after [T] gradient steps
    [W ← W - η_t δ_t x_tᵀ] maps [q] to [W_0 q] plus linear attention
    with keys the inputs [x_t] and values the scaled errors [-η_t δ_t]
    ([layer_gd_attn], Corollary 1). For the loss [½ ‖W k - v‖²] the
    error is [W k - v] ([sq_loss_grad]), and one step of size [β] from
    [M] is the delta rule
    [M (I - β k kᵀ) + β v kᵀ] ([delta_rule_step], Wang, Shi and Fox
    (26)-(29)).

    In [layer_gd] the errors [δ_t] are an arbitrary sequence, so
    Corollary 1 holds for any loss: its error at step [t] is the
    gradient in the output at that step's weights, which
    [Tensor/AffineLayer.affine_grad_weights] gives as [δ_t x_tᵀ]. Irie
    et al. write the update with [e_t = -η_t (∇_y L)_t] (footnote 3);
    here [η_t] and [δ_t] are kept apart. Wang, Shi and Fox state the
    step for the loss [½ ‖M k_t - v_t‖²] of their (8); the step is
    stated here for any [M], [k], [v] and [β], and the recurrence (29)
    is that step taken once per token.

    Original, following Irie, Csordás and Schmidhuber, *The Dual Form of
    Neural Networks Revisited*, ICML 2022, arXiv 2202.05798v2,
    Definition 2.1 and Lemma 2.2 (p. 2), Proposition 1 and Corollary 1
    (p. 3); and Wang, Shi and Fox, *Test-time regression: a unifying
    framework for designing sequence models with associative memory*,
    arXiv 2501.12352v3, the loss (8) (p. 6) and (26)-(29) (p. 12).

    Contents:
    1. Linear attention and outer products
    2. A linear layer trained by gradient descent
    3. The squared loss and the delta rule
    4. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Ring RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Gradient.
From Quince.Tensor Require Import TensorArray ArrayGradient AffineLayer.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Attention.
  Context `{ua : Univalence}.

  (** * 1. Linear attention and outer products *)

  (** Unnormalised linear attention over the first [T] tokens:
      [Σ_{t<T} ⟨k t, q⟩ v t]. *)
  Definition lin_attn {dk dv : nat} (k : nat -> fvec (R := R) dk) (v : nat -> fvec (R := R) dv)
    (T : nat) (q : fvec dk) : fvec dv
    := sum_range (fun t => scalar (dot (k t) q) (v t)) T.

  (** The outer product [a bᵀ]. *)
  Definition outer {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n) : matrix m n
    := fun i j => a i * b j.

  (** [W ↦ W q] is linear in the matrix. *)
  Lemma matrix_apply_mat_plus {m n : nat} (A B : matrix (R := R) m n) (q : fvec n)
    : matrix_apply (A + B) q = matrix_apply A q + matrix_apply B q.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => (A i l + B i l) * q l)
            = sum_fin n (fun l => A i l * q l) + sum_fin n (fun l => B i l * q l)).
    exact (sum_fin_ext n _ _ (fun l => ring_distr_r _ _ _) @ sum_fin_plus n _ _).
  Qed.

  Lemma matrix_apply_mat_scalar {m n : nat} (c : R) (A : matrix (R := R) m n) (q : fvec n)
    : matrix_apply (scalar c A) q = scalar c (matrix_apply A q).
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => c * A i l * q l) = c * sum_fin n (fun l => A i l * q l)).
    rewrite sum_fin_mult_l. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma matrix_apply_mat_neg {m n : nat} (A : matrix (R := R) m n) (q : fvec n)
    : matrix_apply (- A) q = - matrix_apply A q.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => - A i l * q l) = - sum_fin n (fun l => A i l * q l)).
    rewrite <- sum_fin_neg. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma matrix_apply_mat_zero {m n : nat} (q : fvec (R := R) n)
    : matrix_apply (0 : matrix (R := R) m n) q = 0.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => 0 * q l) = 0).
    refine (sum_fin_ext n _ (fun _ => 0) (fun l => _) @ sum_fin_zero n). cring_paths.
  Qed.

  (** [(a bᵀ) q = ⟨b, q⟩ a]. *)
  Lemma matrix_apply_outer {m n : nat} (a : fvec (R := R) m) (b q : fvec (R := R) n)
    : matrix_apply (outer a b) q = scalar (dot b q) a.
  Proof.
    apply path_forall; intro i.
    change (sum_fin n (fun l => a i * b l * q l) = sum_fin n (fun l => b l * q l) * a i).
    rewrite sum_fin_mult_r. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  (** Irie et al., Proposition 1: [(Σ_t v_t k_tᵀ) q] is linear attention. *)
  Theorem outer_sum_attn {dk dv : nat} (k : nat -> fvec (R := R) dk)
    (v : nat -> fvec (R := R) dv) (T : nat) (q : fvec dk)
    : matrix_apply (sum_range (fun t => outer (v t) (k t)) T) q = lin_attn k v T q.
  Proof.
    induction T as [|T IH]; [exact (matrix_apply_mat_zero q)|].
    rewrite sum_range_succ, matrix_apply_mat_plus, IH, matrix_apply_outer. reflexivity.
  Qed.

  (** * 2. A linear layer trained by gradient descent *)

  (** A linear layer [y = W x] after [t] gradient steps, the step at
      [s] being [W ← W - η_s δ_s x_sᵀ], with [δ_s] the loss's gradient
      in the output. *)
  Fixpoint layer_gd {m n : nat} (W0 : matrix (R := R) m n) (eta : nat -> R)
    (delta : nat -> fvec (R := R) m) (x : nat -> fvec (R := R) n) (t : nat) : matrix m n
    := match t with
       | 0%nat => W0
       | S t => layer_gd W0 eta delta x t - scalar (eta t) (outer (delta t) (x t))
       end.

  (** Irie et al., Corollary 1. *)
  Theorem layer_gd_attn {m n : nat} (W0 : matrix (R := R) m n) (eta : nat -> R)
    (delta : nat -> fvec (R := R) m) (x : nat -> fvec (R := R) n) (T : nat) (q : fvec n)
    : matrix_apply (layer_gd W0 eta delta x T) q
      = matrix_apply W0 q + lin_attn x (fun t => scalar (- eta t) (delta t)) T q.
  Proof.
    induction T as [|T IH].
    - apply path_forall; intro i. change (matrix_apply W0 q i = matrix_apply W0 q i + 0).
      cring_paths.
    - change (matrix_apply (layer_gd W0 eta delta x T - scalar (eta T) (outer (delta T) (x T))) q
              = matrix_apply W0 q
                + (lin_attn x (fun t => scalar (- eta t) (delta t)) T q
                   + scalar (dot (x T) q) (scalar (- eta T) (delta T)))).
      rewrite matrix_apply_mat_plus, matrix_apply_mat_neg, matrix_apply_mat_scalar,
        matrix_apply_outer, IH.
      apply path_forall; intro i.
      change (matrix_apply W0 q i + lin_attn x (fun t => scalar (- eta t) (delta t)) T q i
              + - (eta T * (dot (x T) q * delta T i))
              = matrix_apply W0 q i
                + (lin_attn x (fun t => scalar (- eta t) (delta t)) T q i
                   + dot (x T) q * (- eta T * delta T i))).
      cring_paths.
  Qed.

  (** * 3. The squared loss and the delta rule *)

  (** The outer product as an array is [Tensor/TensorArray]'s [array_outer]. *)
  Lemma array_of_matrix_outer `{Funext} {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n)
    : array_of_matrix (outer a b) = array_outer (array_of_fvec a) (array_of_fvec b).
  Proof. apply path_forall; intros [i [j []]]. exact (array_outer_fvec a b i j)^. Qed.

  (** The gradient of [½ ‖W k - v‖²] in [W] is [(W k - v) kᵀ]. *)
  Theorem sq_loss_grad `{lem : ExcludedMiddle} {m n : nat}
    (W : tensor_array (R := R) (m :: n :: nil)) (k : fvec (R := R) n) (v : fvec (R := R) m)
    : HasArrayGradientAt
        (fun V => / 2 * dot (matrix_apply (matrix_of_array V) k - v)
                            (matrix_apply (matrix_of_array V) k - v)) W
        (array_of_matrix (outer (matrix_apply (matrix_of_array W) k - v) k)).
  Proof.
    set (z := matrix_apply (matrix_of_array W) k - v).
    (* The gradient of [½ ⟨y, y⟩] at [y = W k - v] is [W k - v]. *)
    assert (hl : HasGradientAt (fun y => / 2 * dot y y) (affine (matrix_of_array W) (- v) k) z).
    { pose proof (grad_scal (/ 2) _ _ _ (grad_sq (affine (matrix_of_array W) (- v) k))) as g.
      assert (e : scalar (/ 2) (scalar (1 + 1) (affine (matrix_of_array W) (- v) k)) = z).
      { apply path_forall; intro i. change (/ 2 * ((1 + 1) * z i) = z i).
        cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
      rewrite e in g. exact g. }
    rewrite array_of_matrix_outer. exact (affine_grad_weights W (- v) k _ z hl).
  Qed.

  (** Wang, Shi and Fox, (26)-(29): one gradient step of size [β] on
      [½ ‖M k - v‖²] is the delta rule. *)
  Theorem delta_rule_step {dk dv : nat} (M : matrix (R := R) dv dk) (k : fvec dk)
    (v : fvec dv) (beta : R)
    : M - scalar beta (outer (matrix_apply M k - v) k)
      = matrix_mult M (identity_matrix dk - scalar beta (outer k k)) + scalar beta (outer v k).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    pose proof (ap (fun A => A i j) (matrix_mult_identity_r M)) as eI.
    change (sum_fin dk (fun l => M i l * identity_matrix dk l j) = M i j) in eI.
    change (M i j - beta * ((sum_fin dk (fun l => M i l * k l) - v i) * k j)
            = sum_fin dk (fun l => M i l * (identity_matrix dk l j - beta * (k l * k j)))
              + beta * (v i * k j)).
    assert (e : sum_fin dk (fun l => M i l * (identity_matrix dk l j - beta * (k l * k j)))
                = sum_fin dk (fun l => M i l * identity_matrix dk l j)
                  + - (beta * k j * sum_fin dk (fun l => M i l * k l))).
    { rewrite sum_fin_mult_l, <- sum_fin_neg, <- sum_fin_plus. apply sum_fin_ext; intro l.
      cring_paths. }
    rewrite e, eI. cring_paths.
  Qed.

  (** * 4. Examples *)

  Example outer_at {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n) (i : Fin.Fin m)
    (j : Fin.Fin n) : outer a b i j = a i * b j := idpath.

  (** One token: [⟨k 0, q⟩ v 0]. *)
  Example lin_attn_one {dk dv : nat} (k : nat -> fvec (R := R) dk)
    (v : nat -> fvec (R := R) dv) (q : fvec dk)
    : lin_attn k v 1 q = 0 + scalar (dot (k 0%nat) q) (v 0%nat) := idpath.

  Example layer_gd_one {m n : nat} (W0 : matrix (R := R) m n) (eta : nat -> R)
    (delta : nat -> fvec (R := R) m) (x : nat -> fvec (R := R) n)
    : layer_gd W0 eta delta x 1 = W0 - scalar (eta 0%nat) (outer (delta 0%nat) (x 0%nat))
    := idpath.

End Attention.
