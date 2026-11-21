(** Linear self-attention layers take preconditioned gradient steps.
    Tokens are [(x, c)] with [x] in [dx] coordinates and a label [c]
    ([ahn_token]). Ahn et al.'s layer with parameters
    [P = [[0, 0], [0, 1]]] and [Q = -[[A, 0], [0, 0]]] moves every
    token [z] by [(1/N) Σ_{i<N} ⟨e_i, Q z⟩ P e_i], the keys and values
    taken from the first [N] tokens ([ahn_layer]); it moves the label
    of [(x, c)] by [-(1/N) Σ_i c_i ⟨x_i, A x⟩] and keeps [x]
    ([ahn_layer_step]). Stacking layers ([ahn_tokens]) over context
    labels [y_i = ⟨w⋆, x_i⟩] takes each token [(x_i, y_i)] to
    [(x_i, y_i - ⟨w_l, x_i⟩)], where [w_l] is gradient descent from [0]
    on [R(w) = (1/2N) Σ_i (⟨w, x_i⟩ - ⟨w⋆, x_i⟩)²] ([ahn_grad])
    preconditioned at step [l] by [A_lᵀ] ([ahn_gd], [ahn_forward_gd]).
    When every [A_l] is symmetric this is Ahn et al.'s Lemma 1: the
    query, its label [0], reads [-⟨x, w_l⟩] ([ahn_lemma1]).

    Lemma 1 as printed preconditions by [A_l]; the layer (8) gives
    [A_lᵀ], since token [j]'s label moves by
    [-(1/N) Σ_i y_i x_iᵀ A x_j = -(1/N) ⟨Aᵀ Σ_i y_i x_i, x_j⟩]. The two
    agree for symmetric [A_l], which is the setting of their Theorem 2
    (p. 5). Their tokens are numbered [1, …, n + 1], the query last;
    here the context is [i < N] and every token, the query [N]
    included, is updated by the same layer.

    Written here, following Ahn, Cheng, Daneshmand and Sra,
    *Transformers learn to implement preconditioned gradient descent
    for in-context learning*, NeurIPS 2023, arXiv 2306.00297v2, the
    layer (3) and the stack (4) (p. 3), the parameters (8), Lemma 1 and
    (9) (p. 5).

    Contents:
    1. Tokens and the layer
    2. One layer
    3. Lemma 1
    4. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum FinBlocks CRingTactic.
From Quince.Reals Require Import Axioms Laws.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct BlockVector.
From Quince.DeepLearning Require Import LinearAttention InContextGD StageQPoint.

Local Open Scope hierarchy_scope.

Section InContextPreconditioned.
  Context `{ua : Univalence} {dx : nat}.

  (** * 1. Tokens and the layer *)

  (** A token [(x, c)] with its label [c] in the last coordinate. *)
  Definition ahn_token (x : fvec (R := R) dx) (c : R) : fvec (R := R) (dx + 1)
    := fin_app dx 1 x (fun _ => c).

  (** Ahn et al.'s layer, (3) and (4), with the parameters (8): keys and
      values from the first [N] tokens [e i], scaled by [1/N]. *)
  Definition ahn_layer `{lem : ExcludedMiddle} (A : matrix (R := R) dx dx) (N : nat)
    (e : nat -> fvec (R := R) (dx + 1)) (z : fvec (R := R) (dx + 1)) : fvec (dx + 1)
    := lsa (identity_matrix (dx + 1)) (- block A 0 0 0) (block 0 0 0 (identity_matrix 1))
         (scalar (/ INR N) (identity_matrix (dx + 1))) e N z.

  (** The tokens after [l] layers, the [l]-th with matrix [A l]. *)
  Fixpoint ahn_tokens `{lem : ExcludedMiddle} (A : nat -> matrix (R := R) dx dx) (N : nat)
    (e0 : nat -> fvec (R := R) (dx + 1)) (l : nat) : nat -> fvec (dx + 1)
    := match l with
       | 0%nat => e0
       | S l => fun i => ahn_layer (A l) N (ahn_tokens A N e0 l) (ahn_tokens A N e0 l i)
       end.

  (** The gradient of (9),
      [R(w) = (1/2N) Σ_{i<N} (⟨w, x_i⟩ - ⟨w⋆, x_i⟩)²]. *)
  Definition ahn_grad `{lem : ExcludedMiddle} (x : nat -> fvec (R := R) dx) (N : nat)
    (wstar w : fvec (R := R) dx) : fvec dx
    := scalar (/ INR N) (sum_range (fun i => scalar (dot w (x i) - dot wstar (x i)) (x i)) N).

  (** (9): gradient descent from [0], the step at [l] preconditioned by [B l]. *)
  Fixpoint ahn_gd `{lem : ExcludedMiddle} (B : nat -> matrix (R := R) dx dx)
    (x : nat -> fvec (R := R) dx) (N : nat) (wstar : fvec (R := R) dx) (l : nat) : fvec dx
    := match l with
       | 0%nat => 0
       | S l => ahn_gd B x N wstar l
                - matrix_apply (B l) (ahn_grad x N wstar (ahn_gd B x N wstar l))
       end.

  (** * 2. One layer *)

  (** Values [(0, v_i)] give attention [(0, ·)], whatever the keys. *)
  Lemma lin_attn_values {d a b : nat} (k : nat -> fvec (R := R) d) (v : nat -> fvec (R := R) b)
    (N : nat) (q : fvec (R := R) d)
    : lin_attn k (fun i => fin_app a b 0 (v i)) N q = fin_app a b 0 (lin_attn k v N q).
  Proof.
    induction N as [|N IH]; [exact fin_app_zero^|].
    change (lin_attn k (fun i => fin_app a b 0 (v i)) N q
            + scalar (dot (k N) q) (fin_app a b 0 (v N))
            = fin_app a b 0 (lin_attn k v N q + scalar (dot (k N) q) (v N))).
    rewrite IH, fin_app_scalar, fin_app_plus.
    apply ap011; apply path_forall; intro l.
    - change ((0 : R) + dot (k N) q * 0 = 0). cring_paths.
    - reflexivity.
  Qed.

  (** A sum of vectors, read at one coordinate. *)
  Lemma sum_range_at {n : nat} (f : nat -> fvec (R := R) n) (N : nat) (t : Fin.Fin n)
    : sum_range f N t = sum_range (fun i => f i t) N.
  Proof.
    induction N as [|N IH]; [reflexivity|].
    exact (ap (fun r => r + f N t) IH).
  Qed.

  Lemma ahn_value_apply (x : fvec (R := R) dx) (c : R)
    : matrix_apply (block 0 0 0 (identity_matrix 1)) (ahn_token x c)
      = fin_app dx 1 0 (fun _ => c).
  Proof.
    unfold ahn_token. rewrite block_apply, matrix_apply_identity, !matrix_apply_mat_zero.
    apply ap011; apply path_forall; intro l.
    - change ((0 : R) + 0 = 0). cring_paths.
    - change (0 + c = c). cring_paths.
  Qed.

  Lemma ahn_query_apply (A : matrix (R := R) dx dx) (x : fvec (R := R) dx) (c : R)
    : matrix_apply (- block A 0 0 0) (ahn_token x c)
      = - fin_app dx 1 (matrix_apply A x) 0.
  Proof.
    unfold ahn_token. rewrite matrix_apply_mat_neg, block_apply, !matrix_apply_mat_zero.
    apply ap, ap011; apply path_forall; intro l.
    - change (matrix_apply A x l + 0 = matrix_apply A x l). cring_paths.
    - change ((0 : R) + 0 = 0). cring_paths.
  Qed.

  (** One layer keeps [x] and moves the label by
      [-(1/N) Σ_i c_i ⟨x_i, A x⟩]. *)
  Theorem ahn_layer_step `{lem : ExcludedMiddle} (A : matrix (R := R) dx dx) (N : nat)
    (x : nat -> fvec (R := R) dx) (c : nat -> R) (xz : fvec (R := R) dx) (cz : R)
    : ahn_layer A N (fun i => ahn_token (x i) (c i)) (ahn_token xz cz)
      = ahn_token xz (cz - / INR N * sum_range (fun i => c i * dot (x i) (matrix_apply A xz)) N).
  Proof.
    unfold ahn_layer, lsa. cbv beta.
    rewrite (path_forall _ _ (fun i => matrix_apply_identity (ahn_token (x i) (c i)))).
    rewrite (path_forall _ _ (fun i => ahn_value_apply (x i) (c i))).
    rewrite ahn_query_apply, lin_attn_values, matrix_apply_mat_scalar, matrix_apply_identity.
    unfold ahn_token. rewrite fin_app_scalar, fin_app_plus.
    apply ap011; apply path_forall; intro t.
    - change (xz t + / INR N * 0 = xz t). cring_paths.
    - change (cz + / INR N * lin_attn (fun i => ahn_token (x i) (c i)) (fun i _ => c i) N
                                (- fin_app dx 1 (matrix_apply A xz) 0) t
              = cz - / INR N * sum_range (fun i => c i * dot (x i) (matrix_apply A xz)) N).
      unfold lin_attn. rewrite sum_range_at.
      assert (e : sum_range (fun i => scalar (dot (ahn_token (x i) (c i))
                                                (- fin_app dx 1 (matrix_apply A xz) 0))
                                            (fun _ : Fin.Fin 1 => c i) t) N
                  = - sum_range (fun i => c i * dot (x i) (matrix_apply A xz)) N).
      { rewrite <- sum_range_neg. apply sum_range_ext; intros i _.
        change (dot (ahn_token (x i) (c i)) (- fin_app dx 1 (matrix_apply A xz) 0) * c i
                = - (c i * dot (x i) (matrix_apply A xz))).
        unfold ahn_token. rewrite dot_neg_r, dot_app, dot_zero_r. cring_paths. }
      rewrite e. cring_paths.
  Qed.

  (** * 3. Lemma 1 *)

  (** Lemma 1 with [A_lᵀ]: after [l] layers every token [(x_i, y_i)] is
      [(x_i, y_i - ⟨w_l, x_i⟩)], when the first [N] labels are
      [⟨w⋆, x_i⟩]. *)
  Theorem ahn_forward_gd `{lem : ExcludedMiddle} (A : nat -> matrix (R := R) dx dx)
    (x : nat -> fvec (R := R) dx) (y : nat -> R) (N : nat) (wstar : fvec (R := R) dx)
    (hy : forall i, (i < N)%nat -> y i = dot wstar (x i)) (l i : nat)
    : ahn_tokens A N (fun j => ahn_token (x j) (y j)) l i
      = ahn_token (x i) (y i - dot (ahn_gd (fun k => matrix_transpose (A k)) x N wstar l) (x i)).
  Proof.
    revert i. induction l as [|l IH]; intro i.
    - change (ahn_token (x i) (y i) = ahn_token (x i) (y i - dot 0 (x i))).
      rewrite dot_zero_l. apply ap. cring_paths.
    - change (ahn_layer (A l) N (ahn_tokens A N (fun j => ahn_token (x j) (y j)) l)
                (ahn_tokens A N (fun j => ahn_token (x j) (y j)) l i)
              = ahn_token (x i) (y i - dot (ahn_gd (fun k => matrix_transpose (A k)) x N wstar l
                  - matrix_apply (matrix_transpose (A l))
                      (ahn_grad x N wstar (ahn_gd (fun k => matrix_transpose (A k)) x N wstar l)))
                  (x i))).
      rewrite (path_forall _ _ IH). cbv beta. rewrite ahn_layer_step. apply ap.
      set (w := ahn_gd (fun k => matrix_transpose (A k)) x N wstar l).
      rewrite dot_plus_l, dot_neg_l, dot_transpose_apply. unfold ahn_grad.
      rewrite dot_scalar_l, (dot_comm (sum_range _ _)), dot_sum_range.
      assert (e : sum_range (fun k => (y k - dot w (x k)) * dot (x k) (matrix_apply (A l) (x i))) N
                  = - sum_range (fun k => dot (matrix_apply (A l) (x i))
                        (scalar (dot w (x k) - dot wstar (x k)) (x k))) N).
      { rewrite <- sum_range_neg. apply sum_range_ext; intros k hk.
        rewrite dot_scalar_r, (dot_comm (x k)), (hy k hk). cring_paths. }
      rewrite e. cring_paths.
  Qed.

  (** Ahn et al., Lemma 1, for symmetric [A_l]: the query [N], its label
      [0], reads [-⟨x_N, w_l⟩] in its last coordinate. *)
  Corollary ahn_lemma1 `{lem : ExcludedMiddle} (A : nat -> matrix (R := R) dx dx)
    (hA : forall l, matrix_transpose (A l) = A l) (x : nat -> fvec (R := R) dx) (y : nat -> R)
    (N : nat) (wstar : fvec (R := R) dx) (hy : forall i, (i < N)%nat -> y i = dot wstar (x i))
    (hN : y N = 0) (l : nat)
    : ahn_tokens A N (fun j => ahn_token (x j) (y j)) l N (fin_r dx 1 (inr tt))
      = - dot (x N) (ahn_gd A x N wstar l).
  Proof.
    rewrite (ahn_forward_gd A x y N wstar hy l N), (path_forall _ _ hA).
    unfold ahn_token. rewrite fin_app_r, hN, dot_comm. cring_paths.
  Qed.

  (** * 4. Examples *)

  (** A token's last coordinate is its label. *)
  Example ahn_token_label (x : fvec (R := R) dx) (c : R)
    : ahn_token x c (fin_r dx 1 (inr tt)) = c.
  Proof. exact (fin_app_r dx 1 _ _ _). Qed.

  (** With no context tokens the layer adds [(1/0) I] applied to [0]. *)
  Example ahn_layer_no_context `{lem : ExcludedMiddle} (A : matrix (R := R) dx dx)
    (e : nat -> fvec (R := R) (dx + 1)) (z : fvec (R := R) (dx + 1))
    : ahn_layer A 0 e z = z + matrix_apply (scalar (/ INR 0) (identity_matrix (dx + 1))) 0
    := idpath.

  Example ahn_tokens_one `{lem : ExcludedMiddle} (A : nat -> matrix (R := R) dx dx) (N : nat)
    (e0 : nat -> fvec (R := R) (dx + 1)) (i : nat)
    : ahn_tokens A N e0 1 i = ahn_layer (A 0%nat) N e0 (e0 i)
    := idpath.

  Example ahn_grad_empty `{lem : ExcludedMiddle} (x : nat -> fvec (R := R) dx)
    (wstar w : fvec (R := R) dx)
    : ahn_grad x 0 wstar w = scalar (/ INR 0) 0
    := idpath.

  Example ahn_gd_one `{lem : ExcludedMiddle} (B : nat -> matrix (R := R) dx dx)
    (x : nat -> fvec (R := R) dx) (N : nat) (wstar : fvec (R := R) dx)
    : ahn_gd B x N wstar 1 = 0 - matrix_apply (B 0%nat) (ahn_grad x N wstar 0)
    := idpath.

End InContextPreconditioned.
