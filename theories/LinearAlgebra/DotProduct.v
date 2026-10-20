(** The dot product of vectors over a commutative ring. For [u v] in
    section 9's [fvec n], [dot u v = Σ u i · v i]. It is symmetric and
    linear in each argument, so it commutes with finite sums and with
    linear combinations; against a standard basis vector it reads off
    an entry; and a matrix moves across it as its transpose,
    [dot (A v) w = dot v (Aᵀ w)].

    Original over section 9's FreeModule, FreeModuleRec, MatrixRing and
    MatrixTranspose, with Mathlib's [Matrix.dotProduct],
    [Matrix.dotProduct_comm], [Matrix.add_dotProduct],
    [Matrix.smul_dotProduct], [Matrix.dotProduct_single] and
    [Matrix.dotProduct_mulVec] as the statement list only.

    Contents:
    1. The dot product
    2. Linearity
    3. Sums and linear combinations
    4. The basis and the transpose
    5. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: Algebra PairSums, Module, FreeModule, FreeModuleRec, Matrix,
    MatrixRing, MatrixTranspose, CRingTactic; Combinatorics ListSum, FiniteSum, FiniteSumRing;
    Hierarchy Operations, Notations, Monoid, Ring, Field; HoTT Basics,
    Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import PairSums Module FreeModule FreeModuleRec Matrix MatrixRing
  MatrixTranspose CRingTactic.

Local Open Scope hierarchy_scope.

Section Dot.

  Context {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_dot : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. The dot product *)

  Definition dot {n : nat} (u v : fvec (R := R) n) : R := sum_fin n (fun i => u i * v i).

  Example dot_at {n : nat} (u v : fvec (R := R) n)
    : dot u v = sum_fin n (fun i => u i * v i) := idpath.

  Lemma dot_comm {n : nat} (u v : fvec n) : dot u v = dot v u.
  Proof. exact (sum_fin_ext n _ _ (fun i => cring_mult_comm (u i) (v i))). Qed.

  (** * 2. Linearity *)

  Lemma dot_plus_l {n : nat} (u v w : fvec n) : dot (u + v) w = dot u w + dot v w.
  Proof. exact (sum_fin_ext n _ _ (fun i => ring_distr_r _ _ _) @ sum_fin_plus n _ _). Qed.

  Lemma dot_plus_r {n : nat} (u v w : fvec n) : dot u (v + w) = dot u v + dot u w.
  Proof. exact (sum_fin_ext n _ _ (fun i => ring_distr_l _ _ _) @ sum_fin_plus n _ _). Qed.

  Lemma dot_scalar_l {n : nat} (r : R) (u v : fvec n) : dot (scalar r u) v = r * dot u v.
  Proof.
    refine (_ @ (sum_fin_mult_l r n _)^).
    exact (sum_fin_ext n _ _ (fun i => (sg_assoc (op := mult) r (u i) (v i))^)).
  Qed.

  Lemma dot_scalar_r {n : nat} (r : R) (u v : fvec n) : dot u (scalar r v) = r * dot u v.
  Proof. exact (dot_comm _ _ @ dot_scalar_l r v u @ ap (mult r) (dot_comm v u)). Qed.

  Lemma dot_zero_l {n : nat} (v : fvec n) : dot 0 v = 0.
  Proof. exact (sum_fin_ext n _ _ (fun i => ring_mult_0_l (v i)) @ sum_fin_zero n). Qed.

  Lemma dot_zero_r {n : nat} (u : fvec n) : dot u 0 = 0.
  Proof. exact (dot_comm u 0 @ dot_zero_l u). Qed.

  Lemma dot_neg_l {n : nat} (u v : fvec n) : dot (- u) v = - dot u v.
  Proof.
    refine (sum_fin_ext n _ (fun i => (scalar (neg (one : R)) u) i * v i) (fun i => _) @ _).
    - change (neg (u i) * v i = (neg one * u i) * v i). cring_paths.
    - refine (dot_scalar_l (neg (one : R)) u v @ _). cring_paths.
  Qed.

  (** * 3. Sums and linear combinations *)

  Lemma dot_sum_fin_l {n : nat} (k : nat) (f : Fin k -> fvec n) (v : fvec n)
    : dot (sum_fin k f) v = sum_fin k (fun j => dot (f j) v).
  Proof.
    induction k as [| k IH].
    - exact (dot_zero_l v).
    - exact (dot_plus_l _ _ v @ ap (fun w => w + _) (IH (fun j => f (inl j)))).
  Qed.

  Lemma dot_fvec_rec_l {n : nat} (k : nat) (ws : Fin k -> fvec n) (c : fvec k) (v : fvec n)
    : dot (fvec_rec k ws c) v = sum_fin k (fun j => c j * dot (ws j) v).
  Proof.
    exact (dot_sum_fin_l k _ v @ sum_fin_ext k _ _ (fun j => dot_scalar_l (c j) (ws j) v)).
  Qed.

  (** * 4. The basis and the transpose *)

  Lemma dot_fbasis_r {n : nat} (u : fvec n) (j : Fin n) : dot u (fbasis n j) = u j.
  Proof.
    refine (sum_fin_single n _ j _ @ _).
    - intros i q. unfold fbasis, kronecker. destruct (dec_paths i j) as [p | _].
      + elim (q p).
      + exact (ring_mult_0_r _).
    - exact (ap (mult (u j)) (kronecker_refl n j) @ monoid_unit_r (op := mult) (u j)).
  Qed.

  Theorem dot_matrix_apply {m n : nat} (A : matrix (R := R) m n) (v : fvec n) (w : fvec m)
    : dot (matrix_apply A v) w = dot v (matrix_apply (matrix_transpose A) w).
  Proof.
    unfold dot, matrix_apply, matrix_transpose.
    refine (sum_fin_ext m _ _ (fun i => sum_fin_mult_r (w i) n _) @ _).
    refine (sum_fin_swap m n _ @ _).
    refine (sum_fin_ext n _ _ (fun l => _ @ (sum_fin_mult_l (v l) m _)^)).
    apply sum_fin_ext; intro i. cring_paths.
  Qed.

End Dot.

(** * 5. Over the two-element field *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Example dot_bool : dot (n := 2) (fun _ => true) (fbasis 2 (inr tt)) = true := idpath.

  Example dot_bool_ones : dot (n := 2) (fun _ => true) (fun _ => true) = false := idpath.

End Bool.
