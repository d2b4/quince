(** The dot product of vectors over a commutative ring. For [u v] in
    section 9's [fvec n], [dot u v = Σ u i · v i]. It is symmetric and
    linear in each argument, so it commutes with finite sums and with
    linear combinations; against a standard basis vector it reads off
    an entry; a matrix moves across it as its transpose,
    [dot (A v) w = dot v (Aᵀ w)]; and over an ordered ring, weights
    [y ≥ 0] make it monotone in the other argument.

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
    5. Order
    6. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: Algebra PairSums, Module, FreeModule, FreeModuleRec,
    Matrix, MatrixRing, MatrixTranspose, CRingTactic; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Hierarchy Operations, Notations,
    Orders, Monoid, Ring, Field, OrderedRing, OrderedSquares, FinSets;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  Monoid Ring Field OrderedRing OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import PairSums Module FreeModule FreeModuleRec Matrix MatrixRing
  MatrixTranspose CRingTactic.

Local Open Scope hierarchy_scope.

Section Dot.

  Context {R : Type} `{IsCommutativeRing R}.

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

  Lemma dot_neg_r {n : nat} (u v : fvec n) : dot u (- v) = - dot u v.
  Proof. exact (dot_comm u (- v) @ dot_neg_l v u @ ap neg (dot_comm v u)). Qed.

  (** * 3. Sums and linear combinations *)

  Lemma dot_sum_fin_l {n : nat} (k : nat) (f : Fin k -> fvec n) (v : fvec n)
    : dot (sum_fin k f) v = sum_fin k (fun j => dot (f j) v).
  Proof. exact (sum_fin_hom (fun w => dot w v) (dot_zero_l v) (fun x y => dot_plus_l x y v) k f). Qed.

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

  (** [⟨t e_j, t e_j⟩ = t²]. *)
  Lemma dot_scalar_basis {n : nat} (t : R) (j : Fin n)
    : dot (scalar t (fbasis n j)) (scalar t (fbasis n j)) = t * t.
  Proof.
    rewrite dot_scalar_l, dot_scalar_r, dot_fbasis_r. unfold fbasis. rewrite kronecker_refl.
    cring_paths.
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

  (** [⟨Aᵀ w, v⟩ = ⟨w, A v⟩]. *)
  Lemma dot_transpose_apply {m n : nat} (A : matrix (R := R) m n) (w : fvec m) (v : fvec n)
    : dot (matrix_apply (matrix_transpose A) w) v = dot w (matrix_apply A v).
  Proof. exact (dot_comm _ _ @ (dot_matrix_apply A v w)^ @ dot_comm _ _). Qed.

End Dot.

(** * 5. Order *)

Section DotOrder.

  Context {R : Type} `{IsCommutativeRing R} `{Le R} `{!IsOrderedRing R}.

  (** Weights [y ≥ 0] keep the order of [u ≤ v] entrywise. *)
  Lemma dot_le_of_le {n : nat} (y u v : fvec (R := R) n) (hy : forall i, 0 ≤ y i)
    (h : forall i, u i ≤ v i) : dot y u ≤ dot y v.
  Proof. exact (sum_fin_le n _ _ (fun i => mult_le_l (y i) (u i) (v i) (hy i) (h i))). Qed.

  Lemma dot_nonneg {n : nat} (u v : fvec (R := R) n) (hu : forall i, 0 ≤ u i)
    (hv : forall i, 0 ≤ v i) : 0 ≤ dot u v.
  Proof. exact (sum_fin_nonneg n _ (fun i => ordered_ring_mult_nonneg _ _ (hu i) (hv i))). Qed.

End DotOrder.

(** * 6. Over the two-element field *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Example dot_bool : dot (n := 2) (fun _ => true) (fbasis 2 (inr tt)) = true := idpath.

  Example dot_bool_ones : dot (n := 2) (fun _ => true) (fun _ => true) = false := idpath.

End Bool.
