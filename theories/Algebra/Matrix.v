(** Matrices over a ring. An [m × n] matrix is a function of a row in
    [Fin m] and a column in [Fin n]; under Funext the matrices of a
    given size form a left module under entrywise operations. The
    product of an [m × n] and an [n × k] matrix has as entry [(i, j)]
    the sum over [l] of [A i l · B l j], and the identity matrix has
    the Kronecker delta of [FreeModule] as entries. The product is
    associative, the two triple sums being exchanged by
    [sum_fin_swap]; it distributes over sums on both sides, has the
    identity matrix as unit on both sides, since a sum with one
    nonzero term is that term, and commutes with scalars on the left.

    Re-proved from Coq-HoTT Algebra.Rings.Matrix ([Matrix],
    [abgroup_matrix], [isleftmodule_abgroup_matrix], [matrix_mult],
    [identity_matrix], [associative_matrix_mult],
    [left_distribute_matrix_mult], [right_distribute_matrix_mult],
    [left_identity_matrix_mult], [right_identity_matrix_mult],
    [matrix_mult_lact_l]; the module names no author) onto the Quince
    tower: matrices as functions on [Fin m] and [Fin n] rather than
    vectors of vectors, and sums as [sum_fin].

    Contents:
    1. Matrices and their module structure
    2. Products and the identity matrix
    3. The laws of the product

    Layer: Algebra.
    Dependencies: GroupHom, IntPower, PairSums, Module, FreeModule;
    Combinatorics ListSum, FiniteSum; Hierarchy Operations, Notations, Monoid,
    Ring; HoTT Basics, Types, Spaces.Finite.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import GroupHom IntPower PairSums Module FreeModule.

Local Open Scope hierarchy_scope.

Section Matrix.

  Context {R : Type} `{IsRing R}.

  (** * 1. Matrices and their module structure *)

  Definition matrix (m n : nat) : Type := Fin m -> Fin n -> R.

  Global Instance plus_matrix (m n : nat) : Plus (matrix m n) := fun A B i j => A i j + B i j.
  Global Instance zero_matrix (m n : nat) : Zero (matrix m n) := fun _ _ => 0.
  Global Instance neg_matrix (m n : nat) : Neg (matrix m n) := fun A i j => - A i j.
  Global Instance scalar_matrix (m n : nat) : Scalar R (matrix m n) := fun r A i j => r * A i j.

  Example plus_matrix_at (m n : nat) (A B : matrix m n) (i : Fin m) (j : Fin n)
    : (A + B) i j = A i j + B i j := idpath.

  Global Instance isleftmodule_matrix `{Funext} (m n : nat) : IsLeftModule R (matrix m n).
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_forall; intro i; apply path_forall; intro j.
    - exact (sg_assoc (op := plus) _ _ _).
    - exact (monoid_unit_l (op := plus) _).
    - exact (monoid_unit_r (op := plus) _).
    - exact (group_inv_l (op := plus) _).
    - exact (group_inv_r (op := plus) _).
    - exact (abgroup_comm (op := plus) _ _).
    - exact (ring_distr_r _ _ _).
    - exact (ring_distr_l _ _ _).
    - exact (sg_assoc (op := mult) _ _ _)^.
    - exact (monoid_unit_l (op := mult) _).
  Defined.

  (** * 2. Products and the identity matrix *)

  Definition matrix_mult {m n k : nat} (A : matrix m n) (B : matrix n k) : matrix m k
    := fun i j => sum_fin n (fun l => A i l * B l j).

  Definition identity_matrix (n : nat) : matrix n n := fun i j => kronecker n i j.

  Example identity_matrix_at (n : nat) (i j : Fin n) : identity_matrix n i j = kronecker n i j
    := idpath.

  Lemma sum_fin_mult_l (r : R) (n : nat) (u : Fin n -> R)
    : r * sum_fin n u = sum_fin n (fun l => r * u l).
  Proof. exact (scalar_sum_fin (M := R) r n u). Qed.

  Lemma sum_fin_mult_r (r : R) (n : nat) (u : Fin n -> R)
    : sum_fin n u * r = sum_fin n (fun l => u l * r).
  Proof.
    pose proof (Build_IsGroupHom R R plus plus (fun x => x * r) (fun x y => ring_distr_r x y r)).
    exact (grouphom_sum_fin (e := 0) (inv := neg) (eB := 0) (invB := neg) (fun x => x * r) n u).
  Qed.

  (** * 3. The laws of the product *)

  Context `{Funext}.

  Theorem matrix_mult_assoc {m n p q : nat} (A : matrix m n) (B : matrix n p) (C : matrix p q)
    : matrix_mult A (matrix_mult B C) = matrix_mult (matrix_mult A B) C.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult.
    refine (sum_fin_ext n _ _ (fun l => sum_fin_mult_l (A i l) p _) @ _).
    refine (sum_fin_swap n p _ @ _).
    refine (sum_fin_ext p _ _ (fun k => _ @ (sum_fin_mult_r (C k j) n _)^)).
    exact (sum_fin_ext n _ _ (fun l => sg_assoc (op := mult) _ _ _)).
  Qed.

  Theorem matrix_mult_plus_l {m n k : nat} (A : matrix m n) (B C : matrix n k)
    : matrix_mult A (B + C) = matrix_mult A B + matrix_mult A C.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult.
    exact (sum_fin_ext n _ _ (fun l => ring_distr_l _ _ _) @ sum_fin_plus n _ _).
  Qed.

  Theorem matrix_mult_plus_r {m n k : nat} (A B : matrix m n) (C : matrix n k)
    : matrix_mult (A + B) C = matrix_mult A C + matrix_mult B C.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult.
    exact (sum_fin_ext n _ _ (fun l => ring_distr_r _ _ _) @ sum_fin_plus n _ _).
  Qed.

  Theorem matrix_mult_identity_l {m n : nat} (A : matrix m n)
    : matrix_mult (identity_matrix m) A = A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult, identity_matrix.
    refine (sum_fin_single m _ i _ @ _).
    - intros l q. rewrite (kronecker_neq m i l (fun p => q p^)). exact (ring_mult_0_l _).
    - rewrite kronecker_refl. exact (monoid_unit_l (op := mult) _).
  Qed.

  Theorem matrix_mult_identity_r {m n : nat} (A : matrix m n)
    : matrix_mult A (identity_matrix n) = A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult, identity_matrix.
    refine (sum_fin_single n _ j _ @ _).
    - intros l q. rewrite (kronecker_neq n l j q). exact (ring_mult_0_r _).
    - rewrite kronecker_refl. exact (monoid_unit_r (op := mult) _).
  Qed.

  Theorem matrix_mult_scalar_l {m n k : nat} (r : R) (A : matrix m n) (B : matrix n k)
    : scalar r (matrix_mult A B) = matrix_mult (scalar r A) B.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult.
    refine (sum_fin_mult_l r n _ @ _).
    exact (sum_fin_ext n _ _ (fun l => sg_assoc (op := mult) _ _ _)).
  Qed.

End Matrix.
