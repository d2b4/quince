(** Symmetric idempotent real matrices, without the spectral theorem.
    For symmetric [A], [⟨A u, v⟩ = ⟨u, A v⟩] ([dot_apply_symmetric]).
    For symmetric idempotent [A], the quadratic form is a squared length,
    [vᵀ A v = |A v|²] ([quad_form_idempotent]), and [A] shrinks lengths,
    [|A v|² ≤ |v|²] ([idempotent_contract]), since [v - A v] is
    orthogonal to [A v]. A symmetric [P] with [P³ = P²] is idempotent
    ([idempotent_of_cube]): [w = P² x - P x] has [|w|² = 0], every inner
    product in the expansion being [⟨P x, P x⟩]. Matrices agreeing on
    every vector are equal ([matrix_ext_apply]), through the basis.

    Original. These are the lemmas Cochran's theorems (Statistics
    Cochran) use in place of diagonalising.

    Contents:
    1. Symmetric matrices and inner products
    2. Symmetric idempotent matrices
    3. Idempotence from [P³ = P²]

    Layer: LinearAlgebra.
    Dependencies: LinearAlgebra EuclideanNorm, DotProduct, Symmetric;
    Algebra MatrixTranspose, MatrixRing, Matrix, FreeModule, Module;
    Combinatorics ListSum; Reals Axioms, Derived, Ring, Order; Hierarchy
    OrderedSquares, FinSets, Operations, Notations, Monoid, Group, Ring;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring
  OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import Symmetric DotProduct EuclideanNorm.

Local Open Scope hierarchy_scope.

Section SymmetricIdempotent.

  Context `{Funext}.

  Local Notation mat n := (matrix (R := R) n n).
  Local Notation vec n := (fvec (R := R) n).

  (** [A] is idempotent. *)
  Definition idempotent {n : nat} (A : mat n) : Type := matrix_mult A A = A.

  Example idempotent_identity (n : nat) : idempotent (identity_matrix (R := R) n)
    := matrix_mult_identity_l _.

  (** * 1. Symmetric matrices and inner products *)

  Lemma dot_apply_symmetric {n : nat} (A : mat n) (hs : matrix_symmetric A) (u v : vec n)
    : dot (matrix_apply A u) v = dot u (matrix_apply A v).
  Proof. rewrite (dot_matrix_apply A u v), hs. reflexivity. Qed.

  (** Entries through the basis: [(A e_c)_u = A u c]. *)
  Lemma matrix_apply_fbasis_at {n : nat} (A : mat n) (u c : Fin n)
    : matrix_apply A (fbasis n c) u = A u c.
  Proof. exact (dot_fbasis_r (A u) c). Qed.

  Lemma matrix_ext_apply {n : nat} (A B : mat n)
    (e : forall x, matrix_apply A x = matrix_apply B x)
    : A = B.
  Proof.
    apply path_forall; intro u. apply path_forall; intro c.
    rewrite <- (matrix_apply_fbasis_at A u c), <- (matrix_apply_fbasis_at B u c), e. reflexivity.
  Qed.

  (** * 2. Symmetric idempotent matrices *)

  Context {n : nat} (A : mat n) (hs : matrix_symmetric A) (hi : idempotent A).

  Lemma apply_idempotent (v : vec n) : matrix_apply A (matrix_apply A v) = matrix_apply A v.
  Proof. rewrite <- matrix_apply_mult. exact (ap (fun B => matrix_apply B v) hi). Qed.

  Theorem quad_form_idempotent (v : vec n)
    : dot v (matrix_apply A v) = dot (matrix_apply A v) (matrix_apply A v).
  Proof. rewrite (dot_apply_symmetric A hs), apply_idempotent. reflexivity. Qed.

  Theorem idempotent_contract (v : vec n)
    : dot (matrix_apply A v) (matrix_apply A v) ≤ dot v v.
  Proof.
    pose proof (dot_self_nonneg (v + - matrix_apply A v)) as p.
    rewrite dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, (dot_comm (matrix_apply A v) v),
      quad_form_idempotent in p.
    apply (le_of_sub_nonneg _). refine (transport (fun w => 0 ≤ w) _ p). ring_paths.
  Qed.

End SymmetricIdempotent.

Section Cube.

  Context `{Funext}.

  (** * 3. Idempotence from [P³ = P²] *)

  Theorem idempotent_of_cube {n : nat} (P : matrix (R := R) n n) (hs : matrix_symmetric P)
    (h3 : matrix_mult P (matrix_mult P P) = matrix_mult P P)
    : idempotent P.
  Proof.
    apply matrix_ext_apply. intro x. rewrite matrix_apply_mult.
    pose (y := matrix_apply P x). pose (z := matrix_apply P y). change (z = y).
    assert (e3 : matrix_apply P z = z).
    { unfold z, y. rewrite <- (matrix_apply_mult P P x),
        <- (matrix_apply_mult P (matrix_mult P P) x), h3.
      reflexivity. }
    (** [⟨z, z⟩ = ⟨y, z⟩ = ⟨y, y⟩], so [|z - y|² = 0]. *)
    assert (a : dot z z = dot y z) by exact (dot_apply_symmetric P hs y z @ ap (dot y) e3).
    assert (b : dot y z = dot y y)
      by exact (dot_apply_symmetric P hs x z @ ap (dot x) e3 @ (dot_apply_symmetric P hs x y)^).
    assert (q : dot (z + - y) (z + - y) = 0).
    { rewrite dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, a, (dot_comm z y), b.
      ring_paths. }
    pose proof (dot_self_zero _ q) as w.
    apply path_forall. intro i. pose proof (ap10 w i) as wi.
    change (z i + - y i = 0) in wi.
    refine (_ @ ap (fun t => t + y i) wi @ _); ring_paths.
  Qed.

End Cube.
