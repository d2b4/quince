(** Orthogonal matrices and Householder reflections over an ordered
    field. [Q] is orthogonal when [Qᵀ Q = I]; it keeps dot products, so
    its columns are orthonormal. The reflection in the hyperplane
    orthogonal to [w ≠ 0] is [H = I - (2 / wᵀw) w wᵀ], which sends [v]
    to [v - (2 wᵀv / wᵀw) w]. It is symmetric and its own inverse, so
    orthogonal, and for [|u| = |e|] with [u ≠ e] the reflection in
    [u - e] sends [e] to [u]. Hence every unit vector is the [j]-th
    column of an orthogonal matrix: the identity when it is the [j]-th
    basis vector, the reflection otherwise, decided by trichotomy.
    SpectralSymmetric uses this to deflate a symmetric matrix at an
    eigenvector.

    Original, by the route of docs/hints/11-linear-algebra.md (the
    spectral theorem, step 6).

    Contents:
    1. Orthogonal matrices
    2. Householder reflections
    3. A unit vector as a column of an orthogonal matrix

    Layer: LinearAlgebra.
    Dependencies: DotProduct, EuclideanNorm, VectorSpace, Dual,
    Symmetric; Algebra Module, FreeModule, Matrix, MatrixRing,
    MatrixTranspose, CRingTactic; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Hierarchy FinSets, Operations, Notations, Monoid,
    Group, Ring, Field, OrderedRing, OrderedField; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations
  Monoid Group Ring Field OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace Dual Symmetric DotProduct EuclideanNorm.

Local Open Scope hierarchy_scope.

Section Householder.

  Context `{Funext} {F : Type} `{IsOrderedField F}.

  (** * 1. Orthogonal matrices *)

  Definition matrix_orthogonal {n : nat} (Q : matrix (R := F) n n) : Type
    := matrix_mult (matrix_transpose Q) Q = identity_matrix n.

  Example orthogonal_identity (n : nat) : matrix_orthogonal (identity_matrix (R := F) n).
  Proof.
    unfold matrix_orthogonal.
    rewrite matrix_transpose_identity. exact (matrix_mult_identity_r _).
  Qed.

  (** Two matrices with the same action are equal. *)
  Lemma matrix_eq_of_apply {m n : nat} (A B : matrix (R := F) m n)
    (e : forall v, matrix_apply A v = matrix_apply B v) : A = B.
  Proof.
    refine ((matrix_apply_of_hom A)^ @ _ @ matrix_apply_of_hom B).
    exact (ap matrix_of_hom (path_forall _ _ e)).
  Qed.

  Lemma orthogonal_dot {n : nat} (Q : matrix (R := F) n n) (hQ : matrix_orthogonal Q)
    (v w : fvec n) : dot (matrix_apply Q v) (matrix_apply Q w) = dot v w.
  Proof.
    rewrite dot_matrix_apply, <- matrix_apply_mult, hQ, matrix_apply_identity.
    reflexivity.
  Qed.

  Lemma orthogonal_col_dot {n : nat} (Q : matrix (R := F) n n) (hQ : matrix_orthogonal Q)
    (i j : Fin n) : dot (matrix_col Q i) (matrix_col Q j) = kronecker n i j.
  Proof.
    rewrite <- !matrix_apply_fbasis, orthogonal_dot, dot_fbasis_r, fbasis_at by exact hQ.
    exact (kronecker_symm _ _ _).
  Qed.

  Lemma orthogonal_mult {n : nat} (P Q : matrix (R := F) n n)
    (hP : matrix_orthogonal P) (hQ : matrix_orthogonal Q)
    : matrix_orthogonal (matrix_mult P Q).
  Proof.
    unfold matrix_orthogonal in *.
    rewrite matrix_transpose_mult, <- matrix_mult_assoc, (matrix_mult_assoc _ P Q), hP,
      matrix_mult_identity_l.
    exact hQ.
  Qed.

  (** * 2. Householder reflections *)

  Definition householder {n : nat} (w : fvec (R := F) n) : matrix (R := F) n n
    := fun i j => kronecker n i j - 2 / dot w w * (w i * w j).

  Lemma householder_symmetric {n : nat} (w : fvec (R := F) n)
    : matrix_symmetric (householder w).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    unfold matrix_transpose, householder. rewrite (kronecker_symm n j i).
    cring_paths.
  Qed.

  Lemma householder_apply {n : nat} (w v : fvec (R := F) n)
    : matrix_apply (householder w) v = v - scalar (2 / dot w w * dot w v) w.
  Proof.
    apply path_forall; intro i.
    refine (sum_fin_ext n _ (fun l => identity_matrix n i l * v l
                                      + - (2 / dot w w * w i * (w l * v l)))
              (fun l => _) @ _).
    - change ((kronecker n i l - 2 / dot w w * (w i * w l)) * v l
              = kronecker n i l * v l + - (2 / dot w w * w i * (w l * v l))).
      cring_paths.
    - rewrite sum_fin_plus, sum_fin_neg, <- sum_fin_mult_l.
      refine (ap (fun x => x + _) (ap10 (matrix_apply_identity v) i) @ _).
      change (v i + - (2 / dot w w * w i * dot w v)
              = v i + - (2 / dot w w * dot w v * w i)).
      cring_paths.
  Qed.

  (** [c s = 2] for [c = 2 / s]. *)
  Lemma two_div_mult (s : F) (hs : 0 < s) : 2 / s * s = 2.
  Proof.
    assert (e : 2 / s * s = 2 * (s / s)) by cring_paths.
    rewrite e, (decfield_mult_inv s (fun z => ne_of_lt _ _ hs z^)).
    exact (monoid_unit_r (op := mult) _).
  Qed.

  Lemma householder_involutive {n : nat} (w v : fvec (R := F) n) (hw : 0 < dot w w)
    : matrix_apply (householder w) (matrix_apply (householder w) v) = v.
  Proof.
    rewrite !householder_apply, dot_plus_r, dot_neg_r, !dot_scalar_r.
    pose proof (two_div_mult _ hw) as hc.
    set (c := 2 / dot w w) in *. set (s := dot w w) in *. set (a := dot w v).
    apply path_forall; intro i.
    change (v i + - (c * a * w i) + - (c * (a + - (c * a * s)) * w i) = v i).
    assert (e : c * (a + - (c * a * s)) = c * a - c * a * (c * s)) by cring_paths.
    rewrite e, hc.
    cring_paths.
  Qed.

  Lemma householder_orthogonal {n : nat} (w : fvec (R := F) n) (hw : 0 < dot w w)
    : matrix_orthogonal (householder w).
  Proof.
    unfold matrix_orthogonal. rewrite householder_symmetric.
    apply matrix_eq_of_apply; intro v.
    rewrite matrix_apply_mult, householder_involutive, matrix_apply_identity by exact hw.
    reflexivity.
  Qed.

  Lemma householder_swap {n : nat} (u e : fvec (R := F) n) (hu : dot u u = dot e e)
    (hw : 0 < dot (u - e) (u - e)) : matrix_apply (householder (u - e)) e = u.
  Proof.
    rewrite householder_apply.
    assert (hs : dot (u - e) (u - e) = - (2 * dot (u - e) e)).
    { rewrite !dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, (dot_comm e u), hu.
      cring_paths. }
    assert (hca : 2 / dot (u - e) (u - e) * dot (u - e) e = - 1).
    { assert (q : 2 / dot (u - e) (u - e) * dot (u - e) e
                  = - (dot (u - e) (u - e) / dot (u - e) (u - e))).
      { refine (_ @ ap (fun x => - (x / dot (u - e) (u - e))) hs^). cring_paths. }
      rewrite q, (decfield_mult_inv _ (fun z => ne_of_lt _ _ hw z^)). reflexivity. }
    rewrite hca.
    apply path_forall; intro i.
    change (e i + - (- 1 * (u i + - e i)) = u i).
    cring_paths.
  Qed.

  (** The reflection in a basis vector negates it. *)
  Example householder_fbasis {n : nat} (j : Fin n)
    : matrix_apply (householder (fbasis (R := F) n j)) (fbasis n j) = - fbasis n j.
  Proof.
    rewrite householder_apply, dot_fbasis_r, fbasis_at, kronecker_refl.
    assert (e1 : / (1 : F) = 1).
    { refine ((monoid_unit_l (op := mult) (/ (1 : F)))^ @ _).
      exact (decfield_mult_inv (1 : F) (fun z => ne_of_lt _ _ strict_ordered_ring_zero_lt_one z^)). }
    rewrite e1. apply path_forall; intro i.
    change (fbasis n j i + - (2 * 1 * 1 * fbasis n j i) = - fbasis n j i).
    cring_paths.
  Qed.

  (** * 3. A unit vector as a column of an orthogonal matrix *)

  Theorem orthogonal_with_col {n : nat} (u : fvec (R := F) n) (hu : dot u u = 1) (j : Fin n)
    : {Q : matrix n n & prod (matrix_orthogonal Q) (matrix_col Q j = u)}.
  Proof.
    pose (e := fbasis (R := F) n j).
    assert (he : dot e e = 1)
      by (unfold e; rewrite dot_fbasis_r, fbasis_at; exact (kronecker_refl _ _)).
    destruct (ordered_field_trichotomy 0 (dot (u - e) (u - e))) as [[l | z] | l].
    - exists (householder (u - e)). refine (householder_orthogonal _ l, _).
      rewrite <- matrix_apply_fbasis. exact (householder_swap u e (hu @ he^) l).
    - exists (identity_matrix n). refine (orthogonal_identity n, _).
      rewrite <- matrix_apply_fbasis, matrix_apply_identity.
      exact (group_eq_of_op_inv (op := plus) _ _ (dot_self_zero _ z^))^.
    - elim (strict_ordered_ring_lt_not_le _ _ l (dot_self_nonneg _)).
  Qed.

End Householder.
