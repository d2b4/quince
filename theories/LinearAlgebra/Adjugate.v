(** The adjugate of a square matrix over a commutative ring. Replacing
    row [r] of [A] by a vector [v] gives [update_row A r v]; the
    determinant is linear in [v], so it sends a finite sum of rows to
    the sum of the determinants. The adjugate has at [(i, j)] the
    determinant of [A] with row [j] replaced by the unit vector [eᵢ].
    Then [Σₖ A_{lk} adj(A)_{kj}] is the determinant of [A] with row [j]
    replaced by [Σₖ A_{lk} eₖ], which is row [l] of [A]: for [l = j]
    this is [A] itself, and otherwise a matrix with two equal rows. So
    [A adj A = det A · I], and its diagonal is the cofactor expansion
    of [det A] along a row, each cofactor in this form rather than as a
    signed minor.

    Original over section 11's Determinant; the statement shapes are
    Mathlib's [Matrix.updateRow], [Matrix.det_updateRow_sum],
    [Matrix.adjugate_apply], [Matrix.mul_adjugate] and
    [Matrix.det_eq_sum_mul_adjugate_row] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [LinearAlgebra.Matrix.Adjugate], 520 lines, whose adjugate is this
    one, defined through Cramer's rule).

    Contents:
    1. Replacing a row
    2. The adjugate
    3. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: Determinant; Algebra FreeModule, Matrix; Combinatorics
    ListSum; Hierarchy Operations, Notations, Monoid, Ring; HoTT Basics,
    Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.

Local Open Scope hierarchy_scope.

Section Adjugate.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Replacing a row *)

  Definition update_row {n : nat} (A : matrix (R := R) n n) (r : Fin n) (v : Fin n -> R)
    : matrix (R := R) n n
    := fun i => match dec_paths i r with inl _ => v | inr _ => A i end.

  Lemma update_row_at {n : nat} (A : matrix (R := R) n n) (r : Fin n) (v : Fin n -> R)
    : update_row A r v r = v.
  Proof. unfold update_row. destruct (dec_paths r r) as [_ | ne]; [reflexivity | elim (ne idpath)]. Qed.

  Lemma update_row_other {n : nat} (A : matrix (R := R) n n) (r : Fin n) (v : Fin n -> R)
    (i : Fin n) (q : i <> r) : update_row A r v i = A i.
  Proof. unfold update_row. destruct (dec_paths i r) as [e | _]; [elim (q e) | reflexivity]. Qed.

  Lemma update_row_self {n : nat} (A : matrix (R := R) n n) (r : Fin n) : update_row A r (A r) = A.
  Proof.
    funext i. unfold update_row. destruct (dec_paths i r) as [e | _]; [exact (ap A e^) | reflexivity].
  Qed.

  Theorem det_update_row_sum {n : nat} (A : matrix (R := R) n n) (r : Fin n) (m : nat)
    (f : Fin m -> Fin n -> R)
    : det (update_row A r (fun j => sum_fin m (fun k => f k j)))
      = sum_fin m (fun k => det (update_row A r (f k))).
  Proof.
    induction m as [| m IH].
    - exact (det_zero_row _ r (fun j => ap10 (update_row_at A r _) j)).
    - refine (det_row_plus _ (update_row A r (fun j => sum_fin m (fun k => f (inl k) j)))
                (update_row A r (f (inr tt))) r _ _ _ @ ap (fun w => w + _) (IH _)).
      + intro j. rewrite !update_row_at. reflexivity.
      + intros i q. rewrite !(update_row_other _ _ _ i q). reflexivity.
      + intros i q. rewrite !(update_row_other _ _ _ i q). reflexivity.
  Qed.

  Theorem det_update_row_scale {n : nat} (A : matrix (R := R) n n) (r : Fin n) (c : R)
    (v : Fin n -> R)
    : det (update_row A r (fun j => c * v j)) = c * det (update_row A r v).
  Proof.
    refine (det_row_scale _ _ r c _ _).
    - intro j. rewrite !update_row_at. reflexivity.
    - intros i q. rewrite !(update_row_other _ _ _ i q). reflexivity.
  Qed.

  (** * 2. The adjugate *)

  Definition adjugate {n : nat} (A : matrix (R := R) n n) : matrix (R := R) n n
    := fun i j => det (update_row A j (fun l => kronecker n i l)).

  Theorem mul_adjugate {n : nat} (A : matrix (R := R) n n)
    : matrix_mult A (adjugate A) = fun i j => det A * kronecker n i j.
  Proof.
    funext i j. unfold matrix_mult, adjugate.
    refine ((sum_fin_ext n _ _ (fun k => det_update_row_scale A j (A i k) _))^ @ _).
    refine ((det_update_row_sum A j n (fun k l => A i k * kronecker n k l))^ @ _).
    refine (ap (fun v => det (update_row A j v)) (ap10 (matrix_mult_identity_r A) i) @ _).
    destruct (dec_paths i j) as [e | q].
    - destruct e. rewrite update_row_self, kronecker_refl. exact (monoid_unit_r _)^.
    - rewrite (kronecker_neq n i j q). refine (_ @ (ring_mult_0_r _)^).
      refine (det_repeated_row i j q _ _). intro l.
      rewrite (update_row_other A j _ i q), update_row_at. reflexivity.
  Qed.

  Theorem det_cofactor_row {n : nat} (A : matrix (R := R) n n) (r : Fin n)
    : det A = sum_fin n (fun k => A r k * adjugate A k r).
  Proof.
    refine (_ @ (ap10 (ap10 (mul_adjugate A) r) r)^).
    rewrite kronecker_refl. exact (monoid_unit_r _)^.
  Qed.

End Adjugate.

(** * 3. Over the two-element field

    The adjugate computes: over the two-element field the adjugate of
    [[1, 1], [1, 0]] is [[0, 1], [1, 1]], the matrix [[d, − b], [− c, a]]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Local Definition fib_matrix : matrix (R := Bool) 2 2
    := fun i j => match i, j with inr _, inr _ => false | _, _ => true end.

  Example update_row_bool
    : (update_row fib_matrix fin_zero (fun _ => false) fin_zero fin_zero,
       update_row fib_matrix fin_zero (fun _ => false) fin_last fin_zero)
      = (false, true)
    := idpath.

  Example adjugate_bool `{Funext}
    : (adjugate fib_matrix fin_zero fin_zero, adjugate fib_matrix fin_zero fin_last,
       adjugate fib_matrix fin_last fin_zero, adjugate fib_matrix fin_last fin_last)
      = (false, true, true, true)
    := idpath.

End Bool.
