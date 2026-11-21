(** The elementary row operations on matrices: adding a multiple of one
    row to another, multiplying a row by a scalar, and interchanging two
    rows; this file has the first two, RowSwitch.v the third. Each is
    left multiplication by its elementary matrix, which is the operation
    applied to the identity matrix. Adding [s] times row [r1] to a
    different row [r2] is undone by adding [- s] times it; over a
    decidable field multiplying a row by a non-zero [s] is undone by
    multiplying it by [/ s].

    Translated from UniMath.Algebra.GaussianElimination.RowOps (Daniel
    Skantz, 2022; sections Add_Row and Mult_Row) into the Coq-HoTT
    foundation, all but three of their lemmas: the commutation of two
    elementary matrices of one kind on the same rows
    ([add_row_mult_matrix_commutes], [scalar_mult_matrix_comm]) and
    adding a multiple of a zero row ([add_row_mult_source_row_zero])
    are not ported. It is over section 9's
    matrices and section 11's invertible matrices. The operations are
    defined entrywise by the kernel's decidable paths on [Fin m], and
    the elementary matrices as the operations on the identity, where
    upstream builds them from standard basis vectors.

    Contents:
    1. Rows of the identity
    2. Adding a multiple of a row
    3. Multiplying a row by a scalar

    Layer: LinearAlgebra.

    Provenance: UniMath; module UniMath.Algebra.GaussianElimination.RowOps
    (Add_Row, Mult_Row); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 465
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring
  Field DecField CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import LinearMap.

Local Open Scope hierarchy_scope.

Section RowOps.

  Context {R : Type} `{IsCommutativeRing R}.

  (** * 1. Rows of the identity *)

  Lemma sum_fin_identity_l {m n : nat} (A : matrix (R := R) m n) (i : Fin m) (j : Fin n)
    : sum_fin m (fun l => identity_matrix m i l * A l j) = A i j.
  Proof.
    unfold identity_matrix. refine (sum_fin_single m _ i _ @ _).
    - intros l q. rewrite (kronecker_neq m i l (fun p => q p^)). exact (ring_mult_0_l _).
    - rewrite kronecker_refl. exact (monoid_unit_l (op := mult) _).
  Qed.

  (** * 2. Adding a multiple of a row *)

  (** Add [s] times row [r1] to row [r2]. *)
  Definition add_row_mult {m n : nat} (r1 r2 : Fin m) (s : R) (A : matrix (R := R) m n)
    : matrix m n
    := fun i j => match dec_paths i r2 with
                  | inl _ => A r2 j + s * A r1 j
                  | inr _ => A i j
                  end.

  Example add_row_mult_last (s : R) (A : matrix (R := R) 2 2) (j : Fin 2)
    : add_row_mult fin_zero fin_last s A fin_last j = A fin_last j + s * A fin_zero j
    := idpath.

  Lemma add_row_mult_target {m n : nat} (r1 r2 : Fin m) (s : R) (A : matrix (R := R) m n)
    (i : Fin m) (p : i = r2) (j : Fin n) : add_row_mult r1 r2 s A i j = A r2 j + s * A r1 j.
  Proof. unfold add_row_mult. destruct (dec_paths i r2) as [_ | q]; [reflexivity | elim (q p)]. Qed.

  Lemma add_row_mult_other {m n : nat} (r1 r2 : Fin m) (s : R) (A : matrix (R := R) m n)
    (i : Fin m) (q : i <> r2) (j : Fin n) : add_row_mult r1 r2 s A i j = A i j.
  Proof. unfold add_row_mult. destruct (dec_paths i r2) as [p | _]; [elim (q p) | reflexivity]. Qed.

  Definition add_row_mult_matrix {m : nat} (r1 r2 : Fin m) (s : R) : matrix (R := R) m m
    := add_row_mult r1 r2 s (identity_matrix m).

  Example add_row_mult_matrix_def {m : nat} (r1 r2 : Fin m) (s : R)
    : add_row_mult_matrix r1 r2 s = add_row_mult r1 r2 s (identity_matrix m) := idpath.

  Context `{Funext}.

  Theorem add_row_mult_as_matrix {m n : nat} (r1 r2 : Fin m) (s : R) (A : matrix (R := R) m n)
    : matrix_mult (add_row_mult_matrix r1 r2 s) A = add_row_mult r1 r2 s A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    unfold matrix_mult, add_row_mult_matrix, add_row_mult.
    destruct (dec_paths i r2) as [p | p].
    - refine (sum_fin_ext m _ _ (fun l => ring_distr_r _ _ _) @ sum_fin_plus (A := R) m _ _ @ _).
      refine (ap011 plus (sum_fin_identity_l A r2 j) _).
      refine (sum_fin_ext m _ _ (fun l => (sg_assoc (op := mult) _ _ _)^) @ _).
      exact ((sum_fin_mult_l s m _)^ @ ap (mult s) (sum_fin_identity_l A r1 j)).
    - exact (sum_fin_identity_l A i j).
  Qed.

  Theorem add_row_mult_matrix_plus {m : nat} (r1 r2 : Fin m) (ne : r1 <> r2) (s t : R)
    : matrix_mult (add_row_mult_matrix r1 r2 s) (add_row_mult_matrix r1 r2 t)
      = add_row_mult_matrix r1 r2 (s + t).
  Proof.
    refine (add_row_mult_as_matrix r1 r2 s _ @ _).
    apply path_forall; intro i; apply path_forall; intro j. unfold add_row_mult_matrix.
    destruct (dec_paths i r2) as [p | q].
    - rewrite (add_row_mult_target _ _ _ _ i p), (add_row_mult_target _ _ _ _ i p),
        (add_row_mult_target _ _ _ _ r2 idpath), (add_row_mult_other _ _ _ _ r1 ne).
      cring_paths.
    - rewrite !(add_row_mult_other _ _ _ _ i q). reflexivity.
  Qed.

  Lemma add_row_mult_matrix_zero {m : nat} (r1 r2 : Fin m) (ne : r1 <> r2)
    : add_row_mult_matrix r1 r2 0 = identity_matrix m.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold add_row_mult_matrix.
    destruct (dec_paths i r2) as [p | q].
    - rewrite (add_row_mult_target _ _ _ _ i p), p, ring_mult_0_l. exact (monoid_unit_r _).
    - exact (add_row_mult_other _ _ _ _ i q j).
  Qed.

  Theorem add_row_mult_matrix_inverse {m : nat} (r1 r2 : Fin m) (ne : r1 <> r2) (s : R)
    : matrix_inverse (add_row_mult_matrix r1 r2 s) (add_row_mult_matrix r1 r2 (- s)).
  Proof.
    split; refine (add_row_mult_matrix_plus r1 r2 ne _ _ @ _);
      refine (_ @ add_row_mult_matrix_zero r1 r2 ne); apply ap.
    - exact (group_inv_r (op := plus) s).
    - exact (group_inv_l (op := plus) s).
  Qed.

End RowOps.

(** * 3. Multiplying a row by a scalar *)

Section ScaleRow.

  Context {R : Type} `{IsCommutativeRing R}.

  Definition scale_row {m n : nat} (r : Fin m) (s : R) (A : matrix (R := R) m n) : matrix m n
    := fun i j => match dec_paths i r with
                  | inl _ => s * A i j
                  | inr _ => A i j
                  end.

  Example scale_row_first (s : R) (A : matrix (R := R) 2 2) (j : Fin 2)
    : scale_row fin_zero s A fin_zero j = s * A fin_zero j := idpath.

  Lemma scale_row_target {m n : nat} (r : Fin m) (s : R) (A : matrix (R := R) m n)
    (i : Fin m) (p : i = r) (j : Fin n) : scale_row r s A i j = s * A i j.
  Proof. unfold scale_row. destruct (dec_paths i r) as [_ | q]; [reflexivity | elim (q p)]. Qed.

  Lemma scale_row_other {m n : nat} (r : Fin m) (s : R) (A : matrix (R := R) m n)
    (i : Fin m) (q : i <> r) (j : Fin n) : scale_row r s A i j = A i j.
  Proof. unfold scale_row. destruct (dec_paths i r) as [p | _]; [elim (q p) | reflexivity]. Qed.

  Definition scale_row_matrix {m : nat} (r : Fin m) (s : R) : matrix (R := R) m m
    := scale_row r s (identity_matrix m).

  Example scale_row_matrix_def {m : nat} (r : Fin m) (s : R)
    : scale_row_matrix r s = scale_row r s (identity_matrix m) := idpath.

  Context `{Funext}.

  Theorem scale_row_as_matrix {m n : nat} (r : Fin m) (s : R) (A : matrix (R := R) m n)
    : matrix_mult (scale_row_matrix r s) A = scale_row r s A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    unfold matrix_mult, scale_row_matrix, scale_row.
    destruct (dec_paths i r) as [p | p].
    - refine (sum_fin_ext m _ _ (fun l => (sg_assoc (op := mult) _ _ _)^) @ _).
      exact ((sum_fin_mult_l s m _)^ @ ap (mult s) (sum_fin_identity_l A i j)).
    - exact (sum_fin_identity_l A i j).
  Qed.

  Theorem scale_row_matrix_mult {m : nat} (r : Fin m) (s t : R)
    : matrix_mult (scale_row_matrix r s) (scale_row_matrix r t) = scale_row_matrix r (s * t).
  Proof.
    refine (scale_row_as_matrix r s _ @ _).
    apply path_forall; intro i; apply path_forall; intro j. unfold scale_row_matrix.
    destruct (dec_paths i r) as [p | q].
    - rewrite !(scale_row_target _ _ _ i p). exact (sg_assoc (op := mult) _ _ _).
    - rewrite !(scale_row_other _ _ _ i q). reflexivity.
  Qed.

  Lemma scale_row_matrix_one {m : nat} (r : Fin m) : scale_row_matrix r 1 = identity_matrix m.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold scale_row_matrix.
    destruct (dec_paths i r) as [p | q].
    - rewrite (scale_row_target _ _ _ i p). exact (monoid_unit_l (op := mult) _).
    - exact (scale_row_other _ _ _ i q j).
  Qed.

End ScaleRow.

Section ScaleRowField.

  Context `{Funext} {F : Type} `{IsDecField F}.

  Theorem scale_row_matrix_inverse {m : nat} (r : Fin m) (s : F) (ns : s <> 0)
    : matrix_inverse (scale_row_matrix r s) (scale_row_matrix r (/ s)).
  Proof.
    split; refine (scale_row_matrix_mult r _ _ @ _); refine (_ @ scale_row_matrix_one r);
      apply ap.
    - exact (decfield_mult_inv s ns).
    - exact (decfield_inv_l s ns).
  Qed.

End ScaleRowField.
