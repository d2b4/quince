(** Interchanging two rows of a matrix, the third elementary row
    operation after the two of RowOps.v. Interchanging rows [r1] and
    [r2] is left multiplication by the interchanged identity matrix and
    is its own inverse, so that matrix is invertible. Left
    multiplication by any invertible matrix, in particular by an
    elementary one, does not change the solutions of [A v = b].

    Translated from UniMath.Algebra.GaussianElimination.RowOps (Daniel
    Skantz, 2022; section Switch_Row) into the Coq-HoTT foundation, as
    RowOps.v is, all but interchanging two equal rows or rows with an
    equal entry ([switch_row_equal_rows], [switch_row_equal_entries]),
    which are not ported; the statement on solutions is original.

    Contents:
    1. Interchanging two rows
    2. Solutions are unchanged

    Layer: LinearAlgebra.

    Provenance: UniMath; module UniMath.Algebra.GaussianElimination.RowOps
    (Switch_Row); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 465
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Ring.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import LinearMap RowOps.

Local Open Scope hierarchy_scope.

(** * 1. Interchanging two rows *)

Section SwitchRow.

  Context {R : Type} `{IsCommutativeRing R}.

  Definition switch_row {m n : nat} (r1 r2 : Fin m) (A : matrix (R := R) m n) : matrix m n
    := fun i j => match dec_paths i r1 with
                  | inl _ => A r2 j
                  | inr _ => match dec_paths i r2 with
                             | inl _ => A r1 j
                             | inr _ => A i j
                             end
                  end.

  Example switch_row_last (A : matrix (R := R) 2 2) (j : Fin 2)
    : switch_row fin_zero fin_last A fin_last j = A fin_zero j := idpath.

  Lemma switch_row_former {m n : nat} (r1 r2 : Fin m) (A : matrix (R := R) m n)
    (i : Fin m) (p : i = r1) (j : Fin n) : switch_row r1 r2 A i j = A r2 j.
  Proof. unfold switch_row. destruct (dec_paths i r1) as [_ | q]; [reflexivity | elim (q p)]. Qed.

  Lemma switch_row_latter {m n : nat} (r1 r2 : Fin m) (A : matrix (R := R) m n)
    (i : Fin m) (p : i = r2) (j : Fin n) : switch_row r1 r2 A i j = A r1 j.
  Proof.
    unfold switch_row. destruct (dec_paths i r1) as [p1 | q1].
    - exact (ap (fun k => A k j) (p^ @ p1)).
    - destruct (dec_paths i r2) as [_ | q2]; [reflexivity | elim (q2 p)].
  Qed.

  Lemma switch_row_other {m n : nat} (r1 r2 : Fin m) (A : matrix (R := R) m n)
    (i : Fin m) (q1 : i <> r1) (q2 : i <> r2) (j : Fin n) : switch_row r1 r2 A i j = A i j.
  Proof.
    unfold switch_row. destruct (dec_paths i r1) as [p1 | _]; [elim (q1 p1) |].
    destruct (dec_paths i r2) as [p2 | _]; [elim (q2 p2) | reflexivity].
  Qed.

  Definition switch_row_matrix {m : nat} (r1 r2 : Fin m) : matrix (R := R) m m
    := switch_row r1 r2 (identity_matrix m).

  Example switch_row_matrix_def {m : nat} (r1 r2 : Fin m)
    : switch_row_matrix r1 r2 = switch_row r1 r2 (identity_matrix m) := idpath.

  Context `{Funext}.

  Theorem switch_row_involution {m n : nat} (r1 r2 : Fin m) (A : matrix (R := R) m n)
    : switch_row r1 r2 (switch_row r1 r2 A) = A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    destruct (dec_paths i r1) as [p1 | q1].
    - rewrite (switch_row_former _ _ _ i p1), (switch_row_latter _ _ _ r2 idpath).
      exact (ap (fun k => A k j) p1^).
    - destruct (dec_paths i r2) as [p2 | q2].
      + rewrite (switch_row_latter _ _ _ i p2), (switch_row_former _ _ _ r1 idpath).
        exact (ap (fun k => A k j) p2^).
      + rewrite !(switch_row_other _ _ _ i q1 q2). reflexivity.
  Qed.

  Theorem switch_row_as_matrix {m n : nat} (r1 r2 : Fin m) (A : matrix (R := R) m n)
    : matrix_mult (switch_row_matrix r1 r2) A = switch_row r1 r2 A.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    unfold matrix_mult, switch_row_matrix, switch_row.
    destruct (dec_paths i r1) as [p1 | q1]; [| destruct (dec_paths i r2) as [p2 | q2]];
      exact (sum_fin_identity_l A _ j).
  Qed.

  Theorem switch_row_matrix_inverse {m : nat} (r1 r2 : Fin m)
    : matrix_inverse (switch_row_matrix r1 r2) (switch_row_matrix r1 r2).
  Proof.
    assert (p : matrix_mult (switch_row_matrix r1 r2) (switch_row_matrix r1 r2)
                = identity_matrix m).
    { exact (switch_row_as_matrix r1 r2 _ @ switch_row_involution r1 r2 _). }
    exact (p, p).
  Qed.

  (** * 2. Solutions are unchanged *)

  (** Left multiplication by an invertible matrix keeps the solutions. *)
  Theorem matrix_inverse_solutions {m n : nat} (E E' : matrix (R := R) m m)
    (p : matrix_inverse E E') (A : matrix m n) (v : fvec n) (b : fvec m)
    : matrix_apply A v = b <-> matrix_apply (matrix_mult E A) v = matrix_apply E b.
  Proof.
    split; intro q.
    - exact (matrix_apply_mult E A v @ ap (matrix_apply E) q).
    - refine ((matrix_apply_identity _)^ @ _ @ matrix_apply_identity b).
      refine (ap (fun C => matrix_apply C _) (snd p)^ @ _ @ ap (fun C => matrix_apply C b) (snd p)).
      refine (matrix_apply_mult E' E _ @ _ @ (matrix_apply_mult E' E b)^).
      exact (ap (matrix_apply E') ((matrix_apply_mult E A v)^ @ q)).
  Qed.

End SwitchRow.
