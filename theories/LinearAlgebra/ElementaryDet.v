(** The determinants of the factors in LinearAlgebra/ElementaryFactor.
    The switch of two distinct rows of the identity is the identity with
    its rows permuted by a transposition, so its determinant is [-1]
    ([det_swap_rows]). The clearing [clear_matrix c k], [c k = 0], has
    transpose the identity with row [k] replaced by [e_k - c]; by
    linearity in that row its determinant is [1] plus the determinant of
    the identity with row [k] replaced by [-c], which is [-c k = 0]
    ([det_row_replace]: replacing row [k] of the identity by [v] gives
    determinant [v k], since [v - v k e_k] leaves column [k] zero).

    Original.

    Contents:
    1. Replacing one row of the identity
    2. Switches
    3. Clearings

    Layer: LinearAlgebra.
    Dependencies: Determinant, RowSwitch, ClearColumn; Algebra
    SymmetricGroup, FreeModule, Matrix, CRingTactic; Hierarchy FinSets,
    Operations, Notations, Monoid, Ring; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Algebra Require Import SymmetricGroup FreeModule Matrix CRingTactic.
From Quince.LinearAlgebra Require Import Determinant RowSwitch ClearColumn.

Local Open Scope hierarchy_scope.

Section ElementaryDet.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Replacing one row of the identity *)

  (** The identity with row [k] replaced by [v]. *)
  Definition replace_row {n : nat} (k : Fin n) (v : Fin n -> R) : matrix (R := R) n n
    := fun i j => match dec_paths i k with inl _ => v j | inr _ => kronecker n i j end.

  Example replace_row_at {n : nat} (k : Fin n) (v : Fin n -> R) : replace_row k v k = v.
  Proof.
    apply path_forall; intros j. unfold replace_row.
    destruct (dec_paths k k) as [_ | ne]; [reflexivity | elim (ne idpath)].
  Qed.

  Lemma replace_row_other {n : nat} (k : Fin n) (v : Fin n -> R) (i : Fin n) (q : i <> k)
    : replace_row k v i = identity_matrix n i.
  Proof.
    apply path_forall; intros j. unfold replace_row.
    destruct (dec_paths i k) as [p | _]; [elim (q p) | reflexivity].
  Qed.

  Theorem det_row_replace {n : nat} (k : Fin n) (v : Fin n -> R) : det (replace_row k v) = v k.
  Proof.
    pose (w := fun j => v j - v k * kronecker n k j).
    rewrite (det_row_plus (replace_row k v) (replace_row k (fun j => v k * kronecker n k j))
               (replace_row k w) k).
    2: { intros j. rewrite !replace_row_at. unfold w. cring_paths. }
    2: { intros i q. rewrite !replace_row_other; [reflexivity | exact q | exact q]. }
    2: { intros i q. rewrite !replace_row_other; [reflexivity | exact q | exact q]. }
    rewrite (det_row_scale _ (identity_matrix n) k (v k)).
    2: { intros j. rewrite replace_row_at. reflexivity. }
    2: { intros i q. exact (replace_row_other k _ i q). }
    rewrite det_identity.
    assert (z : det (replace_row k w) = 0).
    { refine ((det_transpose _)^ @ det_zero_row _ k _). intros j. unfold replace_row.
      destruct (dec_paths j k) as [p | q].
      - destruct p. unfold w. rewrite kronecker_refl. cring_paths.
      - exact (kronecker_neq n j k q). }
    rewrite z. cring_paths.
  Qed.

  (** * 2. Switches *)

  Lemma switch_row_matrix_swap {n : nat} (r1 r2 : Fin n)
    : switch_row_matrix (R := R) r1 r2 = fun i => identity_matrix n (swap r1 r2 i).
  Proof.
    apply path_forall; intros i. apply path_forall; intros j.
    unfold switch_row_matrix, switch_row.
    destruct (dec_paths i r1) as [p | p].
    - destruct p. rewrite swap_l. reflexivity.
    - destruct (dec_paths i r2) as [p' | p'].
      + destruct p'. rewrite swap_r. reflexivity.
      + rewrite (swap_other r1 r2 i p p'). reflexivity.
  Qed.

  Theorem det_switch_row_matrix {n : nat} (r1 r2 : Fin n) (ne : r1 <> r2)
    : det (switch_row_matrix (R := R) r1 r2) = - 1.
  Proof.
    rewrite switch_row_matrix_swap, (det_swap_rows r1 r2 ne), det_identity. reflexivity.
  Qed.

  (** * 3. Clearings *)

  Theorem det_clear_matrix {n : nat} (c : Fin n -> R) (k : Fin n) (h : c k = 0)
    : det (clear_matrix c k) = 1.
  Proof.
    refine ((det_transpose _)^ @ _).
    rewrite (det_row_plus _ (identity_matrix n) (replace_row k (fun j => - c j)) k).
    - rewrite det_identity, det_row_replace, h. cring_paths.
    - intros j. rewrite replace_row_at. change (kronecker n j k - c j * kronecker n k k
                                               = kronecker n k j + - c j).
      rewrite kronecker_refl.
      destruct (dec_paths j k) as [p | q].
      + destruct p. rewrite kronecker_refl. cring_paths.
      + rewrite (kronecker_neq n j k q), (kronecker_neq n k j (fun p => q p^)). cring_paths.
    - intros i q. apply path_forall; intros j.
      change (kronecker n j i - c j * kronecker n k i = kronecker n i j).
      rewrite (kronecker_neq n k i (fun p => q p^)).
      destruct (dec_paths i j) as [p | p'].
      + destruct p. rewrite kronecker_refl. cring_paths.
      + rewrite (kronecker_neq n j i (fun p => p' p^)), (kronecker_neq n i j p'). cring_paths.
    - intros i q. rewrite (replace_row_other k _ i q). apply path_forall; intros j.
      change (kronecker n j i - c j * kronecker n k i = kronecker n i j).
      rewrite (kronecker_neq n k i (fun p => q p^)).
      destruct (dec_paths i j) as [p | p'].
      + destruct p. rewrite kronecker_refl. cring_paths.
      + rewrite (kronecker_neq n j i (fun p => p' p^)), (kronecker_neq n i j p'). cring_paths.
  Qed.

End ElementaryDet.
