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
    Dependencies: Determinant, Adjugate, RowSwitch, ClearColumn; Algebra
    SymmetricGroup, FreeModule, Matrix, CRingTactic; Hierarchy FinSets, Update,
    Operations, Notations, Monoid, Ring; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring Update.
From Quince.Algebra Require Import SymmetricGroup FreeModule Matrix CRingTactic.
From Quince.LinearAlgebra Require Import Determinant Adjugate RowSwitch ClearColumn.

Local Open Scope hierarchy_scope.

Section ElementaryDet.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** * 1. Replacing one row of the identity *)

  (** [update_row (identity_matrix n) k v] is the identity with row [k]
      replaced by [v]. *)
  Theorem det_row_replace {n : nat} (k : Fin n) (v : Fin n -> R)
    : det (update_row (identity_matrix n) k v) = v k.
  Proof.
    pose (w := fun j => v j - v k * kronecker n k j).
    rewrite (det_row_plus (update_row (identity_matrix n) k v)
               (update_row (identity_matrix n) k (fun j => v k * kronecker n k j))
               (update_row (identity_matrix n) k w) k).
    2: { intros j. rewrite !update_row_at. unfold w. cring_paths. }
    2: { intros i q. rewrite !update_row_other; [reflexivity | exact q | exact q]. }
    2: { intros i q. rewrite !update_row_other; [reflexivity | exact q | exact q]. }
    rewrite (det_row_scale _ (identity_matrix n) k (v k)).
    2: { intros j. rewrite update_row_at. reflexivity. }
    2: { intros i q. exact (update_row_other _ k _ i q). }
    rewrite det_identity.
    assert (z : det (update_row (identity_matrix n) k w) = 0).
    { refine ((det_transpose _)^ @ det_zero_row _ k _). intros j. unfold update_row, update.
      destruct (dec_paths k j) as [p | q].
      - rewrite transport_const. unfold w. rewrite kronecker_refl. cring_paths.
      - exact (kronecker_neq n j k (fun p => q p^)). }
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
    rewrite (det_row_plus _ (identity_matrix n)
               (update_row (identity_matrix n) k (fun j => - c j)) k).
    - rewrite det_identity, det_row_replace, h. cring_paths.
    - intros j. rewrite update_row_at. change (kronecker n j k - c j * kronecker n k k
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
    - intros i q. rewrite (update_row_other _ k _ i q). apply path_forall; intros j.
      change (kronecker n j i - c j * kronecker n k i = kronecker n i j).
      rewrite (kronecker_neq n k i (fun p => q p^)).
      destruct (dec_paths i j) as [p | p'].
      + destruct p. rewrite kronecker_refl. cring_paths.
      + rewrite (kronecker_neq n j i (fun p => p' p^)), (kronecker_neq n i j p'). cring_paths.
  Qed.

End ElementaryDet.
