(** Square block matrices with a corner: [block_corner M a] has [M] in
    its top-left block, [a] in the bottom-right corner and zeros
    elsewhere. Blocks multiply and transpose blockwise; the identity and
    a diagonal matrix are blocks; and a symmetric matrix whose last
    column is [a] times the last basis vector is the block of its
    top-left part and [a]. SpectralSymmetric deflates a symmetric matrix
    with these.

    Original, by the route of docs/hints/11-linear-algebra.md (the
    spectral theorem, step 6), which names the block [block_last].

    Contents:
    1. Blocks and their algebra

    Layer: LinearAlgebra.
    Dependencies: Symmetric, BackSubstitution, FinSnoc; Algebra
    FreeModule, Matrix, MatrixTranspose, CRingTactic; Combinatorics
    ListSum, FiniteSum; Hierarchy FinSets, FinSnoc, Operations, Notations, Monoid,
    Ring; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixTranspose CRingTactic.
From Quince.LinearAlgebra Require Import Symmetric BackSubstitution FinSnoc.

Local Open Scope hierarchy_scope.

(** * 1. Blocks and their algebra

    [block_corner M a] has [M] in its top-left block, [a] in the
    bottom-right corner and zeros elsewhere. *)

Section Blocks.

  Context `{Funext} {F : Type} `{IsCommutativeRing F}.

  Definition block_corner {n : nat} (M : matrix (R := F) n n) (a : F)
    : matrix (R := F) (S n) (S n)
    := fun i j => match i, j with
                  | inl i, inl j => M i j
                  | inr _, inr _ => a
                  | _, _ => 0
                  end.

  Example block_corner_at {n : nat} (M : matrix (R := F) n n) (a : F) (i : Fin n)
    : prod (block_corner M a (inr tt) (inr tt) = a) (block_corner M a (inl i) (inr tt) = 0)
    := (idpath, idpath).

  Lemma block_corner_identity {n : nat}
    : block_corner (identity_matrix (R := F) n) 1 = identity_matrix (S n).
  Proof.
    apply path_forall; intros [i | []]; apply path_forall; intros [j | []];
      unfold block_corner, identity_matrix.
    - exact (kronecker_inl_inl i j)^.
    - exact (kronecker_inl_inr i)^.
    - exact (kronecker_inr_inl j)^.
    - exact (kronecker_refl _ _)^.
  Qed.

  Lemma block_corner_transpose {n : nat} (M : matrix (R := F) n n) (a : F)
    : matrix_transpose (block_corner M a) = block_corner (matrix_transpose M) a.
  Proof.
    apply path_forall; intros [i | []]; apply path_forall; intros [j | []]; reflexivity.
  Qed.

  Lemma block_corner_mult {n : nat} (M N : matrix (R := F) n n) (a b : F)
    : matrix_mult (block_corner M a) (block_corner N b)
      = block_corner (matrix_mult M N) (a * b).
  Proof.
    apply path_forall; intros [i | []]; apply path_forall; intros [j | []];
      unfold matrix_mult, block_corner; cbn.
    - rewrite ring_mult_0_l, (monoid_unit_r (op := plus)). reflexivity.
    - rewrite (sum_fin_ext n _ (fun _ => 0) (fun k => ring_mult_0_r _)), sum_fin_zero.
      cring_paths.
    - rewrite (sum_fin_ext n _ (fun _ => 0) (fun k => ring_mult_0_l _)), sum_fin_zero.
      cring_paths.
    - rewrite (sum_fin_ext n _ (fun _ => 0) (fun k => ring_mult_0_l _)), sum_fin_zero.
      cring_paths.
  Qed.

  Lemma block_corner_diag {n : nat} (d : fvec (R := F) n) (a : F)
    : block_corner (matrix_diag d) a = matrix_diag (fin_snoc d a).
  Proof.
    apply path_forall; intros [i | []]; apply path_forall; intros [j | []];
      unfold block_corner, matrix_diag, fin_snoc.
    - rewrite kronecker_inl_inl. reflexivity.
    - rewrite kronecker_inl_inr. exact (ring_mult_0_r _)^.
    - rewrite kronecker_inr_inl. exact (ring_mult_0_r _)^.
    - rewrite kronecker_refl. exact (monoid_unit_r (op := mult) _)^.
  Qed.

  Lemma symmetric_top {n : nat} (M : matrix (R := F) (S n) (S n)) (hM : matrix_symmetric M)
    : matrix_symmetric (matrix_top M).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    exact (ap10 (ap10 hM (inl i)) (inl j)).
  Qed.

  (** A symmetric matrix whose last column is [a e] is a block matrix. *)
  Lemma block_corner_of_col {n : nat} (M : matrix (R := F) (S n) (S n))
    (hM : matrix_symmetric M) (a : F)
    (e : forall i, M i (inr tt) = a * kronecker (S n) i (inr tt))
    : M = block_corner (matrix_top M) a.
  Proof.
    apply path_forall; intros [i | []]; apply path_forall; intros [j | []];
      unfold block_corner, matrix_top.
    - reflexivity.
    - rewrite e, kronecker_inl_inr. exact (ring_mult_0_r _).
    - refine ((ap10 (ap10 hM (inr tt)) (inl j))^ @ _).
      change (M (inl j) (inr tt) = 0).
      rewrite e, kronecker_inl_inr. exact (ring_mult_0_r _).
    - rewrite e, kronecker_refl. exact (monoid_unit_r (op := mult) _).
  Qed.

End Blocks.
