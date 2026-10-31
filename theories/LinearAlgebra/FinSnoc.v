(** Families of vectors on [Fin (S k)]: a family on [Fin k] extended
    by one last member (Hierarchy/FinSnoc's [fin_snoc]), and vectors of
    [Fⁿ] extended by a last entry [0]. A combination of a family with one more member is the combination of
    the first ones plus the last coefficient times the last member;
    extending by [0] commutes with combining, and keeps a family
    independent. PivotedBases peels the last column of a matrix with
    them.
    Original over section 11's VectorSpace and section 9's
    FreeModuleRec. [fin_snoc] and [fin_snoc_eta] moved to
    Hierarchy/FinSnoc on 2026-10-30.
    Contents:
    1. Extending a family
    2. Extending vectors by zero
    Layer: LinearAlgebra.
    Dependencies: VectorSpace; Algebra Module, FreeModule,
    FreeModuleRec; Hierarchy Operations, Notations, Monoid, Group, Ring,
    Field, DecField, FinSets, FinSnoc; HoTT Basics, Types.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid Group Ring Field
  DecField.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import VectorSpace.

Local Open Scope hierarchy_scope.

(** * 1. Extending a family *)

Section FinSnoc.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  Lemma fvec_rec_snoc {n k : nat} (f : Fin k -> fvec (R := F) n) (y : fvec n) (c : fvec (S k))
    : fvec_rec (S k) (fin_snoc f y) c = fvec_rec k f (fun j => c (inl j)) + scalar (c (inr tt)) y.
  Proof. reflexivity. Qed.

  (** * 2. Extending vectors by zero *)

  (** Extending vectors by [0] commutes with combining them. *)
  Lemma fvec_rec_ext0 {n d : nat} (us : Fin d -> fvec (R := F) n) (c : fvec d)
    : fvec_rec d (fun a => fin_snoc (us a) 0) c = fin_snoc (fvec_rec d us c) 0.
  Proof.
    refine ((matrix_apply_columns (fun i a => fin_snoc (us a) 0 i) c)^ @ _
              @ ap (fun v => fin_snoc v 0) (matrix_apply_columns (fun i a => us a i) c)).
    apply path_forall; intros [j | []]; [reflexivity |].
    exact (sum_fin_vanish d _ (fun a => ring_mult_0_l _)).
  Qed.

  Lemma lin_indep_ext0 {n d : nat} (us : Fin d -> fvec (R := F) n) (b : lin_indep (R := F) us)
    : lin_indep (R := F) (fun a => fin_snoc (us a) 0).
  Proof.
    intros c z. apply b. apply path_forall; intro j.
    exact (ap10 ((fvec_rec_ext0 us c)^ @ z) (inl j)).
  Qed.

End FinSnoc.
