(** Equivalence relation closure via graph paths.

    Translated from UniMath.Combinatorics.Equivalence_Relations
    (Floris van Doorn, 2017) into the Coq-HoTT foundation.

    Given an arbitrary relation R on a type V, constructs the smallest
    equivalence relation containing R.  The construction truncates
    paths in the symmetric closure of R, yielding an HProp-valued
    relation.  The universal property (minimality) is proved.

    Layer: Combinatorics.

    Provenance: UniMath; module UniMath.Combinatorics.Equivalence_Relations;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 35 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Orders.
From Quince.Combinatorics Require Import GraphPaths.

(** * The closure relation *)

Definition eqrel_closure {V : Type} (R : Relation V) : Relation V :=
  fun x y => merely (gpaths (symmetric_closure R) x y).

(** * Proof that eqrel_closure is an equivalence relation *)

Global Instance reflexive_eqrel_closure {V : Type} (R : Relation V)
  : Reflexive (eqrel_closure R).
Proof.
  intro x. exact (tr (gnil x)).
Qed.

Global Instance symmetric_eqrel_closure {V : Type} (R : Relation V)
  : Symmetric (eqrel_closure R).
Proof.
  intros x y. apply Trunc_functor. apply greverse_in_closure.
Qed.

Global Instance transitive_eqrel_closure {V : Type} (R : Relation V)
  : Transitive (eqrel_closure R).
Proof.
  intros x y z p q.
  strip_truncations.
  exact (tr (gconcat p q)).
Qed.

Global Instance isequivrel_eqrel_closure {V : Type} (R : Relation V)
  : IsEquivRel (eqrel_closure R).
Proof.
  constructor; exact _.
Qed.

(** * Universal property: minimality *)

(** Any equivalence relation S that contains R also contains eqrel_closure R. *)
Lemma eqrel_closure_minimal {V : Type} {R : Relation V}
    (S : Relation V)
    `{!Reflexive S, !Symmetric S, !Transitive S}
    `{forall x y, IsHProp (S x y)}
    (Hsub : forall x y, R x y -> S x y)
    {x y : V}
  : eqrel_closure R x y -> S x y.
Proof.
  apply Trunc_rec. revert x. apply gpaths_ind.
  - apply reflexivity.
  - intros u v r _ HS. refine (transitivity _ HS).
    destruct r as [r|r].
    + exact (Hsub u v r).
    + exact (symmetry _ _ (Hsub v u r)).
Qed.
