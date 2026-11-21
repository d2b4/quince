(** Subtypes of preorders: restricted preorders, down/up types,
    downward closed subsets, and the downward closure operator.

    Translated from UniMath.OrderTheory.Preorders into the Coq-HoTT
    foundation, using Coq-HoTT's PreOrder typeclass instead of
    UniMath's bundled po type.

    Contents:
    1. Subtypes, the subsets of Hierarchy/Subsets
    2. The preorder structure on a subtype [sub_preorder]
    3. Down- and up-types [down_type] [up_type]
    4. Downward closed subsets [IsDownwardClosed]
    5. The downward closure [downward_closure]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Preorders; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 132 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Subsets.

(** * 1. Subtypes *)

(** A subtype of [X] is a subset [X -> HProp] of Hierarchy/Subsets, and
    its carrier is that file's [subset_carrier]. *)

(** * 2. The preorder structure on a subtype *)

Section SubPreorder.

  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context (A : X -> HProp).

  (** The restricted relation on the carrier of a subtype. *)
  Definition sub_rel : Relation (subset_carrier A) :=
    fun a b => R a.1 b.1.

  Global Instance reflexive_sub_rel : Reflexive sub_rel.
  Proof.
    intro a. unfold sub_rel. apply reflexivity.
  Qed.

  Global Instance transitive_sub_rel : Transitive sub_rel.
  Proof.
    intros a b c. unfold sub_rel. apply transitivity.
  Qed.

  Global Instance preorder_sub_rel : PreOrder sub_rel.
  Proof.
    constructor; exact _.
  Qed.

End SubPreorder.

(** * 3. Down- and up-types *)

(** The down-type of y: all x such that R x y. *)
Definition down_type {X : Type} (R : Relation X)
    `{!is_mere_relation X R} (y : X)
  : X -> HProp :=
  fun x => Build_HProp (R x y).

(** The up-type of x: all y such that R x y. *)
Definition up_type {X : Type} (R : Relation X)
    `{!is_mere_relation X R} (x : X)
  : X -> HProp :=
  fun y => Build_HProp (R x y).

(** * 4. Downward closed subsets *)

Section DownwardClosed.

  Context {X : Type} (R : Relation X).

  (** A subtype A is downward closed if whenever x is in A and
      R y x holds, then y is also in A. *)
  Definition IsDownwardClosed (A : X -> HProp) : Type :=
    forall (x : subset_carrier A) (y : X), R y x.1 -> A y.

  (** A downward closed subtype bundles a subtype with a proof
      that it is downward closed, as a record with named projections
      (standards: hierarchy.md, "Sigma types are not packaging"). *)
  Record DownwardClosedSubtype : Type := {
    dc_subtype : X -> HProp ;
    dc_is_downward_closed : IsDownwardClosed dc_subtype
  }.
  Coercion dc_subtype : DownwardClosedSubtype >-> Funclass.

  Example dc_subtype_build (A : X -> HProp) (HA : IsDownwardClosed A)
    : dc_subtype (Build_DownwardClosedSubtype A HA) = A
    := idpath.

End DownwardClosed.

Arguments IsDownwardClosed {X} R A.
Arguments DownwardClosedSubtype {X} R.
Arguments dc_subtype {X R} _.
Arguments dc_is_downward_closed {X R} _.
Arguments Build_DownwardClosedSubtype {X R} _ _.

(** * 5. The downward closure *)

Section DownwardClosure.

  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context (A : X -> HProp).

  (** The downward closure of A: all y such that there merely exists
      some z in A with R y z. *)
  Definition downward_closure_subtype : X -> HProp :=
    fun y => Build_HProp (merely { z : subset_carrier A & R y z.1 }).

  Lemma downward_closure_is_downward_closed
    : IsDownwardClosed R downward_closure_subtype.
  Proof.
    intros x y Hyx.
    destruct x as [x' Hx']. simpl in *.
    unfold downward_closure_subtype in Hx' |- *. simpl in *.
    strip_truncations.
    apply tr.
    exists Hx'.1.
    exact (transitivity Hyx Hx'.2).
  Qed.

  Definition downward_closure : DownwardClosedSubtype R :=
    Build_DownwardClosedSubtype
      downward_closure_subtype
      downward_closure_is_downward_closed.

End DownwardClosure.
