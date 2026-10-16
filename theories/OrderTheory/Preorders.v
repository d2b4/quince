(** Subtypes of preorders: restricted preorders, down/up types,
    downward closed subsets, and the downward closure operator.

    Translated from UniMath.OrderTheory.Preorders into the Coq-HoTT
    foundation, using Coq-HoTT's PreOrder typeclass instead of
    UniMath's bundled po type.

    Contents:
    1. Subtypes as HProp-valued predicates
    2. The preorder structure on a subtype [sub_preorder]
    3. Down- and up-types [down_type] [up_type]
    4. Downward closed subsets [IsDownwardClosed]
    5. The downward closure [downward_closure]

    Layer: OrderTheory (self-contained).
    Dependencies: HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.

(** * 1. Subtypes *)

(** An hsubtype of X is an HProp-valued predicate. *)
Definition hsubtype (X : Type) := X -> HProp.

(** The carrier of a subtype: the sigma type of elements satisfying
    the predicate. *)
Definition carrier {X : Type} (A : hsubtype X) := { x : X & A x }.

(** * 2. The preorder structure on a subtype *)

Section SubPreorder.

  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context (A : hsubtype X).

  (** The restricted relation on the carrier of a subtype. *)
  Definition sub_rel : Relation (carrier A) :=
    fun a b => R a.1 b.1.

  Global Instance reflexive_sub_rel : Reflexive sub_rel.
  Proof.
    intro a. unfold sub_rel. apply reflexivity.
  Defined.

  Global Instance transitive_sub_rel : Transitive sub_rel.
  Proof.
    intros a b c. unfold sub_rel. apply transitivity.
  Defined.

  Global Instance preorder_sub_rel : PreOrder sub_rel.
  Proof.
    constructor; exact _.
  Defined.

End SubPreorder.

(** * 3. Down- and up-types *)

(** The down-type of y: all x such that R x y. *)
Definition down_type {X : Type} (R : Relation X)
    `{!is_mere_relation X R} (y : X)
  : hsubtype X :=
  fun x => Build_HProp (R x y).

(** The up-type of x: all y such that R x y. *)
Definition up_type {X : Type} (R : Relation X)
    `{!is_mere_relation X R} (x : X)
  : hsubtype X :=
  fun y => Build_HProp (R x y).

(** * 4. Downward closed subsets *)

Section DownwardClosed.

  Context {X : Type} (R : Relation X).

  (** A subtype A is downward closed if whenever x is in A and
      R y x holds, then y is also in A. *)
  Definition IsDownwardClosed (A : hsubtype X) : Type :=
    forall (x : carrier A) (y : X), R y x.1 -> A y.

  (** A downward closed subtype bundles a subtype with a proof
      that it is downward closed. *)
  Definition DownwardClosedSubtype : Type :=
    { A : hsubtype X & IsDownwardClosed A }.

  Definition dc_subtype (f : DownwardClosedSubtype) : hsubtype X :=
    f.1.
  Coercion dc_subtype : DownwardClosedSubtype >-> hsubtype.

  Definition dc_is_downward_closed (f : DownwardClosedSubtype)
    : IsDownwardClosed f :=
    f.2.

  Definition Build_DownwardClosedSubtype
      (A : hsubtype X) (H : IsDownwardClosed A)
    : DownwardClosedSubtype :=
    (A; H).

End DownwardClosed.

Arguments IsDownwardClosed {X} R A.
Arguments DownwardClosedSubtype {X} R.
Arguments dc_subtype {X R} f.
Arguments dc_is_downward_closed {X R} f.
Arguments Build_DownwardClosedSubtype {X R} A H.

(** * 5. The downward closure *)

Section DownwardClosure.

  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context (A : hsubtype X).

  (** The downward closure of A: all y such that there merely exists
      some z in A with R y z. *)
  Definition downward_closure_subtype : hsubtype X :=
    fun y => Build_HProp (merely { z : carrier A & R y z.1 }).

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
  Defined.

  Definition downward_closure : DownwardClosedSubtype R :=
    Build_DownwardClosedSubtype
      downward_closure_subtype
      downward_closure_is_downward_closed.

End DownwardClosure.
