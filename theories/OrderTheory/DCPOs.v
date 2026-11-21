(** Directed-complete partial orders (DCPOs).

    Translated from UniMath.OrderTheory.DCPOs.Core.Basics
    (Tom de Jong) into the Coq-HoTT foundation. UniMath's DCPO modules
    follow TypeTopology's DomainTheory, where this material originates.

    A DCPO is a partial order where every directed family has a least
    upper bound. Least upper bounds are [LeastUpperBounds]'; this file
    defines the DCPO property and pointed DCPOs.  Not ported: upstream's
    DCPO structures on a set ([dcpo_struct], [dcppo_struct] and their
    [isaset] lemmas), [isaprop_directed_complete_poset], and section
    5's [const_lub] and [dcpo_lub_eq_pointwise].

    Contents (sections 1 and 2, least upper bounds, moved to
    [LeastUpperBounds] on 2026-10-22):
    3. Directed completeness
    4. Bundled DCPO type, its laws the one field
       [dcpo_is_partial_order] (refounded 2026-10-17 from three fields
       that restated them), the constructor [make_dcpo] from the laws
    5. Pointed DCPOs
    6. The carrier of a DCPO is a set; its [PartialOrder]; the order
       notation [⊑];
       accessors for the lub [le_dcpo_lub], [dcpo_lub_le], and
       cofinality lemmas [dcpo_lub_eq_cofinal]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.Basics; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 413 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Orders.
From Quince.OrderTheory Require Import
  LeastUpperBounds DirectedSets PartialOrder.

(** * 3. Directed completeness *)

(** A partial order is directed-complete if every directed family
    has a least upper bound. *)
Definition is_dcpo `{Funext} {X : Type} (R : Relation X)
    `{!PreOrder R} `{forall x y, IsHProp (R x y)} : Type :=
  forall (I : Type) (D : I -> X),
    is_directed R D -> Lub R D.

(** * 4. Bundled DCPO type *)

Section BundledDCPO.

  Context `{Funext}.

  Record DCPO := {
    dcpo_carrier :> Type ;
    dcpo_rel : Relation dcpo_carrier ;
    dcpo_is_partial_order : @IsPartialOrder dcpo_carrier dcpo_rel ;
    dcpo_completeness : @is_dcpo H dcpo_carrier dcpo_rel
                          (@preorder_le dcpo_carrier dcpo_rel
                             (@partial_order_preorder dcpo_carrier dcpo_rel
                                dcpo_is_partial_order))
                          (@preorder_mere dcpo_carrier dcpo_rel
                             (@partial_order_preorder dcpo_carrier dcpo_rel
                                dcpo_is_partial_order))
  }.

  (** Typeclass search does not unfold the order of a DCPO: its
      preorder and mere-relation instances are the ones below, not
      whatever the order reduces to for a particular construction. *)
  #[global] Typeclasses Opaque dcpo_rel.

  (** The accessors the files of this directory use, derived from the
      one law field. *)
  Global Instance dcpo_preorder (X : DCPO) : PreOrder (dcpo_rel X)
    := @preorder_le X (dcpo_rel X)
         (@partial_order_preorder X (dcpo_rel X) (dcpo_is_partial_order X)).

  Global Instance dcpo_mere_rel (X : DCPO) (x y : X) : IsHProp (dcpo_rel X x y)
    := @preorder_mere X (dcpo_rel X)
         (@partial_order_preorder X (dcpo_rel X) (dcpo_is_partial_order X)) x y.

  Definition dcpo_antisymm (X : DCPO) (x y : X)
    : dcpo_rel X x y -> dcpo_rel X y x -> x = y
    := @antisymmetry X (dcpo_rel X)
         (@partial_order_antisymmetric X (dcpo_rel X) (dcpo_is_partial_order X)) x y.

  (** The constructor from the laws: a preorder in the kernel's sense,
      antisymmetry, mereness and completeness. *)
  Definition make_dcpo (X : Type) (R : Relation X) (pre : PreOrder R)
      (anti : forall x y, R x y -> R y x -> x = y)
      (mere : forall x y, IsHProp (R x y))
      (compl : @is_dcpo H X R pre mere)
    : DCPO
    := Build_DCPO X R (ispartialorder_of_laws R pre mere anti) compl.

  (** The lub of a directed set in a DCPO. *)
  Definition dcpo_lub {X : DCPO} (D : DirectedSet (dcpo_rel X)) : X :=
    lub_element (dcpo_completeness X _ _ (ds_is_directed D)).

  Definition dcpo_lub_is_least_ub {X : DCPO}
      (D : DirectedSet (dcpo_rel X))
    : is_least_upperbound (dcpo_rel X) (ds_map D) (dcpo_lub D) :=
    lub_property (dcpo_completeness X _ _ (ds_is_directed D)).

  (** * 5. Pointed DCPOs *)

  (** A pointed DCPO has a least element. *)
  Record PointedDCPO := {
    pdcpo_dcpo :> DCPO ;
    pdcpo_bottom : pdcpo_dcpo ;
    pdcpo_is_bottom : forall x : pdcpo_dcpo,
      dcpo_rel pdcpo_dcpo pdcpo_bottom x
  }.

End BundledDCPO.

(** * 6. The carrier of a DCPO is a set; its partial order; the order
    notation *)

(** Upstream takes the carrier to be an hSet; here it follows from the
    order being a partial order. *)
Global Instance ishset_dcpo `{Funext} (X : DCPO) : IsHSet X
  := @ishset_ispartialorder X (dcpo_rel X) (dcpo_is_partial_order X).

(** The bundled partial order underlying a DCPO. *)
Definition dcpo_partial_order `{Funext} (X : DCPO) : PartialOrder X
  := Build_PartialOrder (dcpo_rel X) (dcpo_is_partial_order X).

Example dcpo_partial_order_rel `{Funext} (X : DCPO) (x y : X)
  : dcpo_partial_order X x y = dcpo_rel X x y := idpath.

Declare Scope dcpo_scope.

Notation "x ⊑ y" := (dcpo_rel _ x y) (at level 70) : dcpo_scope.

Section LubAccessors.

  Context `{Funext} {X : DCPO}.

  (** Every element of a directed set is below its supremum. *)
  Definition le_dcpo_lub (D : DirectedSet (dcpo_rel X)) (i : ds_index D)
    : dcpo_rel X (ds_map D i) (dcpo_lub D) :=
    lub_is_ub (dcpo_lub_is_least_ub D) i.

  (** The supremum is below every upper bound. *)
  Definition dcpo_lub_le (D : DirectedSet (dcpo_rel X)) {y : X}
      (Hy : forall i, dcpo_rel X (ds_map D i) y) : dcpo_rel X (dcpo_lub D) y :=
    lub_is_least (dcpo_lub_is_least_ub D) Hy.

  Definition eq_to_le_dcpo {x y : X} (p : x = y) : dcpo_rel X x y :=
    transport (dcpo_rel X x) p (reflexivity x).

  (** Suprema are monotone along cofinal maps of index types, and
      equal when the families are mutually cofinal. *)
  Definition dcpo_lub_le_cofinal {D D' : DirectedSet (dcpo_rel X)}
      (c : forall i, { j : ds_index D' & dcpo_rel X (ds_map D i) (ds_map D' j) })
    : dcpo_rel X (dcpo_lub D) (dcpo_lub D') :=
    dcpo_lub_le D (fun i => transitivity (c i).2 (le_dcpo_lub D' (c i).1)).

  Definition dcpo_lub_eq_cofinal {D D' : DirectedSet (dcpo_rel X)}
      (c : forall i, { j : ds_index D' & dcpo_rel X (ds_map D i) (ds_map D' j) })
      (c' : forall j, { i : ds_index D & dcpo_rel X (ds_map D' j) (ds_map D i) })
    : dcpo_lub D = dcpo_lub D' :=
    dcpo_antisymm X _ _ (dcpo_lub_le_cofinal c) (dcpo_lub_le_cofinal c').

End LubAccessors.
