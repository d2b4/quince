(** Directed-complete partial orders (DCPOs).

    Translated from UniMath.OrderTheory.DCPOs.Core.Basics
    (Tom de Jong) into the Coq-HoTT foundation.

    A DCPO is a partial order where every directed family has a least
    upper bound.  We define upper bounds, least upper bounds, the
    DCPO property, and pointed DCPOs (with a least element).

    Contents:
    1. Upper bounds and least upper bounds; the record [Lub]
    2. Uniqueness of least upper bounds
    3. Directed completeness
    4. Bundled DCPO type
    5. Pointed DCPOs
    6. The carrier of a DCPO is a set; the order notation [⊑];
       accessors for the lub [le_dcpo_lub], [dcpo_lub_le], and
       cofinality lemmas [dcpo_lub_eq_cofinal]

    Layer: OrderTheory.
    Dependencies: DirectedSets, HoTT Basics/Types/Truncations,
    Universes.HSet.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.OrderTheory Require Import DirectedSets.

(** * 1. Upper bounds and least upper bounds *)

Section UpperBounds.

  Context `{Funext}.
  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context {I : Type} (D : I -> X).

  Definition is_upperbound (x : X) : Type :=
    forall (i : I), R (D i) x.

  Definition is_least_upperbound (x : X) : Type :=
    is_upperbound x * (forall y, is_upperbound y -> R x y).

  Global Instance ishprop_is_upperbound (x : X) : IsHProp (is_upperbound x).
  Proof.
    unfold is_upperbound. exact _.
  Qed.

  Global Instance ishprop_is_least_upperbound (x : X)
    : IsHProp (is_least_upperbound x).
  Proof.
    unfold is_least_upperbound. exact _.
  Qed.

  Definition lub_is_ub {x : X} (Hx : is_least_upperbound x)
    : is_upperbound x := fst Hx.

  Definition lub_is_least {x : X} (Hx : is_least_upperbound x)
      {y : X} (Hy : is_upperbound y) : R x y := snd Hx y Hy.

End UpperBounds.

Arguments is_upperbound {X} R {I} D x.
Arguments is_least_upperbound {X} R {I} D x.
Arguments lub_is_ub {X R I D x} Hx.
Arguments lub_is_least {X R I D x} Hx {y} Hy.

(** The type of least upper bounds, as a record with named projections
    (standards: hierarchy.md, "Sigma types are not packaging"). *)
Record Lub {X : Type} (R : Relation X) {I : Type} (D : I -> X) := {
  lub_element : X ;
  lub_property : is_least_upperbound R D lub_element
}.

Arguments Build_Lub {X R I D} _ _.
Arguments lub_element {X R I D} _.
Arguments lub_property {X R I D} _.

Example lub_element_build {X : Type} (R : Relation X) {I : Type} (D : I -> X)
    (x : X) (Hx : is_least_upperbound R D x)
  : lub_element (Build_Lub x Hx) = x
  := idpath.

(** * 2. Uniqueness of least upper bounds *)

Section LubUnique.

  Context `{Funext}.
  Context {X : Type} (R : Relation X) `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context (antisymm : forall x y : X, R x y -> R y x -> x = y).
  Context {I : Type} (D : I -> X).

  Lemma eq_lub {x y : X}
      (Hx : is_least_upperbound R D x)
      (Hy : is_least_upperbound R D y)
    : x = y.
  Proof.
    apply antisymm.
    - exact (lub_is_least Hx (lub_is_ub Hy)).
    - exact (lub_is_least Hy (lub_is_ub Hx)).
  Defined.

  (** In a partial order, the type of least upper bounds is a mere
      proposition. *)
  Definition issig_lub : { x : X & is_least_upperbound R D x } <~> Lub R D
    := ltac:(issig).

  Global Instance ishprop_lub : IsHProp (Lub R D).
  Proof.
    refine (istrunc_equiv_istrunc _ issig_lub).
    apply hprop_allpath. intros [x Hx] [y Hy].
    apply path_sigma_hprop. exact (eq_lub Hx Hy).
  Qed.

End LubUnique.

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
    dcpo_preorder : PreOrder dcpo_rel ;
    dcpo_antisymm : forall x y, dcpo_rel x y -> dcpo_rel y x -> x = y ;
    dcpo_mere_rel : forall x y, IsHProp (dcpo_rel x y) ;
    dcpo_completeness : @is_dcpo H dcpo_carrier dcpo_rel dcpo_preorder
                          dcpo_mere_rel
  }.

  Existing Instance dcpo_preorder.
  Existing Instance dcpo_mere_rel.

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

(** The order of a DCPO is a preorder and a mere relation, also
    outside the section above. *)
Existing Instances dcpo_preorder dcpo_mere_rel.

(** * 6. The carrier of a DCPO is a set; the order notation *)

(** Upstream takes the carrier to be an hSet; here it follows from the
    order being a reflexive, antisymmetric mere relation. *)
Global Instance ishset_dcpo `{Funext} (X : DCPO) : IsHSet X.
Proof.
  snapply (ishset_hrel_subpaths (R := fun x y => dcpo_rel X x y * dcpo_rel X y x)).
  - intro x. exact (reflexivity x, reflexivity x).
  - exact _.
  - intros x y [p q]. exact (dcpo_antisymm X x y p q).
Qed.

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
