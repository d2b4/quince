(** The unit DCPO: the one-point partial order, its pointed structure,
    its universal property, and its way-below relation.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Unit
    (Niels van der Weide), sections 1 to 5, into the Coq-HoTT
    foundation.

    Contents:
    1. The unit DCPO [unit_dcpo]
    2. The unit DCPO is pointed [unit_pdcpo]
    3. The universal property: the map to the unit is Scott-continuous
    4. Every element is way-below every element
    5. A basis and a continuity structure [unit_dcpo_basis]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.Unit;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 149 upstream lines;
    mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuous ScottContinuousMaps WayBelow ContinuousDCPO
  DCPOBasis.

Local Open Scope dcpo_scope.

(** * 1. The unit DCPO *)

Section UnitDCPO.

  Context `{Funext}.

  Definition unit_rel : Relation Unit := fun _ _ => Unit.

  Global Instance preorder_unit_rel : PreOrder unit_rel.
  Proof.
    constructor.
    - intro x. exact tt.
    - intros x y z _ _. exact tt.
  Qed.

  Global Instance ishprop_unit_rel (x y : Unit) : IsHProp (unit_rel x y).
  Proof.
    unfold unit_rel. exact _.
  Qed.

  Lemma is_dcpo_unit : is_dcpo unit_rel.
  Proof.
    intros I D HD.
    exists tt. split.
    - intro i. exact tt.
    - intros y _. exact tt.
  Defined. (* data: the least upper bounds, which the lub examples reduce *)

  Definition unit_dcpo : DCPO :=
    make_dcpo Unit unit_rel _
      (fun x y _ _ => path_unit x y) _ is_dcpo_unit.

  (** * 2. The unit DCPO is pointed *)

  Definition unit_pdcpo : PointedDCPO :=
    Build_PointedDCPO unit_dcpo tt (fun _ => tt).

  (** * 3. The universal property *)

  Lemma to_unit_is_scott_continuous (X : DCPO)
    : is_scott_continuous (fun _ : X => (tt : unit_dcpo)).
  Proof.
    split.
    - intros x y _. exact tt.
    - intros I D HD x Hx. split.
      + intro i. exact tt.
      + intros y _. exact tt.
  Qed.

  Definition to_unit_scm (X : DCPO) : ScottContinuousMap X unit_dcpo :=
    Build_ScottContinuousMap _ (to_unit_is_scott_continuous X).

  (** Any two maps into the unit DCPO are equal. *)
  Lemma scm_to_unit_unique {X : DCPO} (f : ScottContinuousMap X unit_dcpo)
    : f = to_unit_scm X.
  Proof.
    apply path_scm. intro x. apply path_unit.
  Qed.

  (** * 4. The way-below relation *)

  Lemma unit_dcpo_way_below (x y : unit_dcpo) : x ≪ y.
  Proof.
    intros D _.
    refine (Trunc_rec _ (ds_inhabited D)).
    intro i. apply tr. exact (i; tt).
  Qed.

End UnitDCPO.

(** * 5. A basis and a continuity structure *)

Section UnitBasis.

  Context `{Funext}.

  Definition unit_dcpo_basis_data : dcpo_basis_data unit_dcpo :=
    Build_dcpo_basis_data Unit (fun _ => (tt : unit_dcpo)) (fun _ _ => Unit)
      (fun b x => equiv_iff_hprop (fun _ => unit_dcpo_way_below tt x) (fun _ => tt)).

  Lemma unit_dcpo_basis_laws : dcpo_basis_laws unit_dcpo_basis_data.
  Proof.
    intro x. split.
    - split.
      + exact (tr (tt; tt)).
      + intros i j. exact (tr ((tt; tt); (tt, tt))).
    - split.
      + intro i. exact tt.
      + intros y _. exact tt.
  Qed.

  Definition unit_dcpo_basis : dcpo_basis unit_dcpo :=
    Build_dcpo_basis _ unit_dcpo_basis_laws.

  Definition unit_continuous_struct : continuous_dcpo_struct unit_dcpo :=
    continuous_struct_from_basis unit_dcpo_basis.

End UnitBasis.
