(** The way-below relation in a DCPO: x ≪ y when every directed set
    whose supremum dominates y already contains an element above x.

    Translated from UniMath.OrderTheory.DCPOs.Core.WayBelow
    (Niels van der Weide) into the Coq-HoTT foundation.  As upstream,
    directed sets are families indexed by a type rather than subsets.

    Contents:
    1. Definition of the way-below relation [way_below]
    2. Transitivity of the way-below relation
    3. Interaction between the order and the way-below relation
    4. Antisymmetry of the way-below relation
    5. The bottom is way-below every element
    6. Principal lower sets for the way-below relation

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, HoTT Basics, Types,
    Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import DirectedSets DCPOs.

Declare Scope dcpo_scope.
Local Open Scope dcpo_scope.

Notation "x ⊑ y" := (dcpo_rel _ x y) (at level 70) : dcpo_scope.

(** * 1. Definition of the way-below relation *)

Section WayBelow.

  Context `{Funext}.
  Context {X : DCPO}.

  Definition way_below (x y : X) : Type :=
    forall D : directed_set (dcpo_rel X),
      y ⊑ dcpo_lub D ->
      merely { i : ds_index D & x ⊑ ds_map D i }.

  Global Instance ishprop_way_below (x y : X) : IsHProp (way_below x y).
  Proof.
    unfold way_below. exact _.
  Qed.

End WayBelow.

Notation "x ≪ y" := (way_below x y) (at level 70) : dcpo_scope.

Section PropertiesOfWayBelow.

  Context `{Funext}.
  Context {X : DCPO}.

  Definition way_below_elem {x y : X} (p : x ≪ y)
      (D : directed_set (dcpo_rel X)) (HD : y ⊑ dcpo_lub D)
    : merely { i : ds_index D & x ⊑ ds_map D i } := p D HD.

  (** Every element of a directed set is below its supremum. *)
  Definition le_dcpo_lub (D : directed_set (dcpo_rel X)) (i : ds_index D)
    : ds_map D i ⊑ dcpo_lub D := lub_is_ub (dcpo_lub_is_least_ub D) i.

  (** * 2. Transitivity of the way-below relation *)

  Lemma trans_way_below {x y z : X} (p : x ≪ y) (q : y ≪ z) : x ≪ z.
  Proof.
    intros D HD.
    refine (Trunc_rec _ (way_below_elem q D HD)).
    intros [i Hi].
    apply (way_below_elem p D).
    exact (transitivity Hi (le_dcpo_lub D i)).
  Qed.

  (** * 3. Interaction between the order and the way-below relation *)

  Lemma trans_way_below_le {x y z : X} (p : x ≪ y) (q : y ⊑ z) : x ≪ z.
  Proof.
    intros D HD.
    exact (way_below_elem p D (transitivity q HD)).
  Qed.

  Lemma trans_le_way_below {x y z : X} (p : x ⊑ y) (q : y ≪ z) : x ≪ z.
  Proof.
    intros D HD.
    refine (Trunc_rec _ (way_below_elem q D HD)).
    intros [i Hi].
    apply tr. exact (i; transitivity p Hi).
  Qed.

  Lemma way_below_le {x y : X} (p : x ≪ y) : x ⊑ y.
  Proof.
    pose (D := Build_directed_set (R := dcpo_rel X) Unit (fun _ => y)
                 (is_directed_const y)).
    refine (Trunc_rec _ (way_below_elem p D (le_dcpo_lub D tt))).
    intros [i Hi]. exact Hi.
  Qed.

  (** * 4. Antisymmetry of the way-below relation *)

  Lemma antisymm_way_below {x y : X} (p : x ≪ y) (q : y ≪ x) : x = y.
  Proof.
    exact (dcpo_antisymm X x y (way_below_le p) (way_below_le q)).
  Qed.

End PropertiesOfWayBelow.

(** * 5. The bottom is way-below every element *)

Lemma bot_way_below `{Funext} {X : PointedDCPO} (x : X)
  : pdcpo_bottom X ≪ x.
Proof.
  intros D HD.
  refine (Trunc_rec _ (ds_inhabited D)).
  intro i. apply tr.
  exact (i; pdcpo_is_bottom X (ds_map D i)).
Qed.

(** * 6. Principal lower sets for the way-below relation *)

Section WayBelowPrincipal.

  Context `{Funext}.
  Context {X : DCPO}.

  (** The elements way-below x. *)
  Definition way_below_principal (x : X) : Type := { y : X & y ≪ x }.

  Definition way_below_principal_incl (x : X)
    : way_below_principal x -> X := pr1.

  Example way_below_principal_incl_le (x : X) (y : way_below_principal x)
    : way_below_principal_incl x y ⊑ x := way_below_le y.2.

End WayBelowPrincipal.
