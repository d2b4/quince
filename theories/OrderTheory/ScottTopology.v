(** The Scott topology on a DCPO: Scott open sets are upward closed
    and inaccessible by directed suprema; Scott closed sets are
    downward closed and closed under directed suprema.  With the basic
    examples (principal lower sets, the full and empty sets,
    complements of opens) and preimages under Scott-continuous maps.

    Translated from UniMath.OrderTheory.DCPOs.Core.ScottTopology
    (Niels van der Weide), sections 1 to 8, into the Coq-HoTT
    foundation.  The preimage lemma is section 8 of upstream's
    ScottContinuous.  Intersections and unions are in ScottOpenSets.v.
    Subsets, their complements, preimages, top and bottom are those of
    Hierarchy/Subsets.  Upstream's [isaset_scott_open_set] and
    [set_of_scott_open_set] are not stated, and [path_scott_open]
    assumes univalence where upstream's [eq_scott_open_set] uses
    propositional extensionality ([hPropUnivalence]).

    Contents:
    1. Lower and upper sets, Scott open and Scott closed predicates
    2. Bundled Scott open and closed sets [ScottOpen], [ScottClosed]
    3. Accessors
    4. Examples: principal lower sets, full and empty sets, complements
    5. Preimages under Scott-continuous maps
    6. Way-below upper sets are Scott open in a continuous DCPO

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.ScottTopology
    (sections 1-8) and ScottContinuous (section 8); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 491 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Subsets.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuousMaps WayBelow
  ContinuousDCPO ContinuousInterpolation.

Local Open Scope dcpo_scope.

(** * 1. Scott open and Scott closed predicates *)

Section ScottPredicates.

  Context `{Funext} {X : DCPO}.

  Definition is_lower_set (P : X -> HProp) : Type :=
    forall x y, P y -> x ⊑ y -> P x.

  Definition is_upper_set (P : X -> HProp) : Type :=
    forall x y, P x -> x ⊑ y -> P y.

  Definition is_lub_inaccessible (P : X -> HProp) : Type :=
    forall D : DirectedSet (dcpo_rel X),
      P (dcpo_lub D) -> merely { i : ds_index D & P (ds_map D i) }.

  Definition is_closed_under_lub (P : X -> HProp) : Type :=
    forall D : DirectedSet (dcpo_rel X),
      (forall i, P (ds_map D i)) -> P (dcpo_lub D).

  Definition is_scott_closed (P : X -> HProp) : Type :=
    is_lower_set P * is_closed_under_lub P.

  Definition is_scott_open (P : X -> HProp) : Type :=
    is_upper_set P * is_lub_inaccessible P.

  Global Instance ishprop_is_scott_closed (P : X -> HProp)
    : IsHProp (is_scott_closed P).
  Proof.
    unfold is_scott_closed, is_lower_set, is_closed_under_lub. exact _.
  Qed.

  Global Instance ishprop_is_scott_open (P : X -> HProp)
    : IsHProp (is_scott_open P).
  Proof.
    unfold is_scott_open, is_upper_set, is_lub_inaccessible. exact _.
  Qed.

  (** * 3. Accessors *)

  Definition scott_open_upper {P : X -> HProp} (HP : is_scott_open P)
      {x y : X} (Px : P x) (p : x ⊑ y) : P y := fst HP x y Px p.

  Definition scott_open_inaccessible {P : X -> HProp} (HP : is_scott_open P)
      (D : DirectedSet (dcpo_rel X)) (HD : P (dcpo_lub D))
    : merely { i : ds_index D & P (ds_map D i) } := snd HP D HD.

  Definition scott_closed_lower {P : X -> HProp} (HP : is_scott_closed P)
      {x y : X} (Py : P y) (p : x ⊑ y) : P x := fst HP x y Py p.

  Definition scott_closed_lub {P : X -> HProp} (HP : is_scott_closed P)
      (D : DirectedSet (dcpo_rel X)) (HD : forall i, P (ds_map D i))
    : P (dcpo_lub D) := snd HP D HD.

End ScottPredicates.

(** * 2. Bundled Scott open and closed sets *)

Record ScottOpen `{Funext} (X : DCPO) := {
  scott_open_pred :> X -> HProp ;
  scott_open_is_open : is_scott_open scott_open_pred
}.

Arguments scott_open_pred {_ _} _ _.
Arguments scott_open_is_open {_ _} _.
Arguments Build_ScottOpen {_ _} _ _.

Record ScottClosed `{Funext} (X : DCPO) := {
  scott_closed_pred :> X -> HProp ;
  scott_closed_is_closed : is_scott_closed scott_closed_pred
}.

Arguments scott_closed_pred {_ _} _ _.
Arguments scott_closed_is_closed {_ _} _.
Arguments Build_ScottClosed {_ _} _ _.

(** Two Scott opens with the same members are equal. *)
Lemma path_scott_open `{Univalence} {X : DCPO} {P Q : ScottOpen X}
    (f : subset P Q) (g : subset Q P) : P = Q.
Proof.
  destruct P as [P HP], Q as [Q HQ].
  destruct (path_subset P Q f g). apply ap. apply path_ishprop.
Qed.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {X : DCPO}.

  Lemma lower_set_is_scott_closed (x : X)
    : is_scott_closed (fun y => Build_HProp (y ⊑ x)).
  Proof.
    split.
    - intros y1 y2 p q. exact (transitivity q p).
    - intros D HD. apply dcpo_lub_le. exact HD.
  Qed.

  Definition lower_scott_closed (x : X) : ScottClosed X :=
    Build_ScottClosed _ (lower_set_is_scott_closed x).

  Lemma true_is_scott_open : is_scott_open (top : X -> HProp).
  Proof.
    split.
    - intros x y _ _. exact tt.
    - intros D _. refine (Trunc_rec _ (ds_inhabited D)). intro i.
      exact (tr (i; tt)).
  Qed.

  Lemma false_is_scott_open : is_scott_open (bot : X -> HProp).
  Proof.
    split.
    - intros x y e _. exact e.
    - intros D e. elim e.
  Qed.

  Definition true_scott_open : ScottOpen X := Build_ScottOpen _ true_is_scott_open.
  Definition false_scott_open : ScottOpen X := Build_ScottOpen _ false_is_scott_open.

  (** The complement of a Scott open set is Scott closed.  The converse
      needs excluded middle. *)
  Lemma complement_is_scott_closed {P : X -> HProp} (HP : is_scott_open P)
    : is_scott_closed (complement P).
  Proof.
    split.
    - intros x y ny p Px. exact (ny (scott_open_upper HP Px p)).
    - intros D HD PL.
      refine (Trunc_rec _ (scott_open_inaccessible HP D PL)). intros [i Pi].
      exact (HD i Pi).
  Qed.

  Definition complement_scott_closed (P : ScottOpen X) : ScottClosed X :=
    Build_ScottClosed _ (complement_is_scott_closed (scott_open_is_open P)).

End Examples.

(** * 5. Preimages under Scott-continuous maps *)

Section Preimage.

  Context `{Funext} {X Y : DCPO} (f : ScottContinuousMap X Y).

  Lemma preimage_is_scott_open {P : Y -> HProp} (HP : is_scott_open P)
    : is_scott_open (preimage f P).
  Proof.
    split.
    - intros x y Px p. exact (scott_open_upper HP Px (scm_monotone f p)).
    - intros D HD. unfold preimage in HD |- *. rewrite scm_on_lub in HD.
      exact (scott_open_inaccessible HP _ HD).
  Qed.

  Definition preimage_scott_open (P : ScottOpen Y) : ScottOpen X :=
    Build_ScottOpen (preimage f P) (preimage_is_scott_open (scott_open_is_open P)).

End Preimage.

(** * 6. Way-below upper sets are Scott open in a continuous DCPO *)

Section WayBelowUpperSet.

  Context `{Funext} {X : DCPO}.

  Definition way_below_upper_set (x : X) : X -> HProp :=
    fun y => Build_HProp (x ≪ y).

  (** Inaccessibility is unary interpolation. *)
  Lemma way_below_upper_set_is_scott_open (CX : continuous_dcpo_struct X) (x : X)
    : is_scott_open (way_below_upper_set x).
  Proof.
    split.
    - intros y1 y2 p q. exact (trans_way_below_le p q).
    - intros D p.
      refine (Trunc_rec _ (unary_interpolation CX p)). intros [z [q1 q2]].
      refine (Trunc_rec _ (q2 D (reflexivity _))). intros [i r].
      exact (tr (i; trans_way_below_le q1 r)).
  Qed.

  Definition way_below_upper_scott_open (CX : continuous_dcpo_struct X) (x : X)
    : ScottOpen X :=
    Build_ScottOpen _ (way_below_upper_set_is_scott_open CX x).

  Lemma way_below_upper_set_subset {x1 x2 y : X} (p : x2 ≪ x1)
      (q : way_below_upper_set x1 y)
    : way_below_upper_set x2 y.
  Proof.
    exact (trans_way_below p q).
  Qed.

End WayBelowUpperSet.
