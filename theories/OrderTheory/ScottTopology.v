(** The Scott topology on a DCPO: Scott open sets are upward closed
    and inaccessible by directed suprema; Scott closed sets are
    downward closed and closed under directed suprema.  With the basic
    examples (principal lower sets, the full and empty sets,
    complements of opens) and preimages under Scott-continuous maps.

    Translated from UniMath.OrderTheory.DCPOs.Core.ScottTopology
    (Niels van der Weide), sections 1 to 8, into the Coq-HoTT
    foundation.  The preimage lemma is section 8 of upstream's
    ScottContinuous.  Intersections and unions are in ScottOpenSets.v.

    Contents:
    1. Lower and upper sets, Scott open and Scott closed predicates
    2. Bundled Scott open and closed sets [ScottOpen], [ScottClosed]
    3. Accessors
    4. Examples: principal lower sets, full and empty sets, complements
    5. Preimages under Scott-continuous maps
    6. Way-below upper sets are Scott open in a continuous DCPO

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, WayBelow, ContinuousDCPO,
    ContinuousInterpolation, HoTT Basics, Types, Truncations,
    Universes.TruncType.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuous ScottContinuousMaps WayBelow
  ContinuousDCPO ContinuousInterpolation.

Local Open Scope dcpo_scope.

(** * 1. Scott open and Scott closed predicates *)

Section ScottPredicates.

  Context `{Funext} {X : DCPO}.

  Definition is_lower_set (P : hsubtype X) : Type :=
    forall x y, P y -> x ⊑ y -> P x.

  Definition is_upper_set (P : hsubtype X) : Type :=
    forall x y, P x -> x ⊑ y -> P y.

  Definition is_lub_inaccessible (P : hsubtype X) : Type :=
    forall D : directed_set (dcpo_rel X),
      P (dcpo_lub D) -> merely { i : ds_index D & P (ds_map D i) }.

  Definition is_closed_under_lub (P : hsubtype X) : Type :=
    forall D : directed_set (dcpo_rel X),
      (forall i, P (ds_map D i)) -> P (dcpo_lub D).

  Definition is_scott_closed (P : hsubtype X) : Type :=
    is_lower_set P * is_closed_under_lub P.

  Definition is_scott_open (P : hsubtype X) : Type :=
    is_upper_set P * is_lub_inaccessible P.

  Global Instance ishprop_is_scott_closed (P : hsubtype X)
    : IsHProp (is_scott_closed P).
  Proof.
    unfold is_scott_closed, is_lower_set, is_closed_under_lub. exact _.
  Qed.

  Global Instance ishprop_is_scott_open (P : hsubtype X)
    : IsHProp (is_scott_open P).
  Proof.
    unfold is_scott_open, is_upper_set, is_lub_inaccessible. exact _.
  Qed.

  (** * 3. Accessors *)

  Definition scott_open_upper {P : hsubtype X} (HP : is_scott_open P)
      {x y : X} (Px : P x) (p : x ⊑ y) : P y := fst HP x y Px p.

  Definition scott_open_inaccessible {P : hsubtype X} (HP : is_scott_open P)
      (D : directed_set (dcpo_rel X)) (HD : P (dcpo_lub D))
    : merely { i : ds_index D & P (ds_map D i) } := snd HP D HD.

  Definition scott_closed_lower {P : hsubtype X} (HP : is_scott_closed P)
      {x y : X} (Py : P y) (p : x ⊑ y) : P x := fst HP x y Py p.

  Definition scott_closed_lub {P : hsubtype X} (HP : is_scott_closed P)
      (D : directed_set (dcpo_rel X)) (HD : forall i, P (ds_map D i))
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
    (f : forall x, P x -> Q x) (g : forall x, Q x -> P x) : P = Q.
Proof.
  destruct P as [P HP], Q as [Q HQ].
  assert (e : P = Q).
  { apply path_forall. intro x. apply path_hprop.
    exact (equiv_iff_hprop (f x) (g x)). }
  destruct e. apply ap. apply path_ishprop.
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

  Lemma true_is_scott_open : is_scott_open (fun _ : X => Build_HProp Unit).
  Proof.
    split.
    - intros x y _ _. exact tt.
    - intros D _. refine (Trunc_rec _ (ds_inhabited D)). intro i.
      exact (tr (i; tt)).
  Qed.

  Lemma false_is_scott_open : is_scott_open (fun _ : X => Build_HProp Empty).
  Proof.
    split.
    - intros x y e _. exact e.
    - intros D e. elim e.
  Qed.

  Definition true_scott_open : ScottOpen X := Build_ScottOpen _ true_is_scott_open.
  Definition false_scott_open : ScottOpen X := Build_ScottOpen _ false_is_scott_open.

  (** The complement of a Scott open set is Scott closed.  The converse
      needs excluded middle. *)
  Lemma complement_is_scott_closed {P : hsubtype X} (HP : is_scott_open P)
    : is_scott_closed (fun x => Build_HProp (~ P x)).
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

  Lemma preimage_is_scott_open {P : hsubtype Y} (HP : is_scott_open P)
    : is_scott_open (fun x => P (f x)).
  Proof.
    split.
    - intros x y Px p. exact (scott_open_upper HP Px (scm_monotone f p)).
    - intros D HD. rewrite scm_on_lub in HD.
      exact (scott_open_inaccessible HP _ HD).
  Qed.

  Definition preimage_scott_open (P : ScottOpen Y) : ScottOpen X :=
    Build_ScottOpen (fun x => P (f x)) (preimage_is_scott_open (scott_open_is_open P)).

End Preimage.

(** * 6. Way-below upper sets are Scott open in a continuous DCPO *)

Section WayBelowUpperSet.

  Context `{Funext} {X : DCPO}.

  Definition way_below_upper_set (x : X) : hsubtype X :=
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
