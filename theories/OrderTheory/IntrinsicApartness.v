(** The intrinsic apartness of a DCPO: the specialisation preorder of
    the Scott topology, the "does not specialise" relation, and the
    apartness relation they define; Scott-continuous maps reflect it.

    Translated from UniMath.OrderTheory.DCPOs.Core.IntrinsicApartness
    (Niels van der Weide), sections 1 to 6, and section 9 of
    UniMath.OrderTheory.DCPOs.Core.ScottContinuous, into the Coq-HoTT
    foundation.  Constructively the apartness is neither tight nor
    cotransitive in general.  In a continuous DCPO the specialisation
    preorder is the order, and non-specialisation is witnessed by an
    approximant.

    Contents:
    1. The specialisation preorder [specializes]
    2. The "does not specialise" relation [not_specializes]
    3. The intrinsic apartness [apart]
    4. Scott-continuous maps reflect apartness
    5. Continuous DCPOs

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.Core.IntrinsicApartness and ScottContinuous
    (section 9); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 254 upstream
    lines; mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuousMaps ScottTopology
  WayBelow ContinuousDCPO.

Local Open Scope dcpo_scope.

Section Specialization.

  Context `{Funext} {X : DCPO}.

  (** * 1. The specialisation preorder *)

  Definition specializes (x y : X) : Type :=
    forall P : X -> HProp, is_scott_open P -> P x -> P y.

  Global Instance ishprop_specializes (x y : X) : IsHProp (specializes x y).
  Proof.
    unfold specializes. exact _.
  Qed.

  Global Instance preorder_specializes : PreOrder specializes.
  Proof.
    constructor.
    - intros x P HP Px. exact Px.
    - intros x y z p q P HP Px. exact (q P HP (p P HP Px)).
  Qed.

  Lemma le_specializes {x y : X} (p : x ⊑ y) : specializes x y.
  Proof.
    intros P HP Px. exact (scott_open_upper HP Px p).
  Qed.

  (** * 2. The "does not specialise" relation *)

  Definition not_specializes (x y : X) : HProp :=
    merely { P : X -> HProp & (is_scott_open P * P x) * (~ P y) }.

  Lemma irrefl_not_specializes (x : X) : ~ not_specializes x x.
  Proof.
    refine (Trunc_rec _). intros [P [[HP Px] nPx]]. exact (nPx Px).
  Qed.

  Lemma not_specializes_le {x y : X} (p : not_specializes x y) : ~ (x ⊑ y).
  Proof.
    intro q. revert p. refine (Trunc_rec _). intros [P [[HP Px] nPy]].
    exact (nPy (scott_open_upper HP Px q)).
  Qed.

  (** * 3. The intrinsic apartness *)

  Definition apart (x y : X) : HProp :=
    hor (not_specializes x y) (not_specializes y x).

  Lemma irrefl_apart (x : X) : ~ apart x x.
  Proof.
    refine (Trunc_rec _). intros [p | p]; exact (irrefl_not_specializes x p).
  Qed.

  Lemma symm_apart {x y : X} (p : apart x y) : apart y x.
  Proof.
    revert p. refine (Trunc_rec _). intros [p | p].
    - exact (tr (inr p)).
    - exact (tr (inl p)).
  Qed.

  Lemma apart_not_eq {x y : X} (p : apart x y) : ~ (x = y).
  Proof.
    intro q. destruct q. exact (irrefl_apart x p).
  Qed.

End Specialization.

(** * 4. Scott-continuous maps reflect apartness *)

Section Reflect.

  Context `{Funext} {X Y : DCPO} (f : ScottContinuousMap X Y).

  Lemma reflect_not_specializes {x y : X}
    : not_specializes (f x) (f y) -> not_specializes x y.
  Proof.
    refine (Trunc_rec _). intros [P [[HP Px] nPy]].
    exact (tr ((fun x => P (f x)); ((preimage_is_scott_open f HP, Px), nPy))).
  Qed.

  Lemma reflect_apart {x y : X} : apart (f x) (f y) -> apart x y.
  Proof.
    refine (Trunc_rec _). intros [p | p].
    - exact (tr (inl (reflect_not_specializes p))).
    - exact (tr (inr (reflect_not_specializes p))).
  Qed.

  Example scm_preserves_specializes {x y : X} (p : specializes x y)
    : specializes (f x) (f y).
  Proof.
    intros P HP Px. exact (p _ (preimage_is_scott_open f HP) Px).
  Qed.

End Reflect.

(** * 5. Continuous DCPOs *)

Section Continuous.

  Context `{Funext} {X : DCPO} (CX : continuous_dcpo_struct X).

  (** The way-below upper sets separate enough to recover the order. *)
  Lemma specializes_le {x y : X} (p : specializes x y) : x ⊑ y.
  Proof.
    apply (continuous_le_via_approximation_from CX). intros z q.
    exact (p _ (way_below_upper_set_is_scott_open CX z) q).
  Qed.

  Definition le_iff_specializes (x y : X) : (x ⊑ y) <~> specializes x y :=
    equiv_iff_hprop le_specializes specializes_le.

  Lemma not_specializes_to_approximant {x y : X} (p : not_specializes x y)
    : merely { b : X & (b ≪ x) * (~ (b ⊑ y)) }.
  Proof.
    revert p. refine (Trunc_rec _). intros [P [[HP Px] nPy]].
    pose (D := approximating_family CX x).
    assert (HD : P (dcpo_lub D)).
    { exact (transport P (approximating_family_lub CX x)^ Px). }
    refine (Trunc_rec _ (scott_open_inaccessible HP D HD)). intros [i Pi].
    apply tr. exists (ds_map D i). split.
    - exact (approximating_family_way_below CX x i).
    - intro q. exact (nPy (scott_open_upper HP Pi q)).
  Qed.

  Lemma approximant_to_not_specializes {x y : X}
      (p : merely { b : X & (b ≪ x) * (~ (b ⊑ y)) })
    : not_specializes x y.
  Proof.
    revert p. refine (Trunc_rec _). intros [b [q1 q2]].
    apply tr. exists (way_below_upper_set b).
    refine ((way_below_upper_set_is_scott_open CX b, q1), _).
    intro r. exact (q2 (way_below_le r)).
  Qed.

  Definition continuous_not_specializes_iff (x y : X)
    : not_specializes x y <~> merely { b : X & (b ≪ x) * (~ (b ⊑ y)) } :=
    equiv_iff_hprop not_specializes_to_approximant approximant_to_not_specializes.

End Continuous.
