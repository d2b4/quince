(** The intrinsic apartness of a DCPO: the specialisation preorder of
    the Scott topology, the "does not specialise" relation, and the
    apartness relation they define; Scott-continuous maps reflect it.

    Translated from UniMath.OrderTheory.DCPOs.Core.IntrinsicApartness
    (Niels van der Weide), sections 1 to 6, and section 9 of
    UniMath.OrderTheory.DCPOs.Core.ScottContinuous, into the Coq-HoTT
    foundation.  The characterisations for continuous DCPOs need the
    unported Continuous module and are left out.  Constructively the
    apartness is neither tight nor cotransitive in general.

    Contents:
    1. The specialisation preorder [specializes]
    2. The "does not specialise" relation [not_specializes]
    3. The intrinsic apartness [apart]
    4. Scott-continuous maps reflect apartness

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, ScottTopology, HoTT Basics, Types,
    Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuous ScottContinuousMaps ScottTopology.

Local Open Scope dcpo_scope.

Section Specialization.

  Context `{Funext} {X : DCPO}.

  (** * 1. The specialisation preorder *)

  Definition specializes (x y : X) : Type :=
    forall P : hsubtype X, is_scott_open P -> P x -> P y.

  Global Instance ishprop_specializes (x y : X) : IsHProp (specializes x y).
  Proof.
    unfold specializes. exact _.
  Qed.

  Global Instance preorder_specializes : PreOrder specializes.
  Proof.
    constructor.
    - intros x P HP Px. exact Px.
    - intros x y z p q P HP Px. exact (q P HP (p P HP Px)).
  Defined.

  Lemma le_specializes {x y : X} (p : x ⊑ y) : specializes x y.
  Proof.
    intros P HP Px. exact (scott_open_upper HP Px p).
  Qed.

  (** * 2. The "does not specialise" relation *)

  Definition not_specializes (x y : X) : HProp :=
    merely { P : hsubtype X & (is_scott_open P * P x) * (~ P y) }.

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
