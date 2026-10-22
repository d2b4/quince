(** The rationals' interface. A model of the rationals is an ordered
    field with, for every decidable field [F] of characteristic zero, a
    ring homomorphism into [F] that is the only one: the rationals are
    the initial field of characteristic zero. [Q] is a model through
    RationalsToField.v's [Q_to_field]. Any two models are equivalent by
    their maps into each other, an ordered field equivalent to a model
    by a ring homomorphism is one, and a model has decidable paths.

    Re-proved from Coq-HoTT Classes.interfaces.rationals
    ([RationalsToField], [Rationals]); from math-classes, by Eelis van
    der Weegen, Bas Spitters and Robbert Krebbers. Upstream proves the
    uniqueness lemmas for the rationals only through the integers'
    module (Classes.theory.integers), whose pattern this file repeats:
    [to_field_unique], [to_field_self], [morphisms_involutive],
    [to_field_injective], the equivalence of two models and the
    retract. The targets are decidable fields of characteristic zero
    ([IsCharZero]), and the order of a model is [IsOrderedField]'s, in
    place of a full pseudo-order.

    Contents:
    1. The classes
    2. [Q] is a model
    3. Uniqueness of the maps
    4. Any two models are equivalent
    5. A field equivalent to a model is a model
    6. Decidable paths

    Layer: Algebra.
    Dependencies: RingHom, RationalsToField; Numbers Int, OfInt,
    Rationals, RationalsRing, RationalsField, RationalsOrderedField;
    Hierarchy Operations, Notations, Monoid, Ring, Orders, Field,
    OrderedRing; HoTT Basics, Types, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Orders Field OrderedRing.
From Quince.Numbers Require Import Int OfInt Rationals RationalsRing RationalsField.
From Quince.Numbers Require Import RationalsOrderedField.
From Quince.Algebra Require Import RingHom RationalsToField.

Local Open Scope hierarchy_scope.

(** * 1. The classes *)

(** The map of a model of the rationals into every decidable field of
    characteristic zero. *)
Class RationalsToField (K : Type) :=
  rationals_to_field : forall (F : Type) `{IsDecField F} `{!IsCharZero F}, K -> F.

Arguments rationals_to_field K {_} F {_ _ _ _ _ _ _ _} _.

Class IsRationals (K : Type) `{Plus K, Mult K, Zero K, One K, Neg K, Inv K, Le K, Lt K}
  `{RationalsToField K} := {
  rationals_field :: IsOrderedField K ;
  rationals_to_field_hom :: forall (F : Type) `{IsDecField F} `{!IsCharZero F},
    IsRingHom (rationals_to_field K F) ;
  rationals_initial : forall (F : Type) `{IsDecField F} `{!IsCharZero F} (h : K -> F),
    IsRingHom h -> forall x : K, rationals_to_field K F x = h x }.

(** * 2. [Q] is a model *)

Global Instance rationalstofield_Q : RationalsToField Q
  := fun F _ _ _ _ _ _ _ _ => Q_to_field.

Global Instance isrationals_Q : IsRationals Q.
Proof.
  srapply Build_IsRationals.
  intros F ? ? ? ? ? ? ? ? h hh x. exact (Q_to_field_unique h x)^.
Qed.

Example rationals_to_field_Q (n d : Int) (p : int_pos d)
  : rationals_to_field Q Q (frac n d p) = of_int n / of_int d
  := idpath.

(** * 3. Uniqueness of the maps *)

Section Uniqueness.

  Context {K : Type} `{IsRationals K}.

  Lemma to_field_unique {F : Type} `{IsDecField F} `{!IsCharZero F} (f : K -> F)
    `{!IsRingHom f} (x : K) : f x = rationals_to_field K F x.
  Proof. exact (rationals_initial F f _ x)^. Qed.

  Lemma to_field_unique_alt {F : Type} `{IsDecField F} `{!IsCharZero F} (f g : K -> F)
    `{!IsRingHom f} `{!IsRingHom g} (x : K) : f x = g x.
  Proof. exact (to_field_unique f x @ (to_field_unique g x)^). Qed.

  Lemma to_field_self (f : K -> K) `{!IsRingHom f} (x : K) : f x = x.
  Proof. exact (to_field_unique_alt f idmap x). Qed.

  (** A ring homomorphism back into [K] is a left inverse. *)
  Lemma rationals_morphisms_involutive {F : Type} `{IsDecField F} (f : F -> K) (g : K -> F)
    `{!IsRingHom f} `{!IsRingHom g} (x : K) : f (g x) = x.
  Proof. exact (to_field_self (f o g) x). Qed.

  Lemma to_field_injective {F : Type} `{IsDecField F} (f : F -> K) (g : K -> F)
    `{!IsRingHom f} `{!IsRingHom g} : IsInjective g.
  Proof.
    intros x y e.
    exact ((rationals_morphisms_involutive f g x)^ @ ap f e
           @ rationals_morphisms_involutive f g y).
  Qed.

End Uniqueness.

(** * 4. Any two models are equivalent *)

Section TwoModels.

  Context {K1 : Type} `{IsRationals K1} {K2 : Type} `{IsRationals K2}.

  Lemma to_field_involutive (x : K1)
    : rationals_to_field K2 K1 (rationals_to_field K1 K2 x) = x.
  Proof. exact (rationals_morphisms_involutive _ _ x). Qed.

  Global Instance isequiv_rationals_to_rationals : IsEquiv (rationals_to_field K1 K2)
    := isequiv_adjointify _ (rationals_to_field K2 K1)
         (fun y => rationals_morphisms_involutive _ _ y) to_field_involutive.

  Definition equiv_rationals : K1 <~> K2 := Build_Equiv _ _ (rationals_to_field K1 K2) _.

End TwoModels.

Example equiv_rationals_Q (n d : Int) (p : int_pos d)
  : equiv_rationals (K1 := Q) (K2 := Q) (frac n d p) = of_int n / of_int d
  := idpath.

(** * 5. A field equivalent to a model is a model *)

Section Retract.

  Context {K : Type} `{IsRationals K}.
  Context {K2 : Type} `{Plus K2, Mult K2, Zero K2, One K2, Neg K2, Inv K2, Le K2, Lt K2}
    `{!IsOrderedField K2}.
  Context (f : K -> K2) `{!IsEquiv f} `{!IsRingHom f}.

  (** Not an instance: instance search would loop through it. *)
  Definition retract_to_field : RationalsToField K2
    := fun F _ _ _ _ _ _ _ _ => rationals_to_field K F o f^-1.

  Local Instance isringhom_retract_inverse : IsRingHom f^-1 := isringhom_inverse f.

  Lemma retract_is_rationals : IsRationals K2 (H7 := retract_to_field).
  Proof.
    srapply Build_IsRationals.
    intros F ? ? ? ? ? ? ? ? h hh x. unfold rationals_to_field, retract_to_field.
    refine (to_field_unique_alt _ (h o f) (f^-1 x) @ _).
    exact (ap h (eisretr f x)).
  Qed.

End Retract.

(** * 6. Decidable paths *)

(** The model is [K : Set] and a lemma argument, as in Integers.v's
    section 6: [Q]'s instances live in [Set]. *)
Global Instance decidablepaths_rationals {K : Set} `{IsRationals K} : DecidablePaths K | 10
  := decidablepaths_equiv Q (rationals_to_field Q K) _.
