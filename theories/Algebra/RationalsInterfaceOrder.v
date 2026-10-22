(** The order of a model of the rationals. A model [K] is [of_Q] of its
    image in [Q], and [of_Q] preserves and reflects both orders, so the
    order of [K] is [Q]'s; a ring homomorphism from a model into an
    ordered field preserves and reflects both orders. A model rounds up
    strictly, every element below some [of_nat n], so it is an
    Archimedean field, and between two elements lies their average.

    Re-proved from Coq-HoTT Classes.interfaces.round ([RoundUpStrict],
    [round_up_strict]) and Classes.theory.rationals ([Q_average_between],
    [Q_dense], [QLe_dec], [QLt_dec], the order through the map into an
    ordered field); from math-classes, by Eelis van der Weegen, Bas
    Spitters and Robbert Krebbers. [RoundUpStrict] is stated for any
    ordered ring; a model's instance is found by bounded search over
    [Q]'s Archimedean property. The decidability of the order is
    Hierarchy/OrderedField's [le_lt_dec] for every ordered field. The
    lemmas of Classes.theory.rationals on positive rationals and the
    absolute value are left to the premetric spaces of section 12,
    which use them.

    Contents:
    1. A model is [of_Q] of its image in [Q]
    2. The order through [Q]
    3. Ring homomorphisms out of a model
    4. Rounding up; Archimedean
    5. Averages

    Layer: Algebra.
    Dependencies: RingHom, RationalsLocalization, RationalsToField,
    RationalsInterface; Combinatorics BoundedSearch; Numbers Rationals,
    RationalsOrderedField, RationalsArchimedean, OfQ, OfQOrder,
    Linarith; Hierarchy Operations, Notations, Orders, Ring,
    OrderedRing, OrderedField; HoTT Basics, Types, Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Numbers Require Import Rationals RationalsOrderedField RationalsArchimedean.
From Quince.Numbers Require Import OfQ OfQOrder Linarith.
From Quince.Algebra Require Import RingHom RationalsLocalization RationalsToField.
From Quince.Algebra Require Import RationalsInterface.

Local Open Scope hierarchy_scope.

(** A model is [K : Set], as in RationalsInterface.v's section 6, and
    each lemma takes it as an argument. *)

(** * 1. A model is [of_Q] of its image in [Q] *)

Lemma rationals_of_Q_to_Q {K : Set} `{IsRationals K} (x : K)
  : of_Q (rationals_to_field K Q x) = x.
Proof. exact (to_field_self (of_Q o rationals_to_field K Q) x). Qed.

(** * 2. The order through [Q] *)

Lemma rationals_lt_iff {K : Set} `{IsRationals K} (x y : K)
  : x < y <-> rationals_to_field K Q x < rationals_to_field K Q y.
Proof.
  split; intro p.
  - apply (of_Q_lt_reflect (F := K)). rewrite !rationals_of_Q_to_Q. exact p.
  - rewrite <- (rationals_of_Q_to_Q x), <- (rationals_of_Q_to_Q y). exact (of_Q_lt _ _ p).
Qed.

Lemma rationals_le_iff {K : Set} `{IsRationals K} (x y : K)
  : x ≤ y <-> rationals_to_field K Q x ≤ rationals_to_field K Q y.
Proof.
  split; intro p.
  - apply (of_Q_le_reflect (F := K)). rewrite !rationals_of_Q_to_Q. exact p.
  - rewrite <- (rationals_of_Q_to_Q x), <- (rationals_of_Q_to_Q y). exact (of_Q_le _ _ p).
Qed.

(** * 3. Ring homomorphisms out of a model *)

(** Into an ordered field, a ring homomorphism is [of_Q] after the map
    into [Q]. *)
Lemma ringhom_rationals_of_Q {K : Set} `{IsRationals K} {F : Type} `{IsOrderedField F}
  (f : K -> F) `{!IsRingHom f} (x : K) : f x = of_Q (rationals_to_field K Q x).
Proof.
  refine (ap f (rationals_of_Q_to_Q x)^ @ _).
  exact (of_Q_unique (f o of_Q) _).
Qed.

Lemma ringhom_rationals_lt {K : Set} `{IsRationals K} {F : Type} `{IsOrderedField F}
  (f : K -> F) `{!IsRingHom f} (x y : K) (p : x < y) : f x < f y.
Proof.
  rewrite !(ringhom_rationals_of_Q f). exact (of_Q_lt _ _ (fst (rationals_lt_iff x y) p)).
Qed.

Lemma ringhom_rationals_lt_reflect {K : Set} `{IsRationals K} {F : Type} `{IsOrderedField F}
  (f : K -> F) `{!IsRingHom f} (x y : K) (p : f x < f y) : x < y.
Proof.
  rewrite !(ringhom_rationals_of_Q f) in p.
  exact (snd (rationals_lt_iff x y) (of_Q_lt_reflect _ _ p)).
Qed.

Lemma ringhom_rationals_le {K : Set} `{IsRationals K} {F : Type} `{IsOrderedField F}
  (f : K -> F) `{!IsRingHom f} (x y : K) (p : x ≤ y) : f x ≤ f y.
Proof.
  rewrite !(ringhom_rationals_of_Q f). exact (of_Q_le _ _ (fst (rationals_le_iff x y) p)).
Qed.

Lemma ringhom_rationals_le_reflect {K : Set} `{IsRationals K} {F : Type} `{IsOrderedField F}
  (f : K -> F) `{!IsRingHom f} (x y : K) (p : f x ≤ f y) : x ≤ y.
Proof.
  rewrite !(ringhom_rationals_of_Q f) in p.
  exact (snd (rationals_le_iff x y) (of_Q_le_reflect _ _ p)).
Qed.

(** * 4. Rounding up; Archimedean *)

(** Every element lies strictly below a natural number, with the number
    given. *)
Class RoundUpStrict (A : Type) `{Plus A, Zero A, One A, Lt A} :=
  round_up_strict : forall a : A, { n : nat & a < of_nat n }.

Lemma rationals_archimedean {K : Set} `{IsRationals K} (a : K)
  : merely { n : nat & a < of_nat n }.
Proof.
  refine (Trunc_functor (-1) _ (Q_archimedean (rationals_to_field K Q a))).
  intros [n p]. exists n.
  refine (transport (fun w => w < _) (rationals_of_Q_to_Q a) _).
  refine (transport (fun w => _ < w) (of_Q_of_nat n) _).
  exact (of_Q_lt _ _ p).
Qed.

(** [x < y] decided by Hierarchy/OrderedField's [le_lt_dec]. *)
Definition ordered_field_lt_dec {A : Type} `{IsOrderedField A} (x y : A) : Decidable (x < y)
  := match le_lt_dec y x with
     | inl l => inr (fun p => strict_ordered_ring_lt_not_le _ _ p l)
     | inr p => inl p
     end.

Global Instance roundupstrict_rationals {K : Set} `{IsRationals K} : RoundUpStrict K
  := fun a => minimal_n (fun n => a < of_nat n) (fun n => ordered_field_lt_dec _ _)
                (rationals_archimedean a).

(** [Q]'s trichotomy field and the witness of [Q_archimedean] are
    opaque, so neither the decision nor the search computes; these
    check that both are found at [Q]. *)
Example ordered_field_lt_dec_Q : Decidable ((0 : Q) < 1) := ordered_field_lt_dec 0 1.

Example roundupstrict_Q : RoundUpStrict Q := _.

Global Instance isarchimedeanfield_rationals {K : Set} `{IsRationals K} : IsArchimedeanField K
  := Build_IsArchimedeanField K _ _ _ _ _ _ _ _ _ (fun a => tr (round_up_strict a)).

(** * 5. Averages *)

Lemma rationals_average_between {K : Set} `{IsRationals K} (x y : K) (p : x < y)
  : (x < (x + y) / 2) * ((x + y) / 2 < y).
Proof. split; linarith. Qed.

Definition rationals_dense {K : Set} `{IsRationals K} (x y : K) (p : x < y)
  : { z : K & (x < z) * (z < y) }
  := ((x + y) / 2; rationals_average_between x y p).
