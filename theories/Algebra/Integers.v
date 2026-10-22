(** The integers' interface. A model of the integers is a commutative
    ring with a strict ring order and, for every ring [A], a ring
    homomorphism into [A] that is the only one: the integers are the
    initial ring. [Int] is a model through [of_int]. Any two models
    are equivalent by their maps into each other, and a commutative
    ring equivalent to a model by a ring homomorphism is one. A model
    has decidable paths, is an integral domain, and [of_nat] into it is
    injective, all by its equivalence with [Int].

    Re-proved from Coq-HoTT Classes.interfaces.integers ([IntegersToRing],
    [Integers]) and Classes.theory.integers ([to_ring_unique],
    [to_ring_unique_alt], [to_ring_involutive], [morphisms_involutive],
    [to_ring_twice], [to_ring_self], [to_ring_injective],
    [integers_to_integers_injective], [naturals_to_integers_injective],
    [retract_is_int], [int_to_int_equiv], [int_dec], [int_nontrivial],
    [int_zero_product], [int_integral_domain]; from math-classes, by
    Eelis van der Weegen, Bas Spitters and Robbert Krebbers) onto the
    Quince tower. The targets are all rings, not only commutative ones,
    [IsRingHom] replaces [IsSemiRingPreserving], the order is
    [IsStrictOrderedRing] in place of a full pseudo-order with an
    apartness, and the naturals are [nat] rather than a model of their
    own interface. [from_int_stmt], transport of statements along the
    equivalence under [Univalence], is not ported.

    Contents:
    1. The classes
    2. [Int] is a model
    3. Uniqueness of the maps
    4. Any two models are equivalent
    5. A ring equivalent to a model is a model
    6. Decidable paths, an integral domain, [of_nat] injective

    Layer: Algebra.
    Dependencies: RingHom, IntInitial; Numbers Int, OfInt, IntOrder, IntAbs;
    Hierarchy Operations, Notations, Monoid, Ring, Orders, OrderedRing;
    HoTT Basics, Types, Truncations, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Orders OrderedRing.
From Quince.Numbers Require Import Int OfInt IntOrder IntAbs.
From Quince.Algebra Require Import RingHom IntInitial.

Local Open Scope hierarchy_scope.

(** * 1. The classes *)

(** The map of a model of the integers into every ring. *)
Class IntegersToRing (Z : Type) :=
  integers_to_ring : forall (A : Type) `{IsRing A}, Z -> A.

Arguments integers_to_ring Z {_} A {_ _ _ _ _ _} _.

Class IsIntegers (Z : Type) `{Plus Z, Mult Z, Zero Z, One Z, Neg Z, Le Z, Lt Z}
  `{IntegersToRing Z} := {
  integers_cring :: IsCommutativeRing Z ;
  integers_order :: IsStrictOrderedRing Z ;
  integers_to_ring_hom :: forall (A : Type) `{IsRing A}, IsRingHom (integers_to_ring Z A) ;
  integers_initial : forall (A : Type) `{IsRing A} (h : Z -> A), IsRingHom h ->
    forall x : Z, integers_to_ring Z A x = h x }.

(** * 2. [Int] is a model *)

Global Instance integerstoring_int : IntegersToRing Int := fun A _ _ _ _ _ _ => of_int.

Global Instance isintegers_int : IsIntegers Int.
Proof.
  srapply Build_IsIntegers.
  intros A ? ? ? ? ? ? h hh x. exact (ringhom_int_unique h x)^.
Qed.

Example integers_to_ring_int_neg : integers_to_ring Int Int (- 4)%int = (- 4)%int := idpath.

(** * 3. Uniqueness of the maps *)

Section Uniqueness.

  Context {Z : Type} `{IsIntegers Z}.

  Lemma to_ring_unique {A : Type} `{IsRing A} (f : Z -> A) `{!IsRingHom f} (x : Z)
    : f x = integers_to_ring Z A x.
  Proof. exact (integers_initial A f _ x)^. Qed.

  Lemma to_ring_unique_alt {A : Type} `{IsRing A} (f g : Z -> A)
    `{!IsRingHom f} `{!IsRingHom g} (x : Z) : f x = g x.
  Proof. exact (to_ring_unique f x @ (to_ring_unique g x)^). Qed.

  Lemma to_ring_self (f : Z -> Z) `{!IsRingHom f} (x : Z) : f x = x.
  Proof. exact (to_ring_unique_alt (IsRingHom1 := isringhom_id) f idmap x). Qed.

  Lemma to_ring_twice {A B : Type} `{IsRing A} `{IsRing B} (f : A -> B) (g : Z -> A)
    (h : Z -> B) `{!IsRingHom f} `{!IsRingHom g} `{!IsRingHom h} (x : Z)
    : f (g x) = h x.
  Proof. exact (to_ring_unique_alt (f o g) h x). Qed.

  (** A ring homomorphism back into [Z] is a left inverse. *)
  Lemma morphisms_involutive {A : Type} `{IsRing A} (f : A -> Z) (g : Z -> A)
    `{!IsRingHom f} `{!IsRingHom g} (x : Z) : f (g x) = x.
  Proof. exact (to_ring_self (f o g) x). Qed.

  (** So a ring homomorphism out of [Z] with one back is injective. *)
  Lemma to_ring_injective {A : Type} `{IsRing A} (f : A -> Z) (g : Z -> A)
    `{!IsRingHom f} `{!IsRingHom g} : IsInjective g.
  Proof.
    intros x y e.
    exact ((morphisms_involutive f g x)^ @ ap f e @ morphisms_involutive f g y).
  Qed.

End Uniqueness.

(** * 4. Any two models are equivalent *)

Section TwoModels.

  Context {Z1 : Type} `{IsIntegers Z1} {Z2 : Type} `{IsIntegers Z2}.

  Lemma to_ring_involutive (x : Z1) : integers_to_ring Z2 Z1 (integers_to_ring Z1 Z2 x) = x.
  Proof. exact (morphisms_involutive _ _ x). Qed.

  Global Instance isequiv_integers_to_integers : IsEquiv (integers_to_ring Z1 Z2)
    := isequiv_adjointify _ (integers_to_ring Z2 Z1)
         (fun y => morphisms_involutive _ _ y) to_ring_involutive.

  Definition equiv_integers : Z1 <~> Z2 := Build_Equiv _ _ (integers_to_ring Z1 Z2) _.

  Lemma integers_to_integers_injective (f : Z1 -> Z2) `{!IsRingHom f} : IsInjective f.
  Proof. exact (to_ring_injective (integers_to_ring Z2 Z1) f). Qed.

End TwoModels.

Example equiv_integers_int : equiv_integers (Z1 := Int) (Z2 := Int) 7%int = 7%int := idpath.

(** * 5. A ring equivalent to a model is a model *)

Section Retract.

  Context {Z : Type} `{IsIntegers Z}.
  Context {Z2 : Type} `{Plus Z2, Mult Z2, Zero Z2, One Z2, Neg Z2, Le Z2, Lt Z2}
    `{!IsCommutativeRing Z2} `{!IsStrictOrderedRing Z2}.
  Context (f : Z -> Z2) `{!IsEquiv f} `{!IsRingHom f}.

  (** Not an instance: instance search would loop through it. *)
  Definition retract_to_ring : IntegersToRing Z2
    := fun A _ _ _ _ _ _ => integers_to_ring Z A o f^-1.

  Local Instance isringhom_retract_inverse : IsRingHom f^-1 := isringhom_inverse f.

  Lemma retract_is_integers : IsIntegers Z2 (H6 := retract_to_ring).
  Proof.
    srapply Build_IsIntegers.
    intros A ? ? ? ? ? ? h hh x. unfold integers_to_ring, retract_to_ring.
    refine (to_ring_unique_alt _ (h o f) (f^-1 x) @ _).
    exact (ap h (eisretr f x)).
  Qed.

End Retract.

(** * 6. Decidable paths, an integral domain, [of_nat] injective *)

(** These map a model into [Int], whose ring instances live in [Set], and
    back into the model itself. [IsRing] is not cumulative, so one
    [IsIntegers] hypothesis serves both targets only when the model and
    the rings it maps into are in [Set]: the model is [Z : Set], and a
    lemma argument rather than a section [Context], whose universes
    would be rigid (docs/process/pitfalls.md, Universes). *)

Global Instance decidablepaths_integers {Z : Set} `{IsIntegers Z} : DecidablePaths Z | 10
  := decidablepaths_equiv Int (integers_to_ring Int Z) _.

Global Instance isintegraldomain_integers {Z : Set} `{IsIntegers Z} : IsIntegralDomain Z.
Proof.
  srapply Build_IsIntegralDomain.
  - intro e. apply (strict_order_irreflexive (A := Z) 0).
    exact (transport (fun w => 0 < w) e strict_ordered_ring_zero_lt_one).
  - intros x y e. set (g := integers_to_ring Z Int).
    assert (e' : g x * g y = 0).
    { exact ((ringhom_mult g x y)^ @ ap g e @ ringhom_zero g). }
    refine (Trunc_functor (-1) _ (int_zero_product _ _ e')).
    intros [s | s]; [left | right];
      exact (to_ring_injective (Z := Z) (of_int (A := Z)) g _ _ (s @ (ringhom_zero g)^)).
Qed.

Lemma of_nat_integers_injective {Z : Set} `{IsIntegers Z} (n m : nat)
  (e : of_nat (A := Z) n = of_nat m) : n = m.
Proof.
  set (g := integers_to_ring Z Int).
  refine ((int_abs_of_nat n)^ @ ap int_abs _ @ int_abs_of_nat m).
  refine ((of_nat_int n)^ @ _ @ of_nat_int m).
  exact ((ringhom_of_nat g n)^ @ ap g e @ ringhom_of_nat g m).
Qed.
