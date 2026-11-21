(** Induction over a model of the integers, and the order under ring
    homomorphisms out of one. A model has induction up from [0] and down
    from [0], and biinduction. A ring homomorphism from a model into an
    ordered ring preserves the order, and into a strictly ordered ring
    preserves the strict order and reflects both.

    Re-proved from Coq-HoTT Classes.orders.integers ([induction],
    [induction_nonneg], [Biinduction]) and Classes.orders.nat_int
    ([orderpreserving_semiring_homomorphism],
    [strictlyorderpreserving_semiring_homomorphism],
    [nat_morphism_order_embedding]); from math-classes, by Eelis van der
    Weegen, Bas Spitters and Robbert Krebbers. As in IntegersOrder, the
    proofs are by the decomposition into [± of_nat n], and [nat_int]'s
    statements for a semiring between the naturals and the integers are
    stated for a model of the integers.

    Contents:
    1. Induction
    2. Ring homomorphisms out of a model

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.orders.integers,
    Classes.orders.nat_int (`induction`, `Biinduction`, the order-preserving
    homomorphisms); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 354
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring
  Orders CRingTactic.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Algebra Require Import RingHom IntInitial Integers IntegersOrder.

Local Open Scope hierarchy_scope.

(** A model is [Z : Set], as in IntegersOrder, and each lemma takes it
    as an argument. *)

(** * 1. Induction *)

Definition integers_induction {Z : Set} `{IsIntegers Z} (P : Z -> Type)
  (p0 : P 0) (pup : forall x, 0 ≤ x -> P x -> P (x + 1))
  (pdown : forall x, x ≤ 0 -> P x -> P (x - 1))
  : forall x, P x.
Proof.
  assert (up : forall n, P (of_nat n)).
  { induction n as [|n IH]; [exact p0 |].
    refine (transport P _ (pup _ (of_nat_nonneg n) IH)). cbn. cring_paths. }
  assert (down : forall n, P (- of_nat n)).
  { induction n as [|n IH]; [exact (transport P group_inv_unit^ p0) |].
    refine (transport P _ (pdown _ _ IH)); [cbn; cring_paths |].
    exact (neg_of_nat_nonpos n). }
  intro x. destruct (integers_nat_or_neg x) as [[n e] | [n e]]; rewrite e; [apply up | apply down].
Defined. (* data: an induction principle *)

Definition integers_biinduction {Z : Set} `{IsIntegers Z} (P : Z -> Type)
  (p0 : P 0) (pS : forall x, P x <-> P (1 + x))
  : forall x, P x.
Proof.
  apply integers_induction; [exact p0 | |].
  - intros x _ p. refine (transport P _ (fst (pS x) p)). cring_paths.
  - intros x _ p. apply (snd (pS (x - 1))).
    refine (transport P _ p). cring_paths.
Defined. (* data: an induction principle *)

(** * 2. Ring homomorphisms out of a model *)

Lemma ringhom_integers_le {Z : Set} `{IsIntegers Z} {A : Type} `{IsOrderedRing A}
  (f : Z -> A) `{!IsRingHom f} (x y : Z) (p : x ≤ y) : f x ≤ f y.
Proof.
  destruct (fst (integers_le_plus x y) p) as [n e].
  rewrite e, (ringhom_plus f), (ringhom_of_nat f n).
  pose proof (ordered_ring_plus_le_l (f x) _ _ (of_nat_nonneg (A := A) n)) as q.
  rewrite monoid_unit_r in q. exact q.
Qed.

Lemma ringhom_integers_lt {Z : Set} `{IsIntegers Z} {A : Type} `{IsStrictOrderedRing A}
  (f : Z -> A) `{!IsRingHom f} (x y : Z) (p : x < y) : f x < f y.
Proof.
  destruct (fst (integers_lt_plus x y) p) as [n e].
  rewrite e, (ringhom_plus f), (ringhom_of_nat f (S n)).
  pose proof (strict_ordered_ring_plus_lt_l (f x) _ _ (of_nat_pos (A := A) n)) as q.
  rewrite monoid_unit_r in q. exact q.
Qed.

Lemma ringhom_integers_le_reflect {Z : Set} `{IsIntegers Z} {A : Type}
  `{IsStrictOrderedRing A} (f : Z -> A) `{!IsRingHom f} (x y : Z) (p : f x ≤ f y) : x ≤ y.
Proof.
  destruct (integers_trichotomy x y) as [[q | e] | q].
  - exact (strict_ordered_ring_lt_le _ _ q).
  - destruct e. exact (reflexivity x).
  - elim (strict_ordered_ring_lt_not_le _ _ (ringhom_integers_lt f y x q) p).
Qed.

Lemma ringhom_integers_lt_reflect {Z : Set} `{IsIntegers Z} {A : Type}
  `{IsStrictOrderedRing A} (f : Z -> A) `{!IsRingHom f} (x y : Z) (p : f x < f y) : x < y.
Proof.
  destruct (integers_trichotomy x y) as [[q | e] | q].
  - exact q.
  - destruct e. elim (strict_order_irreflexive _ p).
  - elim (strict_ordered_ring_lt_not_le _ _ p
      (ringhom_integers_le f y x (strict_ordered_ring_lt_le _ _ q))).
Qed.
