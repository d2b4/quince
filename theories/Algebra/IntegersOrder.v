(** The order of a model of the integers. Every element of a model is
    [of_nat n] or [- of_nat n], by its map into [Int]; so the
    non-negative elements are the naturals, [x ≤ y] exactly when [y] is
    [x] plus a natural, [x < y] exactly when [x + 1 ≤ y], and the order
    is total, trichotomous and decidable; in an ordered ring
    [- of_nat n ≤ 0 ≤ of_nat n]. Induction over a model, and the order
    under ring homomorphisms out of one, are IntegersInduction's.

    Re-proved from Coq-HoTT Classes.orders.integers ([slow_int_le_dec]),
    Classes.orders.nat_int ([nat_int_nonneg_decompose],
    [nat_int_le_plus], [nat_int_lt_plus], [lt_iff_plus_1_le],
    [lt_iff_S_le], [pos_ge_1], [le_iff_lt_plus_1], [le_iff_lt_S]) and
    Classes.orders.naturals
    ([negate_to_ring_nonpos], [between_to_ring]); from math-classes, by
    Eelis van der Weegen, Bas Spitters and Robbert Krebbers. The proofs
    are by the decomposition into [± of_nat n], not by a map from a
    model of the naturals; [nat_int]'s statements for a semiring
    between the naturals and the integers are stated for a model of
    the integers, and those of [orders.naturals] about the naturals
    alone are Numbers/Nat's.

    Contents:
    1. Every element is [of_nat n] or [- of_nat n]
    2. The order through the naturals
    3. Trichotomy, totality, decidability

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.orders.integers,
    Classes.orders.nat_int, Classes.orders.naturals (the decomposition, the
    order, trichotomy and decidability); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 354 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring
  Orders CRingTactic.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int IntOrder OfInt IntAbs.
From Quince.Algebra Require Import RingHom IntInitial Integers.

Local Open Scope hierarchy_scope.

(** A model is [Z : Set], as in Integers.v's section 6, and each lemma
    takes it as an argument. *)

(** * 1. Every element is [of_nat n] or [- of_nat n] *)

Lemma integers_of_int_to_int {Z : Set} `{IsIntegers Z} (x : Z)
  : of_int (integers_to_ring Z Int x) = x.
Proof. exact (to_ring_self (of_int o integers_to_ring Z Int) x). Qed.

Definition integers_nat_or_neg {Z : Set} `{IsIntegers Z} (x : Z)
  : { n : nat & x = of_nat n } + { n : nat & x = - of_nat n }.
Proof.
  set (a := integers_to_ring Z Int x).
  destruct (int_abs_spec a) as [e | e]; [left | right]; exists (int_abs a).
  - refine ((integers_of_int_to_int x)^ @ _).
    exact (ap of_int e @ of_int_of_nat _).
  - refine ((integers_of_int_to_int x)^ @ _).
    exact (ap of_int e @ of_int_neg _ @ ap neg (of_int_of_nat _)).
Defined. (* data: the natural is the absolute value *)

Example integers_nat_or_neg_int
  : match integers_nat_or_neg (Z := Int) (- 3)%int with inl _ => O | inr s => s.1 end = 3%nat
  := idpath.

(** In a strictly ordered ring, [- of_nat (S n)] is negative. *)
Lemma neg_of_nat_neg {A : Type} `{IsStrictOrderedRing A} (n : nat) : - of_nat (S n) < (0 : A).
Proof.
  pose proof (strict_ordered_ring_plus_lt_r _ _ (- of_nat (S n)) (of_nat_pos (A := A) n)) as p.
  rewrite monoid_unit_l, group_inv_r in p. exact p.
Qed.

(** In an ordered ring, [- of_nat n ≤ 0 ≤ of_nat n]. *)
Lemma neg_of_nat_nonpos {A : Type} `{IsOrderedRing A} (n : nat) : - of_nat n ≤ (0 : A).
Proof.
  pose proof (ordered_ring_plus_le_r _ _ (- of_nat n) (of_nat_nonneg (A := A) n)) as p.
  rewrite monoid_unit_l, group_inv_r in p. exact p.
Qed.

Lemma neg_of_nat_le_of_nat {A : Type} `{IsOrderedRing A} (n : nat) : - of_nat n ≤ (of_nat n : A).
Proof. exact (transitivity (neg_of_nat_nonpos n) (of_nat_nonneg n)). Qed.

(** * 2. The order through the naturals *)

Definition integers_nonneg_nat {Z : Set} `{IsIntegers Z} (x : Z) (p : 0 ≤ x)
  : { n : nat & x = of_nat n }.
Proof.
  destruct (integers_nat_or_neg x) as [s | [[|n] e]]; [exact s | |].
  - exists O. exact (e @ group_inv_unit).
  - elim (strict_ordered_ring_lt_not_le _ _ (neg_of_nat_neg n) (transport (fun w => 0 ≤ w) e p)).
Defined. (* data: the natural is the absolute value *)

Lemma integers_le_plus {Z : Set} `{IsIntegers Z} (x y : Z)
  : x ≤ y <-> { n : nat & y = x + of_nat n }.
Proof.
  split.
  - intro p. destruct (integers_nonneg_nat (y - x)) as [n e].
    + pose proof (ordered_ring_plus_le_r _ _ (- x) p) as q.
      rewrite group_inv_r in q. exact q.
    + exists n. rewrite <- e. cring_paths.
  - intros [n e]. rewrite e.
    pose proof (ordered_ring_plus_le_l x _ _ (of_nat_nonneg (A := Z) n)) as q.
    rewrite monoid_unit_r in q. exact q.
Qed.

Lemma integers_lt_plus {Z : Set} `{IsIntegers Z} (x y : Z)
  : x < y <-> { n : nat & y = x + of_nat (S n) }.
Proof.
  split.
  - intro p. destruct (fst (integers_le_plus x y) (strict_ordered_ring_lt_le _ _ p)) as [[|n] e].
    + elim (strict_order_irreflexive x (transport (fun w => x < w) (e @ monoid_unit_r x) p)).
    + exists n. exact e.
  - intros [n e]. rewrite e.
    pose proof (strict_ordered_ring_plus_lt_l x _ _ (of_nat_pos (A := Z) n)) as q.
    rewrite monoid_unit_r in q. exact q.
Qed.

Lemma integers_lt_iff_plus_1_le {Z : Set} `{IsIntegers Z} (x y : Z) : x < y <-> x + 1 ≤ y.
Proof.
  split.
  - intro p. destruct (fst (integers_lt_plus x y) p) as [n e].
    apply (snd (integers_le_plus _ _)). exists n. rewrite e. cbn. cring_paths.
  - intro p. refine (lt_le_trans _ _ _ _ p).
    pose proof (strict_ordered_ring_plus_lt_l x _ _ (strict_ordered_ring_zero_lt_one (A := Z)))
      as q.
    rewrite monoid_unit_r in q. exact q.
Qed.

Lemma integers_pos_ge_1 {Z : Set} `{IsIntegers Z} (x : Z) : 0 < x <-> 1 ≤ x.
Proof.
  refine (iff_compose (integers_lt_iff_plus_1_le 0 x) _).
  exact (transport (fun w => w ≤ x <-> 1 ≤ x) (monoid_unit_l (op := plus) (one : Z))^
    (iff_reflexive _)).
Qed.

Lemma integers_le_iff_lt_plus_1 {Z : Set} `{IsIntegers Z} (x y : Z) : x ≤ y <-> x < y + 1.
Proof.
  split.
  - intro p. refine (le_lt_trans _ _ _ p _).
    pose proof (strict_ordered_ring_plus_lt_l y _ _ (strict_ordered_ring_zero_lt_one (A := Z)))
      as q.
    rewrite monoid_unit_r in q. exact q.
  - intro p. apply (ordered_ring_plus_le_cancel_l 1).
    pose proof (fst (integers_lt_iff_plus_1_le x (y + 1)) p) as q.
    refine (transport (fun w => w ≤ _) _ (transport (fun w => _ ≤ w) _ q)); cring_paths.
Qed.

(** * 3. Trichotomy, totality, decidability *)

Definition integers_trichotomy {Z : Set} `{IsIntegers Z} (x y : Z)
  : ((x < y) + (x = y)) + (y < x).
Proof.
  destruct (integers_nat_or_neg (y - x)) as [[[|n] e] | [[|n] e]].
  - left; right. refine ((monoid_unit_r x)^ @ ap (fun w => x + w) e^ @ _). cring_paths.
  - left; left. apply (snd (integers_lt_plus x y)). exists n.
    rewrite <- e. cring_paths.
  - left; right. refine ((monoid_unit_r x)^ @ ap (fun w => x + w) (group_inv_unit^ @ e^) @ _).
    cring_paths.
  - right. apply (snd (integers_lt_plus y x)). exists n.
    refine (_ @ ap (fun w => y + w) (ap neg e @ group_inv_inv _)). cring_paths.
Defined. (* data: the case decides the order *)

Global Instance istotalorder_integers {Z : Set} `{IsIntegers Z} : IsTotalOrder Z.
Proof.
  srapply Build_IsTotalOrder.
  intros x y. destruct (integers_trichotomy x y) as [[p | e] | p].
  - exact (tr (inl (strict_ordered_ring_lt_le _ _ p))).
  - destruct e. exact (tr (inl (reflexivity x))).
  - exact (tr (inr (strict_ordered_ring_lt_le _ _ p))).
Qed.

Global Instance decidable_le_integers {Z : Set} `{IsIntegers Z} (x y : Z) : Decidable (x ≤ y) | 10.
Proof.
  destruct (integers_trichotomy x y) as [[p | e] | p].
  - exact (inl (strict_ordered_ring_lt_le _ _ p)).
  - destruct e. exact (inl (reflexivity x)).
  - exact (inr (strict_ordered_ring_lt_not_le _ _ p)).
Defined. (* computes: the decision by trichotomy *)

Global Instance decidable_lt_integers {Z : Set} `{IsIntegers Z} (x y : Z) : Decidable (x < y) | 10.
Proof.
  destruct (integers_trichotomy x y) as [[p | e] | p].
  - exact (inl p).
  - destruct e. exact (inr (strict_order_irreflexive x)).
  - exact (inr (fun q => strict_ordered_ring_lt_not_le _ _ q (strict_ordered_ring_lt_le _ _ p))).
Defined. (* computes: the decision by trichotomy *)
