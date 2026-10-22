(** The absolute value of a model of the integers. [integers_abs x] is
    the natural number [n] with [of_nat n = x] or [of_nat n = - x]; it is
    Numbers/IntAbs's [int_abs] of the image of [x] in [Int], and the only
    such natural. It fixes the naturals, ignores sign, is zero only at
    zero, adds over non-negative elements and is multiplicative.

    Re-proved from Coq-HoTT Classes.interfaces.integers ([IntAbs],
    [int_abs]) and Classes.theory.int_abs ([int_abs_unique],
    [int_abs_spec], [int_abs_sig_alt], [int_abs_nat],
    [int_abs_negate_nat], [int_abs_negate], [int_abs_0_alt],
    [int_abs_ne_0], [int_abs_0], [int_abs_nonneg], [int_abs_nonpos],
    [int_abs_1], [int_abs_nonneg_plus], [int_abs_mult]; from
    math-classes, by Eelis van der Weegen, Bas Spitters and Robbert
    Krebbers) onto the Quince tower. Upstream [IntAbs] is a class of
    choices of a natural with its sign, and [int_abs_unique] says any
    two agree; here the absolute value is one definition through [Int],
    and uniqueness is of the natural.

    Contents:
    1. The absolute value and its uniqueness
    2. Sign, zero and one
    3. Sums and products

    Layer: Algebra.
    Dependencies: Integers, IntegersOrder, RingHom, IntInitial; Numbers
    Int, IntOrder, IntAbs; Hierarchy Operations, Notations, Monoid,
    Group, Ring, Orders, OrderedRing; HoTT Basics, Types, Spaces.Nat,
    Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders OrderedRing.
From Quince.Numbers Require Import Int IntOrder IntAbs.
From Quince.Algebra Require Import RingHom IntInitial Integers IntegersOrder.

Local Open Scope hierarchy_scope.

(** A model is [Z : Set], as in Integers.v's section 6. *)

(** * 1. The absolute value and its uniqueness *)

Definition integers_abs {Z : Set} `{IsIntegers Z} (x : Z) : nat
  := int_abs (integers_to_ring Z Int x).

Example integers_abs_int : integers_abs (Z := Int) (- 6)%int = 6%nat := idpath.

Lemma integers_abs_of_nat {Z : Set} `{IsIntegers Z} (n : nat)
  : integers_abs (of_nat (A := Z) n) = n.
Proof.
  unfold integers_abs. rewrite (ringhom_of_nat (integers_to_ring Z Int) n), of_nat_int.
  exact (int_abs_of_nat n).
Qed.

Lemma integers_abs_neg {Z : Set} `{IsIntegers Z} (x : Z) : integers_abs (- x) = integers_abs x.
Proof.
  unfold integers_abs. rewrite (ringhom_neg (integers_to_ring Z Int) x). exact (int_abs_neg _).
Qed.

Lemma integers_abs_neg_nat {Z : Set} `{IsIntegers Z} (n : nat)
  : integers_abs (- of_nat (A := Z) n) = n.
Proof. exact (integers_abs_neg _ @ integers_abs_of_nat n). Qed.

(** The only natural that is [x] or [- x]. *)
Lemma integers_abs_unique {Z : Set} `{IsIntegers Z} (x : Z) (n : nat)
  (p : (of_nat n = x) + (of_nat n = - x)) : n = integers_abs x.
Proof.
  destruct p as [e | e].
  - exact ((integers_abs_of_nat n)^ @ ap integers_abs e).
  - refine ((integers_abs_of_nat n)^ @ ap integers_abs e @ integers_abs_neg x).
Qed.

Lemma integers_abs_spec {Z : Set} `{IsIntegers Z} (x : Z)
  : (of_nat (integers_abs x) = x) + (of_nat (integers_abs x) = - x).
Proof.
  destruct (integers_nat_or_neg x) as [[n e] | [n e]].
  - left. rewrite e. exact (ap of_nat (integers_abs_of_nat n)).
  - right. rewrite e, integers_abs_neg_nat. exact (group_inv_inv _)^.
Qed.

(** * 2. Sign, zero and one *)

Lemma integers_abs_nonneg {Z : Set} `{IsIntegers Z} (x : Z) (p : 0 ≤ x)
  : of_nat (integers_abs x) = x.
Proof.
  destruct (integers_nonneg_nat x p) as [n e]. rewrite e.
  exact (ap of_nat (integers_abs_of_nat n)).
Qed.

Lemma integers_abs_nonpos {Z : Set} `{IsIntegers Z} (x : Z) (p : x ≤ 0)
  : of_nat (integers_abs x) = - x.
Proof.
  rewrite <- integers_abs_neg. apply integers_abs_nonneg.
  pose proof (ordered_ring_plus_le_r _ _ (- x) p) as q.
  rewrite group_inv_r, monoid_unit_l in q. exact q.
Qed.

Lemma integers_abs_zero {Z : Set} `{IsIntegers Z} : integers_abs (0 : Z) = O.
Proof. exact (integers_abs_of_nat O). Qed.

Lemma integers_abs_one {Z : Set} `{IsIntegers Z} : integers_abs (1 : Z) = 1%nat.
Proof. unfold integers_abs. rewrite (ringhom_one (integers_to_ring Z Int)). reflexivity. Qed.

Lemma integers_abs_zero_iff {Z : Set} `{IsIntegers Z} (x : Z) : integers_abs x = O <-> x = 0.
Proof.
  split.
  - intro e. destruct (integers_abs_spec x) as [s | s]; rewrite e in s.
    + exact s^.
    + exact ((group_inv_inv x)^ @ ap neg s^ @ group_inv_unit).
  - intro e. rewrite e. exact integers_abs_zero.
Qed.

Lemma integers_abs_ne_zero {Z : Set} `{IsIntegers Z} (x : Z) : integers_abs x <> O <-> x <> 0.
Proof.
  split; intros n e; apply n.
  - exact (snd (integers_abs_zero_iff x) e).
  - exact (fst (integers_abs_zero_iff x) e).
Qed.

(** * 3. Sums and products *)

Lemma integers_abs_nonneg_plus {Z : Set} `{IsIntegers Z} (x y : Z) (p : 0 ≤ x) (q : 0 ≤ y)
  : integers_abs (x + y) = (integers_abs x + integers_abs y)%nat.
Proof.
  symmetry. apply integers_abs_unique. left.
  rewrite (of_nat_add (H3 := issemiring_isring)), integers_abs_nonneg, integers_abs_nonneg;
    trivial.
Qed.

Lemma integers_abs_mult {Z : Set} `{IsIntegers Z} (x y : Z)
  : integers_abs (x * y) = (integers_abs x * integers_abs y)%nat.
Proof.
  unfold integers_abs. rewrite (ringhom_mult (integers_to_ring Z Int) x y). exact (int_abs_mul _ _).
Qed.
