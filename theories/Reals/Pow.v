(** Natural-number powers of a real: [pow] is Hierarchy/Power's [npow]
    at [R], under the names of Rocq Stdlib's [pow] in Rfunctions.v
    where one exists, each a projection of the Power lemma at the
    ordered field of reals; then the laws that need the order and the
    absolute value of the reals: powers of a product, of an absolute
    value, monotonicity in the base, and Bernoulli's inequality. No
    notation: HoTT reserves the symbol ^ for path inversion.

    Contents:
    1. The facade over [npow]
    2. Products, absolute values, order

    Original. A facade over Hierarchy/Power since 2026-10-17; before
    that a recursion of its own.

    Layer: Reals.
    Dependencies: Axioms, Ring, Order, Inequalities, Abs, AbsTriangle,
    Hierarchy Operations, Notations, Monoid, Ring, OrderedRing, Power,
    HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing Power.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The facade over [npow] *)

Definition pow : R -> nat -> R := npow.

Example pow_two (x : R) : pow x 2 = x * (x * 1) := idpath.

Lemma pow_0 (x : R) : pow x 0 = 1.
Proof. reflexivity. Defined.

Lemma pow_S (x : R) (n : nat) : pow x (S n) = x * pow x n.
Proof. reflexivity. Defined.

Lemma pow_1 (x : R) : pow x 1 = x.
Proof. exact (npow_one_r x). Defined.

Lemma pow_1_l (n : nat) : pow 1 n = 1.
Proof. exact (npow_one_l n). Defined.

Lemma pow_plus (x : R) (n m : nat) : pow x (n + m)%nat = pow x n * pow x m.
Proof. exact (npow_add x n m). Defined.

Lemma pow_mult (x : R) (n m : nat) : pow x (n * m)%nat = pow (pow x m) n.
Proof. exact (npow_mul x n m). Defined.

Lemma pow_lt (x : R) (n : nat) : 0 < x -> 0 < pow x n.
Proof. exact (npow_pos x n). Defined.

Lemma pow_le (x : R) (n : nat) : 0 ≤ x -> 0 ≤ pow x n.
Proof. exact (npow_nonneg x n). Defined.

(** * 2. Products, absolute values, order *)

Lemma pow_mult_distrib (x y : R) (n : nat) : pow (x * y) n = pow x n * pow y n.
Proof.
  induction n as [| n IH].
  - exact (Rmult_1_l one)^.
  - change (pow x (S n) * pow y (S n)) with ((x * pow x n) * (y * pow y n)).
    refine (ap (mult (x * y)) IH @ _). ring_paths.
Qed.

Lemma pow_abs (x : R) (n : nat) : Rabs (pow x n) = pow (Rabs x) n.
Proof.
  induction n as [| n IH].
  - exact Rabs_R1.
  - exact (Rabs_mult x (pow x n) @ ap (mult (Rabs x)) IH).
Qed.

Lemma pow_incr (x y : R) (n : nat) : 0 ≤ x -> x ≤ y -> pow x n ≤ pow y n.
Proof.
  intros Hx Hxy. induction n as [| n IH].
  - exact (Rle_refl _).
  - exact (Rle_trans _ (x * pow y n) _ (Rmult_le_compat_l x _ _ Hx IH)
             (Rmult_le_compat_r (pow y n) x y (pow_le y n (Rle_trans 0 x y Hx Hxy)) Hxy)).
Qed.

Lemma pow_R1_Rle (x : R) (n : nat) : 1 ≤ x -> 1 ≤ pow x n.
Proof.
  intro Hx. induction n as [| n IH].
  - exact (Rle_refl _).
  - refine (Rle_trans _ (1 * pow x n) _ (Rle_rewrite_r (Rmult_1_l _)^ IH) _).
    exact (Rmult_le_compat_r (pow x n) 1 x (Rle_trans _ _ _ (Rlt_le_incl _ _ Rlt_0_1) IH) Hx).
Qed.

(** Bernoulli's inequality. *)
Lemma pow_bernoulli (h : R) (n : nat) : 0 ≤ h -> 1 + INR n * h ≤ pow (1 + h) n.
Proof.
  intro Hh. induction n as [| n IH].
  - right. cbn. ring_paths.
  - refine (Rle_trans _ ((1 + h) * (1 + INR n * h)) _ _
              (Rmult_le_compat_l (1 + h) _ _ (Rplus_le_0_compat _ _ (Rlt_le_incl _ _ Rlt_0_1) Hh) IH)).
    refine (Rle_rewrite_r _ (Rle_plus_nonneg (1 + INR (S n) * h) (INR n * (h * h))
              (Rmult_le_pos _ _ (INR_nonneg n) (Rmult_le_pos h h Hh Hh)))).
    cbn. ring_paths.
Qed.
