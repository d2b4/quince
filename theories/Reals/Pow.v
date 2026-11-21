(** Natural-number powers of a real: [pow] is Hierarchy/Power's [npow]
    at [R], each law a projection of the Power lemma at the ordered
    field of reals; then the laws that need the order and the
    absolute value of the reals: powers of a product, of an absolute
    value, monotonicity in the base and, between [0] and [1], in the
    exponent, and Bernoulli's inequality. No notation: HoTT reserves
    the symbol ^ for path inversion.

    Names: [pow_1], [pow_lt], [pow_le], [pow_incr] (its two
    hypotheses curried) and [pow_R1_Rle] are Rocq Stdlib
    Rfunctions.v's lemmas under their names. [pow_0], [pow_plus],
    [pow_1_l] and [pow_mult_distrib] are Stdlib's [pow_O], [pow_add],
    [pow1] and [Rpow_mult_distr] under other names; [pow_abs] is
    Stdlib's [RPow_abs] with its sides swapped; [pow_mult] states
    [pow x (n * m) = pow (pow x m) n], where Stdlib's [pow_mult]
    states [x ^ (n1 * n2) = (x ^ n1) ^ n2]. [pow_S] is Stdlib's
    defining equation; the other names are not Stdlib's.

    Contents:
    1. The facade over [npow]
    2. Products, absolute values, order

    Original. A facade over Hierarchy/Power since 2026-10-17; before
    that a recursion of its own.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing Power
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
Local Open Scope hierarchy_scope.

(** * 1. The facade over [npow] *)

Definition pow : R -> nat -> R := npow.

Example pow_two (x : R) : pow x 2 = x * (x * 1) := idpath.

Lemma pow_0 (x : R) : pow x 0 = 1.
Proof. reflexivity. Qed.

Lemma pow_S (x : R) (n : nat) : pow x (S n) = x * pow x n.
Proof. reflexivity. Qed.

Lemma pow_1 `{ua : Univalence} (x : R) : pow x 1 = x.
Proof. exact (npow_one_r x). Qed.

Lemma pow_1_l `{ua : Univalence} (n : nat) : pow 1 n = 1.
Proof. exact (npow_one_l n). Qed.

Lemma pow_plus `{ua : Univalence} (x : R) (n m : nat) : pow x (n + m)%nat = pow x n * pow x m.
Proof. exact (npow_add x n m). Qed.

Lemma pow_mult `{ua : Univalence} (x : R) (n m : nat) : pow x (n * m)%nat = pow (pow x m) n.
Proof. exact (npow_mul x n m). Qed.

Lemma pow_lt `{ua : Univalence} (x : R) (n : nat) : 0 < x -> 0 < pow x n.
Proof. exact (npow_pos x n). Qed.

Lemma pow_le `{ua : Univalence} (x : R) (n : nat) : 0 ≤ x -> 0 ≤ pow x n.
Proof. exact (npow_nonneg x n). Qed.

(** * 2. Products, absolute values, order *)

Lemma pow_mult_distrib `{ua : Univalence} (x y : R) (n : nat) : pow (x * y) n = pow x n * pow y n.
Proof. exact (@npow_mult_distrib R _ _ iscommutativemonoid_mult_iscommutativering x y n). Qed.

Lemma pow_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) : Rabs (pow x n) = pow (Rabs x) n.
Proof. exact (npow_map Rabs Rabs_mult Rabs_R1 x n). Qed.

Lemma pow_incr `{ua : Univalence} (x y : R) (n : nat) : 0 ≤ x -> x ≤ y -> pow x n ≤ pow y n.
Proof.
  intros Hx Hxy. induction n as [| n IH].
  - exact (Rle_refl _).
  - exact (Rle_trans _ (x * pow y n) _ (Rmult_le_compat_l x _ _ Hx IH)
             (Rmult_le_compat_r (pow y n) x y (pow_le y n (Rle_trans 0 x y Hx Hxy)) Hxy)).
Qed.

Lemma pow_R1_Rle `{ua : Univalence} (x : R) (n : nat) : 1 ≤ x -> 1 ≤ pow x n.
Proof.
  intro Hx. induction n as [| n IH].
  - exact (Rle_refl _).
  - refine (Rle_trans _ (1 * pow x n) _ (Rle_rewrite_r (Rmult_1_l _)^ IH) _).
    exact (Rmult_le_compat_r (pow x n) 1 x (Rle_trans _ _ _ (Rlt_le_incl _ _ Rlt_0_1) IH) Hx).
Qed.

(** Between [0] and [1], a power shrinks as the exponent grows. *)
Lemma pow_le_pow_le_one `{ua : Univalence} (x : R) (i k : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1)
  (hik : (i <= k)%nat)
  : pow x k ≤ pow x i.
Proof.
  induction hik as [| k hik IH]; [exact (Rle_refl _) |].
  rewrite pow_S. refine (Rle_trans _ _ _ _ IH).
  refine (Rle_trans _ (1 * pow x k) _ (Rmult_le_compat_r _ _ _ (pow_le _ _ h0) h1) _).
  rewrite Rmult_1_l. exact (Rle_refl _).
Qed.

(** Between [0] and [1], every power is at most [1]. *)
Lemma pow_le_one `{ua : Univalence} (x : R) (n : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : pow x n ≤ 1.
Proof. exact (pow_le_pow_le_one x 0 n h0 h1 (leq_zero_l n)). Qed.

Lemma pow_succ_le `{ua : Univalence}
  (x : R) (n : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : pow x (S n) ≤ pow x n.
Proof. exact (pow_le_pow_le_one x n (S n) h0 h1 (leq_succ_r (leq_refl n))). Qed.

(** Bernoulli's inequality. *)
Lemma pow_bernoulli `{ua : Univalence} (h : R) (n : nat) : 0 ≤ h -> 1 + INR n * h ≤ pow (1 + h) n.
Proof.
  intro Hh. induction n as [| n IH].
  - right. cbn. cring_paths.
  - refine (Rle_trans _ ((1 + h) * (1 + INR n * h)) _ _
              (Rmult_le_compat_l (1 + h) _ _ (Rplus_le_0_compat _ _ (Rlt_le_incl _ _ Rlt_0_1) Hh) IH)).
    refine (Rle_rewrite_r _ (Rle_plus_nonneg (1 + INR (S n) * h) (INR n * (h * h))
              (Rmult_le_pos _ _ (INR_nonneg n) (Rmult_le_pos h h Hh Hh)))).
    cbn. cring_paths.
Qed.
