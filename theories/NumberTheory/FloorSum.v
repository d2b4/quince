(** Eisenstein's lattice-point count. For odd [p = 2h + 1] and
    [q = 2g + 1] with [q·k ≠ p·j] for [1 ≤ k ≤ h], [1 ≤ j ≤ g], so for
    distinct odd primes,
    [Σ_{k=1}^{h} ⌊qk/p⌋ + Σ_{j=1}^{g} ⌊pj/q⌋ = h·g]. Each floor [⌊qk/p⌋]
    counts the [j ≤ g] with [pj ≤ qk], the points of the rectangle
    [[1, h] × [1, g]] on or below the diagonal over [k]; the other sum
    counts the points above it. Section 4 also gives [nat_cring], which
    proves an identity of natural numbers as a ring identity of their
    images in the integers.

    Original. The statement is Mathlib's
    [ZMod.sum_mul_div_add_sum_mul_div_eq_mul], and the count of a floor
    its [ZMod.div_eq_filter_card]
    (NumberTheory.LegendreSymbol.GaussEisensteinLemmas, read at
    [56a00585]); the proof by double counting is the classical one;
    nothing is copied.

    Contents:
    1. Counting below a bound
    2. A floor as a count
    3. The floor sum
    4. The lattice-point count

    Layer: NumberTheory.
    Dependencies: Totient; Combinatorics Counting, ListSum, FiniteSum;
    Numbers Nat, Int, IntAbs; Algebra CRingTactic; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat, Spaces.Int,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int
  Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import Counting ListSum FiniteSum.
From Quince.Numbers Require Import Nat Int IntAbs.
From Quince.Algebra Require Import CRingTactic.
From Quince.NumberTheory Require Import Totient.

Local Open Scope hierarchy_scope.

(** * 1. Counting below a bound *)

(** Of the places [0, …, n − 1], [m ≤ n] are below [m]. *)
Lemma count_fin_below (n m : nat) (l : (m <= n)%nat)
  : sum_fin n (indicator (fun x : Fin n => (fin_to_nat x < m)%nat)) = m.
Proof.
  revert m l. induction n as [| n IH]; intros m l.
  - exact (path_zero_leq_zero_r _ l)^.
  - change (sum_fin n (indicator (fun x : Fin n => (fin_to_nat x < m)%nat))
            + indicator (fun x : Fin (S n) => (fin_to_nat x < m)%nat) (inr tt) = m).
    unfold indicator at 2. destruct (dec (fin_to_nat (n := S n) (inr tt) < m)%nat) as [c | nc].
    + change (n < m)%nat in c. destruct (leq_antisym l c)^.
      refine (ap (fun w => w + 1%nat) (_ @ IH n (leq_refl n)) @ nat_add_comm _ 1).
      apply sum_fin_ext. intro x. apply indicator_iff. intro x'. split.
      * intros _. exact (is_bounded_fin_to_nat x').
      * intro c'. exact (leq_succ_r c').
    + change (~ (n < m)%nat) in nc. refine (nat_add_zero_r _ @ IH m _).
      exact (fst leq_iff_not_gt nc).
Qed.

(** * 2. A floor as a count *)

Lemma mul_div_le (c d : nat) : (d * (c / d) <= c)%nat.
Proof.
  exact (transport (fun w => (d * (c / d) <= w)%nat) (nat_div_mod_spec c d)^ (leq_add_r _ _)).
Qed.

Lemma lt_mul_succ_div (c d : nat) (hd : (0 < d)%nat) : (c < d * S (c / d))%nat.
Proof.
  refine (transport (fun w => (w < d * S (c / d))%nat) (nat_div_mod_spec c d)^ _).
  rewrite nat_mul_succ_r. exact (nat_add_l_strictly_monotone _ (nat_mod_lt_r c d hd)).
Qed.

(** [d(j + 1) ≤ c] exactly when [j < ⌊c/d⌋]. *)
Lemma mul_succ_le_iff (c d j : nat) (hd : (0 < d)%nat)
  : (d * S j <= c)%nat <-> (j < c / d)%nat.
Proof.
  split.
  - intro l. apply gt_iff_not_leq. intro l'.
    exact (lt_irrefl _ (lt_leq_lt_trans (leq_trans (nat_mul_l_monotone d (leq_succ l')) l)
                                         (lt_mul_succ_div c d hd))).
  - intro l. exact (leq_trans (nat_mul_l_monotone d l) (mul_div_le c d)).
Qed.

Lemma div_le_of_lt (x d g : nat) (l : (x < d * S g)%nat) : (x / d <= g)%nat.
Proof.
  apply leq_iff_not_gt. intro c.
  exact (lt_irrefl _ (lt_leq_lt_trans (leq_trans (nat_mul_l_monotone d c) (mul_div_le x d)) l)).
Qed.

(** When [⌊c/d⌋ ≤ g], it is the number of [j] in [1, …, g] with
    [dj ≤ c]. *)
Lemma count_quotient (c d g : nat) (hd : (0 < d)%nat) (l : (c / d <= g)%nat)
  : sum_fin g (indicator (fun y : Fin g => (d * S (fin_to_nat y) <= c)%nat)) = (c / d)%nat.
Proof.
  refine (_ @ count_fin_below g (c / d) l). apply sum_fin_ext. intro y.
  apply indicator_iff. intro y'. exact (mul_succ_le_iff c d _ hd).
Qed.

(** * 3. The floor sum *)

(** Eisenstein's sum [Σ_{k=1}^{p/2} ⌊ak/p⌋]; the place [x] of
    [Fin (p/2)] stands for [k = x + 1]. *)
Definition floor_sum (p a : nat) : nat
  := sum_fin (p / 2) (fun x : Fin (p / 2) => ((a * S (fin_to_nat x)) / p)%nat).

(** [⌊3/7⌋ + ⌊6/7⌋ + ⌊9/7⌋ = 1] and
    [⌊7/11⌋ + ⌊14/11⌋ + ⌊21/11⌋ + ⌊28/11⌋ + ⌊35/11⌋ = 7]. *)
Example floor_sum_small : (floor_sum 7 3, floor_sum 11 7) = (1%nat, 7%nat) := idpath.

(** * 4. The lattice-point count *)

Lemma nat_path_of_int (a b : nat) (e : int_of_nat a = int_of_nat b) : a = b.
Proof. exact ((int_abs_of_nat a)^ @ ap int_abs e @ int_abs_of_nat b). Qed.

Lemma int_succ_plus_one (x : Int) : (x.+1 = x + 1)%int.
Proof. exact (ap int_succ (int_add_0_r x)^ @ (int_add_succ_r x 0)^). Qed.

(** Proves an identity of natural numbers built from [+], [*], [S] and
    numerals: [int_of_nat] carries it into the integers, where it is a
    commutative ring identity for [cring_paths]. *)
Ltac nat_cring :=
  apply nat_path_of_int;
  repeat first [ rewrite <- int_nat_mul | rewrite <- int_nat_add | rewrite <- int_nat_succ ];
  repeat rewrite int_succ_plus_one;
  change int_add with (@plus Int plus_int); change int_mul with (@mult Int mult_int);
  change (int_of_nat 0) with (@zero Int zero_int); change (posS O) with (@one Int one_int);
  cring_paths.

Example nat_cring_odd (a s b : nat) : (S (2 * a) * s + 2 * b = 2 * (a * s + b) + s)%nat.
Proof. nat_cring. Qed.

(** [(2g + 1)h < (2h + 1)(g + 1)], the difference being [h + g + 1]. *)
Lemma odd_mul_bound (h g : nat) : (S (2 * g) * h < S (2 * h) * S g)%nat.
Proof.
  assert (e : (S (2 * h) * S g = S (2 * g) * h + S (h + g))%nat) by nat_cring.
  rewrite e, nat_add_succ_r. exact (leq_succ (leq_add_r _ _)).
Qed.

(** A sum of the two indicators of [a ≤ b] and [b < a] is [1]. *)
Lemma indicator_le_gt (a b : nat)
  : ((if dec (a <= b)%nat then 1 else 0) + (if dec (b < a)%nat then 1 else 0) = 1)%nat.
Proof.
  destruct (dec (a <= b)%nat) as [l | nl], (dec (b < a)%nat) as [c | nc].
  - elim (lt_irrefl _ (lt_leq_lt_trans l c)).
  - reflexivity.
  - reflexivity.
  - elim (nc (fst gt_iff_not_leq nl)).
Qed.

Section Lattice.
  Context (p q : nat) (hp : p = S (2 * (p / 2))) (hq : q = S (2 * (q / 2)))
    (nc : forall k j : nat, (S k <= p / 2)%nat -> (S j <= q / 2)%nat -> q * S k <> p * S j).

  Local Notation h := (p / 2)%nat.
  Local Notation g := (q / 2)%nat.

  Lemma floor_bound (k : nat) (l : (k <= h)%nat) : ((q * k) / p <= g)%nat.
  Proof.
    apply div_le_of_lt. refine (lt_leq_lt_trans (nat_mul_l_monotone q l) _).
    refine (transport (fun w => (q * h < w * S g)%nat) hp^ _).
    exact (transport (fun w => (w * h < S (2 * h) * S g)%nat) hq^ (odd_mul_bound h g)).
  Qed.

  Lemma floor_sum_count
    : floor_sum p q
      = sum_fin h (fun x : Fin h =>
          sum_fin g (indicator (fun y : Fin g => (p * S (fin_to_nat y) <= q * S (fin_to_nat x))%nat))).
  Proof.
    apply sum_fin_ext. intro x. symmetry. apply count_quotient.
    - exact (transport (fun w => (0 < w)%nat) hp^ (leq_succ (leq_zero_l _))).
    - exact (floor_bound _ (is_bounded_fin_to_nat x)).
  Qed.

End Lattice.

(** Eisenstein's count: the floors of the two sums together count the
    points of the rectangle [[1, p/2] × [1, q/2]], none of which lies on
    its diagonal. *)
Theorem lattice_count (p q : nat) (hp : p = S (2 * (p / 2))) (hq : q = S (2 * (q / 2)))
  (nc : forall k j : nat, (S k <= p / 2)%nat -> (S j <= q / 2)%nat -> q * S k <> p * S j)
  : floor_sum p q + floor_sum q p = ((p / 2) * (q / 2))%nat.
Proof.
  rewrite (floor_sum_count p q hp hq), (floor_sum_count q p hq hp).
  assert (e : forall y : Fin (q / 2),
             sum_fin (p / 2) (indicator (fun x : Fin (p / 2) =>
                                           (q * S (fin_to_nat x) <= p * S (fin_to_nat y))%nat))
             = sum_fin (p / 2) (indicator (fun x : Fin (p / 2) =>
                                             (q * S (fin_to_nat x) < p * S (fin_to_nat y))%nat))).
  { intro y. apply sum_fin_ext. intro x. apply indicator_iff. intro x'. split.
    - intro l. destruct (equiv_leq_lt_or_eq l) as [c | c]; [exact c |].
      elim (nc _ _ (is_bounded_fin_to_nat x') (is_bounded_fin_to_nat y) c).
    - exact leq_succ_l. }
  rewrite (sum_fin_ext _ _ _ e), (sum_fin_swap (q / 2) (p / 2)), <- sum_fin_plus.
  refine (_ @ sum_fin_const_nat (p / 2) (q / 2)).
  apply sum_fin_ext. intro x. rewrite <- sum_fin_plus.
  refine (_ @ sum_fin_const_nat (q / 2) 1 @ nat_mul_one_r _). apply sum_fin_ext. intro y. apply indicator_le_gt.
Qed.
