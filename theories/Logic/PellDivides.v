(** Divisibility of the Pell sequences. For [a ≥ 1], [x_n] and [y_n]
    are coprime ([pell_xy_coprime]), [x_n² ≡ 1 (mod y_m)] whenever
    [y_m ∣ y_n] ([pell_x_sq_cong]), [y_n ∣ y_{nk}] ([pell_y_mul_dvd]),
    and [y_m ∣ y_n] exactly when [m ∣ n] ([pell_y_dvd_iff]). Modulo
    [a − 1], [x_n ≡ 1] and [y_n ≡ n] ([pell_cong_pred]); modulo [2],
    [y_n ≡ n] ([pell_y_cong_two]).

    Original, following the statements of Mathlib's [xy_coprime],
    [y_mul_dvd], [y_dvd_iff], [yn_modEq_a_sub_one] and [yn_modEq_two]
    in [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at
    commit 56a005855ea1). Mathlib's [y_dvd_iff] cancels [x] through
    coprimality; here [x_{qm}² = d·y_{qm}² + 1] makes [x_{qm}] a unit
    modulo [y_m] directly ([nat_cong_unit_divides]), and congruences
    are [Combinatorics/NatCongruence]'s additive [nat_cong].

    Contents:
    1. Coprimality and units
    2. Divisibility of [y]
    3. Congruences modulo [a − 1] and [2]

    Layer: Logic.
    Dependencies: Logic Pell; Combinatorics NatCongruence, NatDivides,
    NatDivMod, NatGcd, NatNormalize; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatDivMod NatGcd NatNormalize
  NatCongruence.
From Quince.Logic Require Import Pell.

Local Open Scope nat_scope.

(** * 1. Coprimality and units *)

Theorem pell_xy_coprime (a n : nat) (ha : 0 < a)
  : nat_gcd (pell_x a n) (pell_y a n) = 1.
Proof.
  destruct (nat_divides_l_gcd (pell_x a n) (pell_y a n)) as [gx gy].
  apply (fun h => nat_divides_antisym _ _ h (nat_divides_one_l _)).
  apply (nat_divides_add_r _ (pell_d a * pell_y a n * pell_y a n));
    [exact (nat_divides_mul_l _ (nat_divides_mul_r _ gy)) |].
  rewrite <- (pell_eq a n ha). exact (nat_divides_mul_l _ gx).
Qed.

(** [x_n² ≡ 1] modulo every divisor of [y_n]. *)
Theorem pell_x_sq_cong (a n k : nat) (ha : 0 < a)
  : (k | pell_y a n) -> nat_cong k (pell_x a n * pell_x a n) 1.
Proof.
  intros [c e]. rewrite (pell_eq a n ha), <- e.
  rewrite (nat_add_comm _ 1).
  assert (E : pell_d a * (c * k) * (c * k) = k * (pell_d a * c * c * k)) by nat_norm.
  rewrite E. exact (nat_cong_add_mul k 1 _).
Qed.

(** * 2. Divisibility of [y] *)

Theorem pell_y_mul_dvd (a n k : nat) : (pell_y a n | pell_y a (n * k)).
Proof.
  induction k as [|k IH].
  - rewrite nat_mul_zero_r. exact (nat_divides_zero_r _).
  - rewrite nat_mul_succ_r, (snd (pell_add a (n * k) n)).
    apply nat_divides_add; [exact _ | exact (nat_divides_mul_l _ IH)].
Qed.

Lemma pell_y_zero_iff (a n : nat) (ha : 0 < a) : pell_y a n = 0 -> n = 0.
Proof.
  destruct n as [|n]; [exact (fun _ => idpath) |].
  intro e. destruct (not_lt_zero_r _
    (transport (fun t => 0 < t) e (pell_y_strict a 0 (S n) ha (leq_succ (leq_zero_l n))))).
Qed.

Theorem pell_y_dvd_iff (a m n : nat) (ha : 0 < a)
  : (pell_y a m | pell_y a n) <-> (m | n).
Proof.
  split.
  - intro dv. destruct m as [|m].
    + destruct dv as [c e]. rewrite nat_mul_zero_r in e.
      rewrite (pell_y_zero_iff a n ha e^). exact (nat_divides_zero_r 0).
    + set (q := n / S m). set (r := n mod S m).
      assert (hn : n = S m * q + r) by exact (nat_div_mod_spec n (S m)).
      assert (dq := pell_y_mul_dvd a (S m) q).
      assert (dr : (pell_y a (S m) | pell_y a r)).
      { apply (@nat_cong_unit_divides _ (pell_x a (S m * q))).
        - exact (pell_x_sq_cong a _ _ ha dq).
        - apply (nat_divides_add_l _ _ (pell_y a (S m * q) * pell_x a r));
            [exact (nat_divides_mul_l _ dq) |].
          rewrite <- (snd (pell_add a (S m * q) r)), <- hn. exact dv. }
      assert (lr : r < S m) by exact (nat_mod_lt_r n (S m) _).
      assert (er : r = 0).
      { apply (pell_y_zero_iff a r ha).
        assert (lt := pell_y_strict a r (S m) ha lr).
        revert dr lt. generalize (pell_y a r). intros t dr lt.
        destruct t as [|t]; [reflexivity |].
        destruct (lt_irrefl _ (lt_leq_lt_trans
          (leq_divides _ _ (leq_succ (leq_zero_l t)) dr) lt)). }
      exists q. rewrite hn, er, nat_add_zero_r. exact (nat_mul_comm q (S m)).
  - intros [c e]. destruct e. rewrite nat_mul_comm. exact (pell_y_mul_dvd a m c).
Qed.

(** * 3. Congruences modulo [a − 1] and [2] *)

Theorem pell_cong_pred (a n : nat) (ha : 0 < a)
  : prod (nat_cong (a - 1) (pell_x a n) 1) (nat_cong (a - 1) (pell_y a n) n).
Proof.
  destruct a as [|b]; [destruct (not_lt_zero_r _ ha) |].
  rewrite (nat_sub_zero_r b : S b - 1 = b).
  induction n as [|n [IHx IHy]]; [exact (nat_cong_refl b 1, nat_cong_refl b 0) |].
  rewrite pell_x_succ, pell_y_succ, pell_d_succ. split.
  - refine (nat_cong_trans _ IHx).
    assert (E : pell_x (S b) n * S b + (b + b * S b) * pell_y (S b) n
      = pell_x (S b) n + b * (pell_x (S b) n + (b + 2) * pell_y (S b) n)) by nat_norm.
    rewrite E. exact (nat_cong_add_mul b _ _).
  - refine (nat_cong_trans (v := pell_x (S b) n + pell_y (S b) n) _ (nat_cong_add IHx IHy)).
    assert (E : pell_x (S b) n + pell_y (S b) n * S b
      = pell_x (S b) n + pell_y (S b) n + b * pell_y (S b) n) by nat_norm.
    rewrite E. exact (nat_cong_add_mul b _ _).
Qed.

Theorem pell_y_cong_two (a n : nat) (ha : 0 < a) : nat_cong 2 (pell_y a n) n.
Proof.
  revert n. apply nat_ind_strong. intros n IH.
  destruct n as [|[|n]].
  - exact (nat_cong_refl 2 0).
  - exact (nat_cong_refl 2 1).
  - assert (E0 : n + 2 * 1 = S (S n)) by nat_norm.
    refine (transport (nat_cong 2 (pell_y a (S (S n)))) E0 _).
    refine (nat_cong_trans _ (nat_cong_trans (IH n _) (nat_cong_sym (nat_cong_add_mul 2 n 1)))).
    apply (@nat_cong_add_cancel _ _ _ (pell_y a n)).
    rewrite (pell_y_rec a n ha).
    assert (E : 2 * a * pell_y a (S n) = 2 * (a * pell_y a (S n))) by nat_norm.
    assert (E' : pell_y a n + pell_y a n = 2 * pell_y a n) by nat_norm.
    rewrite E, E'. exists (pell_y a n), (a * pell_y a (S n)). nat_norm.
Qed.
