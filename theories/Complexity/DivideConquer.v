(** Divide-and-conquer recurrences, unfolded. For a natural [b ≥ 2],
    [digits b n] counts the base-[b] digits of [n]: [0] for [n = 0], and
    one more than for [n / b] otherwise, with [b^(L-1) ≤ n < b^L] for
    [L = digits b n] and [n ≥ 1]. A recurrence [T (S n) = a T (S n / b)
    + g (S n)], with the floor of the kernel's division, unfolds into
    [T n = a^L T 0 + Σ_{j<L} a^j g (n / b^j)], since [(n / b) / b^j = n
    / b^(j+1)]. The first term is [Θ(n^e)] for the critical exponent [e
    = ln a / ln b] and [a > 0]: [a^L = exp (L ln a)], and [L] is within
    [1] of [ln n / ln b], so [a^L / n^e] lies between [exp (-|ln a|)]
    and [exp |ln a|].

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 22.4.4, Theorem
    22.4.2 (the Master Theorem, for [T(n) = a T(n/b) + g(n)]), page 1015,
    read in the rendered page, whose first paragraph says that floors
    in the size of a subproblem do not change the asymptotic solution.
    This file holds the unfolding and the size of its first term, on
    which the three cases of the theorem rest. Statements only; the
    proofs are written here.

    Contents:
    1. Base-[b] digits
    2. The unfolding
    3. The first term

    Layer: Complexity.
    Dependencies: Complexity Asymptotic; Analysis Exp, Ln, Rpower,
    RealPower, SquareSums, ExpPolyDecay; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Archimedean,
    Pow; Hierarchy Operations, Notations, RangeSum; Combinatorics
    NatDivMod, NatDivModLaws, NatDivModCancel; HoTT Basics, Types,
    Truncations, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivMod NatDivModLaws NatDivModCancel.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle
  Archimedean Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower RealPower SquareSums ExpPolyDecay.
From Quince.Complexity Require Import Asymptotic.

Local Open Scope hierarchy_scope.

(** * 1. Base-[b] digits *)

(** [n / b < n] for [n ≥ 1] and [b ≥ 2]. *)
Lemma nat_div_lt_self (b n : nat) (hb : (2 <= b)%nat) (hn : (0 < n)%nat) : (n / b < n)%nat.
Proof.
  destruct (leq_dichotomy n (n / b)) as [l | l]; [| exact l].
  pose proof (leq_trans (nat_mul_monotone hb l) (nat_leq_mul_div_l b n)) as h.
  (* [2 n ≤ n] with [n ≥ 1]. *)
  cbn in h. rewrite nat_add_zero_r in h.
  pose proof (nat_add_l_strictly_monotone n hn) as h2. rewrite nat_add_zero_r in h2.
  contradiction (lt_irrefl _ (lt_leq_lt_trans h h2)).
Qed.

(** The digit count with [fuel] steps of division; [n] steps suffice. *)
Fixpoint digits_fuel (b fuel n : nat) : nat
  := match fuel with
     | O => O
     | S k => match n with
              | O => O
              | S _ => S (digits_fuel b k (n / b))
              end
     end.

(** The number of base-[b] digits of [n]. *)
Definition digits (b n : nat) : nat := digits_fuel b n n.

(** [5] is [101] in base [2] and [99] has two decimal digits. *)
Example digits_2_5 : digits 2 5 = 3%nat := idpath.
Example digits_10_99 : digits 10 99 = 2%nat := idpath.

(** Any fuel at least [n] gives the same count. *)
Lemma digits_fuel_enough (b : nat) (hb : (2 <= b)%nat) (fuel1 fuel2 n : nat)
  (h1 : (n <= fuel1)%nat) (h2 : (n <= fuel2)%nat)
  : digits_fuel b fuel1 n = digits_fuel b fuel2 n.
Proof.
  revert fuel2 n h1 h2. induction fuel1 as [| k1 IH]; intros fuel2 n h1 h2;
    destruct n as [| m]; try (destruct fuel2; reflexivity).
  - contradiction (not_lt_zero_r _ h1).
  - destruct fuel2 as [| k2]; [contradiction (not_lt_zero_r _ h2) |]. cbn.
    pose proof (nat_div_lt_self b m.+1 hb _) as l.
    exact (ap S (IH k2 _ (leq_trans (leq_pred' l) (leq_pred' h1))
                   (leq_trans (leq_pred' l) (leq_pred' h2)))).
Qed.

(** [digits b (n + 1) = digits b ((n + 1) / b) + 1]. *)
Lemma digits_div (b : nat) (hb : (2 <= b)%nat) (n : nat)
  : digits b n.+1 = S (digits b (n.+1 / b)).
Proof.
  unfold digits. cbn.
  pose proof (nat_div_lt_self b n.+1 hb _) as l.
  exact (ap S (digits_fuel_enough b hb _ _ _ (leq_pred' l) (leq_refl _))).
Qed.

(** [b^(L-1) ≤ n < b^L] for [n ≥ 1] and [L = digits b n]. *)
Lemma digits_pow_bounds (b : nat) (hb : (2 <= b)%nat) (n : nat)
  : (nat_pow b (digits b (n.+1 / b)) <= n.+1)%nat * (n.+1 < nat_pow b (digits b n.+1))%nat.
Proof.
  revert n. refine (nat_ind_strong (fun n => _) _). intros n IH.
  rewrite (digits_div b hb n).
  pose proof (nat_div_mod_spec n.+1 b) as e.
  pose proof (nat_mod_lt_r n.+1 b (leq_trans _ hb)) as r.
  pose proof (nat_div_lt_self b n.+1 hb _) as l.
  set (k := (n.+1 / b)%nat) in *. assert (q : (n.+1 / b)%nat = k) by reflexivity. clearbody k.
  destruct k as [| m].
  - split; cbn.
    + exact (leq_succ (leq_zero_l n)).
    + rewrite nat_mul_zero_r in e. cbn in e. rewrite nat_mul_one_r, e. exact r.
  - destruct (IH m (leq_pred' l)) as [lo hi].
    split.
    + rewrite (digits_div b hb m).
      change (b * nat_pow b (digits b (m.+1 / b)) <= n.+1)%nat.
      refine (leq_trans (nat_mul_l_monotone b lo) _).
      rewrite <- q. exact (nat_leq_mul_div_l b n.+1).
    + change (n.+1 < b * nat_pow b (digits b m.+1))%nat.
      rewrite e.
      refine (lt_lt_leq_trans _ (nat_mul_l_monotone b hi)).
      rewrite (nat_mul_succ_r b m.+1).
      exact (nat_add_l_strictly_monotone _ r).
Qed.

(** * 2. The unfolding *)

(** [INR] turns powers in [nat] into powers in [R]. *)
Lemma INR_nat_pow (b k : nat) : INR (nat_pow b k) = pow (INR b) k.
Proof.
  induction k as [| k IH].
  - cbn. ring_paths.
  - change (INR (b * nat_pow b k) = INR b * pow (INR b) k).
    rewrite INR_mul_nat, IH. reflexivity.
Qed.

(** [T n = a^L T 0 + Σ_{j<L} a^j g (n / b^j)] with [L = digits b n]. *)
Lemma master_unfold (a : R) (b : nat) (hb : (2 <= b)%nat) (g T : nat -> R)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n)) (n : nat)
  : T n = pow a (digits b n) * T 0%nat
          + sum_range (fun j => pow a j * g (n / nat_pow b j)%nat) (digits b n).
Proof.
  revert n. refine (nat_ind_strong (fun n => _) _). intros n IH.
  destruct n as [| n].
  - cbn. ring_paths.
  - pose proof (nat_div_lt_self b n.+1 hb _) as l.
    rewrite hT, (IH _ l), (digits_div b hb n), sum_range_shift, pow_S.
    assert (e : sum_range (fun j => pow a j.+1 * g (n.+1 / nat_pow b j.+1)%nat)
                  (digits b (n.+1 / b))
                = a * sum_range (fun j => pow a j * g (n.+1 / b / nat_pow b j)%nat)
                        (digits b (n.+1 / b))).
    { rewrite sum_range_mult_l.
      refine (fold_range_ext _ _ _ _ _ (fun j _ => _)).
      rewrite (pow_S a j), (nat_div_div_l n.+1 b (nat_pow b j)). exact (Rmult_assoc _ _ _)^. }
    rewrite e. change (nat_pow b 0) with 1%nat. rewrite nat_div_one_r, pow_0. ring_paths.
Qed.

(** * 3. The first term *)

(** The critical exponent [log_b a = ln a / ln b]. *)
Definition crit_exp (a : R) (b : nat) : R := ln a / ln (INR b).

(** One subproblem of each size gives exponent [0]. *)
Example crit_exp_one (b : nat) : crit_exp 1 b = 0.
Proof. unfold crit_exp. rewrite ln_1. ring_paths. Qed.

(** [a^L = n^e exp (s ln a)] for some [s] in [[0, 1]], for [n ≥ 1]. *)
Lemma pow_digits_exp (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (n : nat)
  : {s : R & prod (prod (0 ≤ s) (s ≤ 1))
                   (pow a (digits b (S n)) = power (INR (S n)) (crit_exp a b) * exp (s * ln a))}.
Proof.
  destruct (digits_pow_bounds b hb n) as [lo hi].
  rewrite (digits_div b hb n) in hi |- *.
  set (L := digits b (n.+1 / b)) in *.
  assert (hb1 : 1 < INR b).
  { pose proof (INR_le _ _ hb) as h. assert (e2 : INR 2 = 1 + 1) by (cbn; ring_paths).
    rewrite e2 in h. linarith. }
  assert (hlb : 0 < ln (INR b)) by (rewrite <- ln_1; exact (ln_increasing _ _ Rlt_0_1 hb1)).
  assert (hx : 0 < INR n.+1) by exact (INR_S_pos n).
  assert (hB : 0 < INR b) by linarith.
  pose proof (INR_le _ _ lo) as h1. rewrite INR_nat_pow in h1.
  pose proof (INR_lt _ _ hi) as h2. rewrite INR_nat_pow in h2.
  pose proof (ln_le _ _ (pow_lt _ L hB) h1) as h3. rewrite (ln_pow _ _ hB) in h3.
  pose proof (ln_le _ _ hx (Rlt_le_incl _ _ h2)) as h4. rewrite (ln_pow _ _ hB) in h4.
  (* [t = ln n / ln b] lies in [[L, L + 1]]. *)
  set (t := ln (INR n.+1) / ln (INR b)).
  assert (et : t * ln (INR b) = ln (INR n.+1)).
  { unfold t. field_paths. exact (Rlt_Req_neq' _ hlb). }
  rewrite <- et in h3, h4.
  pose proof (Rmult_le_reg_r _ _ _ hlb h3) as h5.
  pose proof (Rmult_le_reg_r _ _ _ hlb h4) as h6.
  assert (eL : INR L.+1 = INR L + 1).
  { change (INR (1 + L)%nat = INR L + 1). rewrite INR_add. cbn. ring_paths. }
  refine (INR L.+1 - t; ((_, _), _)).
  - linarith.
  - linarith.
  - rewrite (power_pos_base _ _ hx). unfold Rpower, crit_exp.
    refine ((ap (fun y => pow y L.+1) (exp_ln a ha))^ @ (exp_nat_mult _ _)^
            @ ap exp _ @ exp_plus _ _).
    rewrite <- et. unfold t. field_paths. exact (Rlt_Req_neq' _ hlb).
Qed.

(** [a^L = Θ(n^e)] for [a > 0], with constant [exp |ln a|] both ways. *)
Lemma pow_digits_theta (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat)
  : big_theta (fun n => pow a (digits b n)) (fun n => power (INR n) (crit_exp a b)).
Proof.
  assert (hs : forall s, 0 ≤ s -> s ≤ 1
                 -> prod (s * ln a ≤ Rabs (ln a)) (0 ≤ Rabs (ln a) + s * ln a)).
  { intros s h0 h1.
    assert (e : Rabs (s * ln a) = s * Rabs (ln a)) by (rewrite Rabs_mult, (Rabs_pos_eq _ h0); reflexivity).
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (ln a)) h1) as h2. rewrite Rmult_1_l in h2.
    pose proof (Rle_abs (s * ln a)) as h3. pose proof (Rle_abs (- (s * ln a))) as h4.
    rewrite Rabs_Ropp in h4.
    split; linarith. }
  split.
  - refine (big_o_intro _ _ (exp (Rabs (ln a))) 1 (fun n hn => _)).
    destruct n as [| m]; [contradiction (not_lt_zero_r _ hn) |].
    destruct (pow_digits_exp a ha b hb m) as [s [[h0 h1] e]].
    rewrite (Rabs_pos_eq _ (pow_le _ _ (Rlt_le_incl _ _ ha))), (Rabs_pos_eq _ (power_nonneg _ _)), e.
    rewrite (Rmult_comm (exp _)).
    exact (Rmult_le_compat_l _ _ _ (power_nonneg _ _) (exp_le _ _ (fst (hs s h0 h1)))).
  - refine (big_o_intro _ _ (exp (Rabs (ln a))) 1 (fun n hn => _)).
    destruct n as [| m]; [contradiction (not_lt_zero_r _ hn) |].
    destruct (pow_digits_exp a ha b hb m) as [s [[h0 h1] e]].
    rewrite (Rabs_pos_eq _ (pow_le _ _ (Rlt_le_incl _ _ ha))), (Rabs_pos_eq _ (power_nonneg _ _)), e.
    pose proof (exp_ineq1_le (Rabs (ln a) + s * ln a)) as h2. rewrite exp_plus in h2.
    assert (h3 : 1 ≤ exp (Rabs (ln a)) * exp (s * ln a)) by (pose proof (snd (hs s h0 h1)); linarith).
    pose proof (Rmult_le_compat_l _ _ _ (power_nonneg (INR m.+1) (crit_exp a b)) h3) as h4.
    rewrite Rmult_1_r in h4. refine (Rle_trans _ _ _ h4 (Rle_of_eq _ _ _)). ring_paths.
Qed.
