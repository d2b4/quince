(** Base-[b] digit counts. For a natural [b ≥ 2], [digits b n] counts
    the base-[b] digits of [n]: [0] for [n = 0], and one more than for
    [n / b] otherwise, with [b^(L-1) ≤ n < b^L] for [L = digits b n]
    and [n ≥ 1]. Fewer digits means a smaller number, and [b^j ≤ n]
    gives more than [j] digits. Complexity/DivideConquer unfolds a
    divide-and-conquer recurrence along these counts.

    Original; moved unchanged from Complexity/DivideConquer on
    2026-10-31 (the fix of S18-7).

    Contents:
    1. Base-[b] digits

    Layer: Combinatorics.
    Dependencies: Combinatorics NatDivMod, NatDivModLaws; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivMod NatDivModLaws.

(** * 1. Base-[b] digits *)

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

(** [n < b^L] for [L = digits b n]. *)
Lemma digits_lt_pow (b : nat) (hb : (2 <= b)%nat) (n : nat) : (n < nat_pow b (digits b n))%nat.
Proof.
  destruct n as [| m]; [exact _ |].
  exact (snd (digits_pow_bounds b hb m)).
Qed.

(** Fewer digits means a smaller number. *)
Lemma digits_lt (b : nat) (hb : (2 <= b)%nat) (N n : nat) (h : (digits b N < digits b n)%nat)
  : (N < n)%nat.
Proof.
  destruct n as [| m]; [contradiction (not_lt_zero_r _ h) |].
  rewrite (digits_div b hb m) in h.
  destruct b as [| b']; [contradiction (not_lt_zero_r 1 hb) |].
  refine (lt_lt_leq_trans (digits_lt_pow _ hb N) (leq_trans (nat_pow_l_monotone b' (leq_pred' h)) _)).
  exact (fst (digits_pow_bounds _ hb m)).
Qed.

(** [b^j ≤ n] gives more than [j] digits. *)
Lemma digits_pow_lt (b : nat) (hb : (2 <= b)%nat) (j n : nat) (h : (nat_pow b j <= n)%nat)
  : (j < digits b n)%nat.
Proof.
  destruct (leq_dichotomy (S j) (digits b n)) as [l | l]; [exact l |].
  destruct b as [| b']; [contradiction (not_lt_zero_r 1 hb) |].
  pose proof (lt_lt_leq_trans (digits_lt_pow _ hb n)
                (leq_trans (nat_pow_l_monotone b' (leq_pred' l)) h)) as c.
  contradiction (lt_irrefl _ c).
Qed.
