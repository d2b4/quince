(** Dyadic rationals [k / 2^n] ([dyadic]) as reals, with the
    numerators doubled by [double] and [double_iter], so that
    [dyadic (2k) (n + 1) = dyadic k n] ([dyadic_double]). Two dyadics
    at one level compare as their numerators ([dyadic_le_nat]);
    [1 / 2^n] falls below every positive real ([half_pow_small]), and
    above any [a ≥ 0] there is a dyadic within [1 / 2^n]
    ([dyadic_above]). [interleave e f] is the sequence
    [e 0, f 0, e 1, f 1, ...], with [e k] at [2k] and [f k] at [2k + 1]
    ([interleave_even], [interleave_odd]). They index the stages of
    Urysohn's lemma (Topology/UrysohnStages).

    Original.

    Contents:
    1. Dyadic rationals
    2. Interleaving two sequences

    Layer: Topology.
    Dependencies: Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Archimedean; Hierarchy Operations, Notations; HoTT
    Basics, Types, Truncations, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Dyadic rationals *)

Fixpoint double (k : nat) : nat
  := match k with 0%nat => 0%nat | S k => S (S (double k)) end.

(** [double_iter j k] is [k * 2^j]. *)
Fixpoint double_iter (j k : nat) : nat
  := match j with 0%nat => k | S j => double (double_iter j k) end.

Definition pow2 (n : nat) : nat := double_iter n 1.

(** [half_pow n] is [1 / 2^n]. *)
Fixpoint half_pow (n : nat) : R
  := match n with 0%nat => 1 | S n => half_pow n / 2 end.

Definition dyadic (k n : nat) : R := INR k * half_pow n.

Example double_three : double 3 = 6%nat := idpath.

Example pow2_three : pow2 3 = 8%nat := idpath.

Example dyadic_three_quarters : dyadic 3 2 = INR 3 * (1 / 2 / 2) := idpath.

Lemma INR_double (k : nat) : INR (double k) = 2 * INR k.
Proof.
  induction k as [| k IH].
  - cbn. ring_paths.
  - change (1 + (1 + INR (double k)) = 2 * (1 + INR k)). rewrite IH. ring_paths.
Qed.

Lemma half_pow_pos (n : nat) : 0 < half_pow n.
Proof. induction n as [| n IH]; [exact Rlt_0_1 | cbn; linarith]. Qed.

Lemma dyadic_double (k n : nat) : dyadic (double k) (S n) = dyadic k n.
Proof.
  unfold dyadic. cbn. rewrite INR_double. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Lemma dyadic_iter (j k n : nat) : dyadic (double_iter j k) (j + n) = dyadic k n.
Proof.
  induction j as [| j IH]; [reflexivity |]. exact (dyadic_double _ _ @ IH).
Qed.

Lemma dyadic_pow2 (n : nat) : dyadic (pow2 n) n = 1.
Proof.
  induction n as [| n IH].
  - unfold dyadic. cbn. ring_paths.
  - exact (dyadic_double _ _ @ IH).
Qed.

Lemma dyadic_S (k n : nat) : dyadic (S k) n = dyadic k n + half_pow n.
Proof. unfold dyadic. cbn. ring_paths. Qed.

Lemma dyadic_nonneg (k n : nat) : 0 ≤ dyadic k n.
Proof. exact (Rmult_le_pos _ _ (INR_nonneg k) (Rlt_le_incl _ _ (half_pow_pos n))). Qed.

(** At one level the order of the dyadics is that of their numerators. *)
Lemma dyadic_le_nat (k k' n : nat) (h : dyadic k n ≤ dyadic k' n) : (k <= k')%nat.
Proof.
  destruct (leq_dichotomy k k') as [l | g]; [exact l |].
  pose proof (Rmult_lt_compat_r _ _ _ (half_pow_pos n) (INR_lt _ _ g)).
  unfold dyadic in h. linarith.
Qed.

(** [half_pow n] is at most [1 / (n + 1)]. *)
Lemma half_pow_INR (n : nat) : ((half_pow n * INR (S n) ≤ 1) * (half_pow n ≤ 1))%type.
Proof.
  induction n as [| n [IH1 IH2]].
  - cbn. split; [assert (e : 1 * (1 + 0) = 1) by ring_paths; rewrite e |]; exact (Rle_refl _).
  - assert (e : half_pow (S n) * INR (S (S n)) = (half_pow n + half_pow n * INR (S n)) / 2)
      by (cbn; field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    rewrite e. cbn. split; linarith.
Qed.

Lemma half_pow_small (e : R) (he : 0 < e) : merely {n : nat & half_pow n < e}.
Proof.
  pose proof (archimedes (/ e)) as h. strip_truncations. destruct h as [N hN].
  refine (tr (N; _)). pose proof (half_pow_pos N) as p. pose proof (fst (half_pow_INR N)) as b.
  assert (l : half_pow N * / e < half_pow N * INR (S N))
    by (apply Rmult_lt_compat_l; [exact p | cbn; linarith]).
  pose proof (Rmult_lt_compat_r _ _ _ he (Rlt_le_trans _ _ _ l b)) as c.
  assert (r : half_pow N * / e * e = half_pow N)
    by (field_paths; exact (Rlt_Req_neq' _ he)).
  rewrite r in c. linarith.
Qed.

(** The least numerator above [a] at level [n], found below a numerator above it. *)
Lemma dyadic_search (a : R) (ha : 0 ≤ a) (n M : nat) (hM : a < dyadic M n)
  : {k : nat & (dyadic k n ≤ a) * (a < dyadic (S k) n)}%type.
Proof.
  induction M as [| M IH].
  - assert (z : dyadic 0 n = 0) by (unfold dyadic; cbn; ring_paths). rewrite z in hM.
    elim (Rlt_not_le _ _ hM ha).
  - destruct (Rle_lt_dec (dyadic M n) a) as [le | lt]; [exact (M; (le, hM)) | exact (IH lt)].
Qed.

(** A dyadic at level [n] above [a] by at most [1 / 2^n]. *)
Lemma dyadic_above (a : R) (ha : 0 ≤ a) (n : nat)
  : merely {k : nat & (a < dyadic k n) * (dyadic k n ≤ a + half_pow n)}%type.
Proof.
  pose proof (archimedes (a * INR (pow2 n))) as h. strip_truncations. destruct h as [M hM].
  assert (hM' : a < dyadic M n).
  { pose proof (Rmult_lt_compat_r _ _ _ (half_pow_pos n) hM) as c.
    assert (r : a * INR (pow2 n) * half_pow n = a * dyadic (pow2 n) n)
      by (unfold dyadic; ring_paths).
    rewrite r, dyadic_pow2 in c. unfold dyadic. linarith. }
  destruct (dyadic_search a ha n M hM') as [k [le lt]].
  refine (tr (S k; (lt, _))). rewrite dyadic_S. linarith.
Qed.

(** * 2. Interleaving two sequences *)

(** [interleave e f] is [e 0, f 0, e 1, f 1, ...]. *)
Fixpoint interleave {Y : Type} (e f : nat -> Y) (j : nat) : Y
  := match j with
     | 0%nat => e 0%nat
     | S 0%nat => f 0%nat
     | S (S j) => interleave (fun k => e (S k)) (fun k => f (S k)) j
     end.

Example interleave_three : interleave idmap (fun k => (10 + k)%nat) 3 = 11%nat := idpath.

Lemma interleave_even {Y : Type} (e f : nat -> Y) (k : nat) : interleave e f (double k) = e k.
Proof. revert e f. induction k as [| k IH]; intros e f; [reflexivity | exact (IH _ _)]. Qed.

Lemma interleave_odd {Y : Type} (e f : nat -> Y) (k : nat)
  : interleave e f (S (double k)) = f k.
Proof. revert e f. induction k as [| k IH]; intros e f; [reflexivity | exact (IH _ _)]. Qed.

Lemma nat_parity (j : nat) : {k : nat & j = double k} + {k : nat & j = S (double k)}.
Proof.
  induction j as [| j [[k p] | [k p]]].
  - exact (inl (0%nat; idpath)).
  - exact (inr (k; ap S p)).
  - exact (inl (S k; ap S p)).
Qed.

Lemma double_leq (a b : nat) (l : (a <= b)%nat) : (double a <= double b)%nat.
Proof.
  induction l as [| b l IH]; [exact (leq_refl _) | exact (leq_succ_r (leq_succ_r IH))].
Qed.

Lemma double_lt_inv (a b : nat) (l : (double a < double b)%nat) : (a < b)%nat.
Proof.
  destruct (leq_dichotomy (S a) b) as [l' | g]; [exact l' |].
  elim (lt_irrefl _ (lt_leq_lt_trans (double_leq _ _ (leq_pred' g)) l)).
Qed.

Lemma double_lt_odd_inv (a b : nat) (l : (double a < S (double b))%nat) : (a <= b)%nat.
Proof.
  destruct (leq_dichotomy a b) as [l' | g]; [exact l' |].
  pose proof (double_leq _ _ g) as d. cbn in d.
  elim (lt_irrefl _ (leq_trans (leq_succ_l d) (leq_pred' l))).
Qed.
