(** Dyadic rationals [k / 2^n] ([dyadic]) as reals, with the
    numerators doubled by Combinatorics/NatDouble's [nat_double] and by
    [double_iter], so that [dyadic (2k) (n + 1) = dyadic k n]
    ([dyadic_double]), and [dyadic (2^n) n = 1] ([dyadic_pow2]). Two dyadics
    at one level compare as their numerators ([dyadic_le_nat]);
    [1 / 2^n] is Analysis/HalfPow's [half_pow], and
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
    Dependencies: Analysis HalfPow; Numbers Linarith; Combinatorics
    NatDouble; Reals Axioms,
    Derived, Ring, Order, Inequalities, Archimedean; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import NatDouble.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Analysis Require Import HalfPow.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Dyadic rationals *)

(** [double_iter j k] is [k * 2^j]. *)
Fixpoint double_iter (j k : nat) : nat
  := match j with 0%nat => k | S j => nat_double (double_iter j k) end.

Definition dyadic (k n : nat) : R := INR k * half_pow n.

Example double_iter_three : double_iter 3 5 = 40%nat := idpath.

Example dyadic_three_quarters : dyadic 3 2 = INR 3 * (1 / 2 / 2) := idpath.

Lemma INR_double (k : nat) : INR (nat_double k) = 2 * INR k.
Proof.
  induction k as [| k IH].
  - cbn. ring_paths.
  - change (1 + (1 + INR (nat_double k)) = 2 * (1 + INR k)). rewrite IH. ring_paths.
Qed.

Lemma dyadic_double (k n : nat) : dyadic (nat_double k) (S n) = dyadic k n.
Proof.
  unfold dyadic. cbn. rewrite INR_double. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Lemma dyadic_iter (j k n : nat) : dyadic (double_iter j k) (j + n) = dyadic k n.
Proof.
  induction j as [| j IH]; [reflexivity |]. exact (dyadic_double _ _ @ IH).
Qed.

Lemma dyadic_pow2 (n : nat) : dyadic (nat_pow 2 n) n = 1.
Proof.
  induction n as [| n IH].
  - unfold dyadic. cbn. ring_paths.
  - exact (ap (fun k => dyadic k (S n)) (nat_pow_two_succ n) @ dyadic_double _ _ @ IH).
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
  pose proof (archimedes (a * INR (nat_pow 2 n))) as h. strip_truncations. destruct h as [M hM].
  assert (hM' : a < dyadic M n).
  { pose proof (Rmult_lt_compat_r _ _ _ (half_pow_pos n) hM) as c.
    assert (r : a * INR (nat_pow 2 n) * half_pow n = a * dyadic (nat_pow 2 n) n)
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

Lemma interleave_even {Y : Type} (e f : nat -> Y) (k : nat) : interleave e f (nat_double k) = e k.
Proof. revert e f. induction k as [| k IH]; intros e f; [reflexivity | exact (IH _ _)]. Qed.

Lemma interleave_odd {Y : Type} (e f : nat -> Y) (k : nat)
  : interleave e f (S (nat_double k)) = f k.
Proof. revert e f. induction k as [| k IH]; intros e f; [reflexivity | exact (IH _ _)]. Qed.
