(** The halving sequence [1 / 2^n] ([half_pow]), each term half the one
    before, and its multiples [eps / 2^(k + 1)] ([halves]). [1 / 2^n] is
    positive, at most [1 / (n + 1)] ([half_pow_INR]), falls below every
    positive real ([half_pow_small]) and is [/ pow 2 n]
    ([half_pow_inv]). The terms [1 / 2^(k + 1)] for [k < n] sum to
    [1 - 1 / 2^n] ([half_pow_sum]), so [eps / 2 + eps / 4 + ...] stays
    below [eps] ([sum_halves_le]): the tolerances of an [eps / 2^k]
    argument. Topology/Dyadic, Measure/LebesgueOuter and
    Measure/SigmaFiniteWeight use it.

    Original; moved from Topology/Dyadic ([half_pow]) and
    Measure/LebesgueOuter ([halves]) on 2026-10-29, where
    Measure/SigmaFiniteWeight had a third copy.

    Contents:
    1. The halving sequence
    2. Partial sums
    3. Halving a tolerance
    4. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The halving sequence *)

(** [half_pow n] is [1 / 2^n]. *)
Fixpoint half_pow `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R
  := match n with 0%nat => 1 | S n => half_pow n / 2 end.

Lemma half_pow_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < half_pow n.
Proof. induction n as [| n IH]; [exact Rlt_0_1 | cbn; linarith]. Qed.

(** [half_pow n] is at most [1 / (n + 1)]. *)
Lemma half_pow_INR `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : ((half_pow n * INR (S n) ≤ 1) * (half_pow n ≤ 1))%type.
Proof.
  induction n as [| n [IH1 IH2]].
  - cbn. split; [assert (e : 1 * (1 + 0) = 1) by cring_paths; rewrite e |]; exact (Rle_refl _).
  - assert (e : half_pow (S n) * INR (S (S n)) = (half_pow n + half_pow n * INR (S n)) / 2)
      by (cbn; cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    rewrite e. cbn. split; linarith.
Qed.

Lemma half_pow_small `{lem : ExcludedMiddle} `{ua : Univalence}
  (e : R) (he : 0 < e) : merely {n : nat & half_pow n < e}.
Proof.
  pose proof (archimedes (/ e)) as h. strip_truncations. destruct h as [N hN].
  refine (tr (N; _)). pose proof (half_pow_pos N) as p. pose proof (fst (half_pow_INR N)) as b.
  assert (l : half_pow N * / e < half_pow N * INR (S N))
    by (apply Rmult_lt_compat_l; [exact p | cbn; linarith]).
  pose proof (Rmult_lt_compat_r _ _ _ he (Rlt_le_trans _ _ _ l b)) as c.
  assert (r : half_pow N * / e * e = half_pow N)
    by (cfield_paths; exact (Rlt_neq _ he)).
  rewrite r in c. linarith.
Qed.

(** Two halves make the term before. *)
Lemma half_pow_halves `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : half_pow (S n) + half_pow (S n) = half_pow n.
Proof. exact (Rhalf_sum (half_pow n)). Qed.

Lemma half_pow_inv `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : half_pow n = / pow 2 n.
Proof.
  induction n as [| n IH].
  - rewrite pow_0. change (1 = / 1). cfield_paths.
  - change (half_pow n / 2 = / pow 2 (S n)). rewrite IH, pow_S.
    assert (p' : 0 < pow 2 n) by (apply pow_lt; linarith).
    cfield_paths. split; [exact (Rlt_neq _ p') | exact (Rlt_neq _ Rlt_0_2)].
Qed.

(** * 2. Partial sums *)

Lemma half_pow_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : sum_range (fun k => half_pow (S k)) n + half_pow n = 1.
Proof.
  induction n as [| n IH]; [cbn; cring_paths |].
  refine (_ @ IH). rewrite <- (half_pow_halves n).
  change (sum_range (fun k => half_pow (S k)) n + half_pow (S n) + half_pow (S n)
          = sum_range (fun k => half_pow (S k)) n + (half_pow (S n) + half_pow (S n))).
  cring_paths.
Qed.

Lemma half_pow_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : sum_range (fun k => half_pow (S k)) n ≤ 1.
Proof. pose proof (half_pow_sum n). pose proof (half_pow_pos n). linarith. Qed.

(** * 3. Halving a tolerance *)

(** [eps / 2], [eps / 4], [eps / 8], ... *)
Definition halves `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps : R) (k : nat) : R := eps * half_pow (S k).

Lemma halves_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps : R) (pe : 0 < eps) (k : nat) : 0 < halves eps k.
Proof. exact (Rmult_lt_0_compat _ _ pe (half_pow_pos (S k))). Qed.

Lemma sum_halves `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) (n : nat)
  : sum_range (halves eps) n + (halves eps n + halves eps n) = eps.
Proof.
  unfold halves. rewrite <- (sum_range_mult_l eps (fun k => half_pow (S k)) n).
  refine (_ @ ap (fun s => eps * s) (half_pow_sum n) @ _); [| cring_paths].
  rewrite <- (half_pow_halves n). cring_paths.
Qed.

Lemma sum_halves_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps : R) (pe : 0 < eps) (n : nat) : sum_range (halves eps) n ≤ eps.
Proof.
  pose proof (sum_halves eps n). pose proof (halves_pos eps pe n). linarith.
Qed.

(** * 4. Examples *)

Example half_pow_two `{lem : ExcludedMiddle} `{ua : Univalence} : half_pow 2 = 1 / 2 / 2 := idpath.

Example halves_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps : R) : halves eps 1 = eps * (1 / 2 / 2) := idpath.
