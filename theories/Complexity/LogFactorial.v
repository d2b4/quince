(** [ln n!] is in [Θ(n ln n)], so the [log₂ n!] comparisons that
    sorting needs ([Complexity/SortingBound]) are [Θ(n log n)]. The
    bounds are elementary: [n! ≤ nⁿ ≤ (n!)⁴] over the naturals, so
    [ln n! ≤ n ln n ≤ 4 ln n!] for [n ≥ 1].

    Original, following Morin, *Open Data Structures (in Java)*,
    edition 0.1G, section 11.1.4, p. 235, where [log(n!) = n log n -
    O(n)] is left as Exercise 11.11 (p. 245); the error term [O(n)] is
    not proved here, only the weaker [Θ]. The proof is
    original and needs no Stirling bound (those in
    [Analysis/StirlingSequence] rest on [ExcludedMiddle]).

    Contents:
    1. The two bounds
    2. [Θ(n ln n)]

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Archimedean Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import Factorial.
From Quince.Analysis Require Import Ln TaylorPoly.
From Quince.Complexity Require Import Asymptotic SortingBound.

Local Open Scope hierarchy_scope.

(** * 1. The two bounds *)

Lemma Rfact_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 1 ≤ Rfact n.
Proof.
  pose proof (INR_le 1 _ (lt_zero_factorial n)) as h.
  change (INR 1) with (1 + 0) in h. unfold Rfact. linarith.
Qed.

Lemma ln_Rfact_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 ≤ ln (Rfact n).
Proof.
  rewrite <- ln_1. apply ln_le; [linarith | exact (Rfact_ge_1 n)].
Qed.

(** [ln n! ≤ n ln n], from [n! ≤ nⁿ]. *)
Lemma ln_Rfact_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (hn : (0 < n)%nat) : ln (Rfact n) ≤ INR n * ln (INR n).
Proof.
  destruct n as [|n]; [destruct (not_lt_zero_r _ hn)|].
  pose proof (INR_S_pos n) as hp. pose proof (Rfact_ge_1 (S n)) as hf.
  rewrite <- (ln_pow _ _ hp), <- INR_nat_pow.
  apply ln_le; [linarith|].
  exact (INR_le _ _ (factorial_le_pow (S n))).
Qed.

(** [n ln n ≤ 4 ln n!], from [nⁿ ≤ (n!)⁴]. *)
Lemma n_ln_n_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (hn : (0 < n)%nat)
  : INR n * ln (INR n) ≤ INR 4 * ln (Rfact n).
Proof.
  destruct n as [|n]; [destruct (not_lt_zero_r _ hn)|].
  pose proof (INR_S_pos n) as hp. pose proof (Rfact_ge_1 (S n)) as hf.
  rewrite <- (ln_pow _ _ hp), <- (ln_pow (Rfact (S n)) 4 ltac:(linarith)).
  apply ln_le; [exact (pow_lt _ _ hp)|].
  unfold Rfact. rewrite <- !INR_nat_pow.
  exact (INR_le _ _ (pow_le_factorial_pow4 (S n))).
Qed.

(** * 2. [Θ(n ln n)] *)

Theorem ln_fact_theta `{lem : ExcludedMiddle} `{ua : Univalence}
  : big_theta (fun n => ln (Rfact n)) (fun n => INR n * ln (INR n)).
Proof.
  split.
  - refine (big_o_intro _ _ 1 1 (fun n hn => _)).
    pose proof (ln_Rfact_nonneg n) as h0. pose proof (ln_Rfact_le n hn) as h1.
    rewrite (Rabs_pos_eq _ h0), (Rabs_pos_eq (INR n * ln (INR n)) ltac:(linarith)).
    linarith.
  - refine (big_o_intro _ _ (INR 4) 1 (fun n hn => _)).
    pose proof (ln_Rfact_nonneg n) as h0. pose proof (ln_Rfact_le n hn) as h1.
    rewrite (Rabs_pos_eq _ h0), (Rabs_pos_eq (INR n * ln (INR n)) ltac:(linarith)).
    exact (n_ln_n_le n hn).
Qed.

(** [ln 0! = ln 1 = 0]. *)
Example ln_Rfact_zero `{lem : ExcludedMiddle} `{ua : Univalence} : ln (Rfact 0) = 0.
Proof. change (Rfact 0) with (1 + 0). rewrite Rplus_0_r. exact ln_1. Qed.
