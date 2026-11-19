(** The Stirling sequence. For [m = n + 1] let
    [a n = ln m! - (m + 1 / 2) ln m + m], the logarithm of
    [m! / (mᵐ e⁻ᵐ √m)]. Its step is
    [a n - a (n + 1) = (m + 1 / 2) ln (1 + 1 / m) - 1], which
    [Analysis/LnRatioBounds] puts between [0] and
    [1 / (12 m) - 1 / (12 (m + 1)) ≤ (1 / m - 1 / (m + 1)) / 2]. So [a]
    decreases, [a n - 1 / (2 m)] increases from [a 0 - 1 / 2 = 1 / 2],
    and [a] converges to a limit [l ≥ 1 / 2]; the ratio
    [m! / (mᵐ e⁻ᵐ √m)] decreases to [exp l], a positive limit. That
    the limit is [√(2π)], Stirling's formula, is Stirling.v.

    Original. The usual elementary proof that the Stirling constant
    exists, written fresh; Flajolet and Sedgewick, *Analytic
    Combinatorics* (2009; the book site's PDF dated 2008/10/3), p. 4,
    for the statement [n! ∼ nⁿ e⁻ⁿ √(2πn)] it leads to.

    Contents:
    1. The sequence and its step
    2. Monotone and bounded
    3. The limit

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Completeness.
From Quince.Analysis Require Import Exp Ln Sqrt TaylorPoly Sequences LimitAlgebra LimitOrder
  MonotoneConvergence Continuity ExpDerivative LnRatioBounds.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The sequence and its step *)

(** [ln (m! / (mᵐ e⁻ᵐ √m))] at [m = n + 1]. *)
Definition stirling_log `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R
  := ln (Rfact (S n)) - (INR (S n) + / 2) * ln (INR (S n)) + INR (S n).

(** [m! / (mᵐ e⁻ᵐ √m)] at [m = n + 1]. *)
Definition stirling_ratio `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R
  := Rfact (S n) / (pow (INR (S n)) (S n) * exp (- INR (S n)) * sqrt (INR (S n))).

Example stirling_log_0 `{lem : ExcludedMiddle} `{ua : Univalence} : stirling_log 0 = 1.
Proof.
  unfold stirling_log. assert (e : INR 1 = 1) by (simpl; cring_paths).
  assert (f : Rfact 1 = 1) by (rewrite Rfact_S, Rfact_O, e; cring_paths).
  rewrite f, e, ln_1. cring_paths.
Qed.

Lemma stirling_log_step `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : stirling_log n - stirling_log (S n) = (INR (S n) + / 2) * ln (1 + / INR (S n)) - 1.
Proof.
  unfold stirling_log. pose proof (INR_S_pos n) as hm.
  assert (e1 : INR (S (S n)) = INR (S n) * (1 + / INR (S n))).
  { change (INR (S (S n))) with (1 + INR (S n)). cfield_paths. exact (Rlt_neq _ hm). }
  set (m := INR (S n)) in *.
  assert (h1 : 0 < 1 + / m) by (pose proof (Rinv_pos _ hm); linarith).
  rewrite (Rfact_S (S n)), e1, (ln_mult _ _ (Rmult_lt_0_compat _ _ hm h1) (Rfact_pos (S n))),
    (ln_mult _ _ hm h1).
  cfield_paths. split; [exact (Rlt_neq _ Rlt_0_2) | exact (Rlt_neq _ hm)].
Qed.

Lemma stirling_ratio_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : stirling_ratio n = exp (stirling_log n).
Proof.
  pose proof (INR_S_pos n) as hm.
  pose proof (Rfact_pos (S n)) as hf.
  assert (hp : 0 < pow (INR (S n)) (S n)) by exact (pow_lt _ _ hm).
  assert (hd : 0 < pow (INR (S n)) (S n) * exp (- INR (S n)) * sqrt (INR (S n)))
    by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hp (exp_pos _)) (sqrt_lt_pos _ hm)).
  unfold stirling_ratio.
  rewrite <- (exp_ln _ (Rdiv_pos _ _ hf hd)). apply ap.
  rewrite (ln_div _ _ hf hd),
    (ln_mult _ _ (Rmult_lt_0_compat _ _ hp (exp_pos _)) (sqrt_lt_pos _ hm)),
    (ln_mult _ _ hp (exp_pos _)), (ln_pow _ _ hm), ln_exp, (ln_sqrt _ hm).
  unfold stirling_log. cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

(** * 2. Monotone and bounded *)

Section Bounds.

  (** The step is [LnRatioBounds.stirling_step] at [m], which lies
      between [0] and [1 / (12 m) - 1 / (12 (m + 1))]. *)
  Lemma stirling_log_step_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : (0 < stirling_log n - stirling_log (S n))
      * (stirling_log n - stirling_log (S n) < / (12 * INR (S n)) - / (12 * (INR (S n) + 1))).
  Proof.
    rewrite (stirling_log_step n). exact (stirling_step_bounds (INR (S n)) (INR_S_pos n)).
  Qed.

  Lemma stirling_log_decreasing `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : stirling_log (S n) ≤ stirling_log n.
  Proof.
    pose proof (fst (stirling_log_step_bounds n)). linarith.
  Qed.

  Lemma stirling_log_step_upper `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : stirling_log n - stirling_log (S n) ≤ / 2 * (/ INR (S n) - / INR (S (S n))).
  Proof.
    pose proof (snd (stirling_log_step_bounds n)) as h.
    change (INR (S (S n))) with (1 + INR (S n)).
    pose proof (INR_S_pos n) as hm.
    set (m := INR (S n)) in *.
    assert (hm1 : 0 < m + 1) by linarith.
    assert (h12 : (0 : R) < 12) by linarith.
    (* The gap is [5 / (12 m (m + 1))]. *)
    assert (e : / 2 * (/ m - / (1 + m)) - (/ (12 * m) - / (12 * (m + 1)))
                = 5 * / (12 * m * (m + 1))).
    { cfield_paths. pose proof Rlt_0_1.
      repeat split; apply Rlt_neq; first [assumption | linarith]. }
    assert (hp : 0 ≤ 5 * / (12 * m * (m + 1))).
    { assert (h5 : (0 : R) ≤ 5) by linarith.
      exact (Rmult_le_pos _ _ h5 (Rlt_le_incl _ _ (Rinv_pos _
               (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ h12 hm) hm1)))). }
    rewrite <- e in hp. linarith.
  Qed.

  Lemma stirling_log_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : / 2 ≤ stirling_log n.
  Proof.
    assert (g : Un_growing (fun k => stirling_log k - / 2 * / INR (S k))).
    { intro k. pose proof (stirling_log_step_upper k). cbv beta. linarith. }
    pose proof (Un_growing_le _ g 0 n (Nat.Core.leq_zero_l n)) as h.
    cbv beta in h. rewrite stirling_log_0 in h.
    pose proof (Rinv_pos _ (INR_S_pos n)).
    assert (e : / INR 1 = 1)
      by (simpl; rewrite Rplus_0_r; cfield_paths; exact (Rlt_neq _ Rlt_0_1)).
    rewrite e in h. linarith.
  Qed.

  (** * 3. The limit *)

  Theorem stirling_log_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    : {l : R & prod (/ 2 ≤ l) (Un_cv stirling_log l)}.
  Proof.
    assert (b : bound (EUn (fun n => - stirling_log n))).
    { refine (tr (- / 2; _)). intros y hy. strip_truncations.
      destruct hy as [k e]. rewrite e. exact (Ropp_le_contravar _ _ (stirling_log_lower k)). }
    destruct (growing_cv _ (fun n => Ropp_le_contravar _ _ (stirling_log_decreasing n)) b)
      as [l' hl'].
    pose proof (Un_cv_ext _ _ _ (fun n => Ropp_involutive (stirling_log n)) (CV_opp _ _ hl'))
      as hl.
    exact (- l'; (Un_cv_ge_const _ _ _ hl stirling_log_lower, hl)).
  Qed.

  Lemma stirling_ratio_decreasing `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : stirling_ratio (S n) ≤ stirling_ratio n.
  Proof.
    rewrite (stirling_ratio_exp n), (stirling_ratio_exp (S n)).
    exact (exp_le _ _ (stirling_log_decreasing n)).
  Qed.

  (** The Stirling constant exists: [m! / (mᵐ e⁻ᵐ √m)] converges to a
      limit at least [exp (1 / 2)]. *)
  Theorem stirling_ratio_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    : {L : R & prod (exp (/ 2) ≤ L) (Un_cv stirling_ratio L)}.
  Proof.
    destruct stirling_log_cv as [l [hl cv]].
    exists (exp l). split; [exact (exp_le _ _ hl) |].
    exact (Un_cv_ext _ _ _ (fun n => (stirling_ratio_exp n)^)
             (continuity_seq exp _ l (continuity_exp l) cv)).
  Qed.

End Bounds.
