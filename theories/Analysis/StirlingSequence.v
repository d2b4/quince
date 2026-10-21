(** The Stirling sequence. For [m = n + 1] let
    [a n = ln m! - (m + 1 / 2) ln m + m], the logarithm of
    [m! / (mᵐ e⁻ᵐ √m)]. Its step is
    [a n - a (n + 1) = (m + 1 / 2) ln (1 + 1 / m) - 1], which
    [Analysis/LnBounds] puts between [0] and
    [1 / (12 m²) + 1 / (6 m³) ≤ (1 / m - 1 / (m + 1)) / 2]. So [a]
    decreases, [a n - 1 / (2 m)] increases from [a 0 - 1 / 2 = 1 / 2],
    and [a] converges to a limit [l ≥ 1 / 2]; the ratio
    [m! / (mᵐ e⁻ᵐ √m)] decreases to [exp l], a positive limit. That
    the limit is [√(2π)], Stirling's formula, is the Gamma function
    (e2).

    Original. The usual elementary proof that the Stirling constant
    exists, written fresh; Flajolet and Sedgewick, *Analytic
    Combinatorics* (2009; the book site's PDF dated 2008/10/3), p. 4,
    for the statement [n! ∼ nⁿ e⁻ⁿ √(2πn)] it leads to.

    Contents:
    1. The sequence and its step
    2. Monotone and bounded
    3. The limit

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Pow;
    Analysis Exp, Ln, Sqrt, TaylorPoly, Sequences, LimitOrder,
    MonotoneConvergence, Continuity, ExpDerivative, LnBounds; Numbers
    Linarith; Hierarchy Operations, Notations, Orders, OrderedRing,
    Field; HoTT Basics, Types, Truncations, ExcludedMiddle; Stdlib
    Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Field.
From Quince.Reals Require Import Axioms Ring Order Inequalities Pow Completeness.
From Quince.Analysis Require Import Exp Ln Sqrt TaylorPoly Sequences LimitAlgebra LimitOrder
  MonotoneConvergence Continuity ExpDerivative LnBounds.
From Quince.Numbers Require Import Linarith.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The sequence and its step *)

(** [ln (m! / (mᵐ e⁻ᵐ √m))] at [m = n + 1]. *)
Definition stirling_log (n : nat) : R
  := ln (Rfact (S n)) - (INR (S n) + / 2) * ln (INR (S n)) + INR (S n).

(** [m! / (mᵐ e⁻ᵐ √m)] at [m = n + 1]. *)
Definition stirling_ratio (n : nat) : R
  := Rfact (S n) / (pow (INR (S n)) (S n) * exp (- INR (S n)) * sqrt (INR (S n))).

Example stirling_log_0 : stirling_log 0 = 1.
Proof.
  unfold stirling_log. assert (e : INR 1 = 1) by (simpl; ring_paths).
  assert (f : Rfact 1 = 1) by (rewrite Rfact_S, Rfact_O, e; ring_paths).
  rewrite f, e, ln_1. ring_paths.
Qed.

Lemma stirling_log_step (n : nat)
  : stirling_log n - stirling_log (S n) = (INR (S n) + / 2) * ln (1 + / INR (S n)) - 1.
Proof.
  unfold stirling_log. pose proof (INR_S_pos n) as hm.
  assert (e1 : INR (S (S n)) = INR (S n) * (1 + / INR (S n))).
  { change (INR (S (S n))) with (1 + INR (S n)). field_paths. exact (Rlt_Req_neq' _ hm). }
  set (m := INR (S n)) in *.
  assert (h1 : 0 < 1 + / m) by (pose proof (Rinv_pos _ hm); linarith).
  rewrite (Rfact_S (S n)), e1, (ln_mult _ _ (Rmult_lt_0_compat _ _ hm h1) (Rfact_pos (S n))),
    (ln_mult _ _ hm h1).
  field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ hm)].
Qed.

Lemma stirling_ratio_exp (n : nat) : stirling_ratio n = exp (stirling_log n).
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
  unfold stirling_log. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

(** * 2. Monotone and bounded *)

Section Bounds.

  Context `{ExcludedMiddle}.

  Lemma stirling_log_decreasing (n : nat) : stirling_log (S n) ≤ stirling_log n.
  Proof.
    pose proof (stirling_log_step n) as e.
    pose proof (INR_S_pos n) as hm.
    set (m := INR (S n)) in *.
    pose proof (Rinv_pos _ hm) as hi.
    assert (hh : 0 ≤ m + / 2) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hh (ln_one_plus_lower (/ m) (Rlt_le_incl _ _ hi))) as hl.
    assert (e2 : (m + / 2) * (2 * / m / (2 + / m)) = 1).
    { field_paths. assert (h2m : 0 < 2 * m + 1) by linarith.
      split; [exact (Rlt_Req_neq' _ hm)
             | split; [exact (Rlt_Req_neq' _ h2m) | exact (Rlt_Req_neq' _ Rlt_0_2)]]. }
    rewrite e2 in hl.
    assert (h0 : 0 ≤ stirling_log n - stirling_log (S n)) by (rewrite e; linarith).
    linarith.
  Qed.

  Lemma stirling_log_step_upper (n : nat)
    : stirling_log n - stirling_log (S n) ≤ / 2 * (/ INR (S n) - / INR (S (S n))).
  Proof.
    rewrite (stirling_log_step n).
    change (INR (S (S n))) with (1 + INR (S n)).
    pose proof (INR_S_pos n) as hm.
    assert (hm1 : 1 ≤ INR (S n))
      by (change (INR (S n)) with (1 + INR n); pose proof (INR_nonneg n); linarith).
    set (m := INR (S n)) in *.
    pose proof (Rinv_pos _ hm) as hi.
    assert (hh : 0 ≤ m + / 2) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hh (ln_one_plus_upper (/ m) (Rlt_le_incl _ _ hi))) as hl.
    assert (hm2 : 0 < m + 1) by linarith.
    assert (h3 : (0 : R) < 3) by linarith.
    assert (h12 : (0 : R) < 3 * 4) by linarith.
    assert (hq : 0 < 3 * 4 * (m * m * m) * (m + 1))
      by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ h12
                  (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hm hm) hm)) hm2).
    (* The gap is [(5 m + 2) (m - 1) / (12 m³ (m + 1))], at least [0] for [m ≥ 1]. *)
    assert (hp : 0 ≤ (4 * m + m + 2) * (m - 1) * / (3 * 4 * (m * m * m) * (m + 1))).
    { assert (ha : 0 ≤ 4 * m + m + 2) by linarith. assert (hb : 0 ≤ m - 1) by linarith.
      exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ ha hb) (Rlt_le_incl _ _ (Rinv_pos _ hq))). }
    assert (e : / 2 * (/ m - / (1 + m))
                - ((m + / 2) * (/ m - / m * / m / 2 + / m * / m * / m / 3) - 1)
                = (4 * m + m + 2) * (m - 1) * / (3 * 4 * (m * m * m) * (m + 1))).
    { field_paths. assert (h223 : (0 : R) < 2 * (2 * 3)) by linarith.
      split; [exact (Rlt_Req_neq' _ hm2) | split; [exact (Rlt_Req_neq' _ hm) | split;
        [exact (Rlt_Req_neq' _ h223)
        | split; [exact (Rlt_Req_neq' _ h3) | exact (Rlt_Req_neq' _ Rlt_0_2)]]]]. }
    rewrite <- e in hp. linarith.
  Qed.

  Lemma stirling_log_lower (n : nat) : / 2 ≤ stirling_log n.
  Proof.
    assert (g : Un_growing (fun k => stirling_log k - / 2 * / INR (S k))).
    { intro k. pose proof (stirling_log_step_upper k). cbv beta. linarith. }
    pose proof (Un_growing_le _ g 0 n (Nat.Core.leq_zero_l n)) as h.
    cbv beta in h. rewrite stirling_log_0 in h.
    pose proof (Rinv_pos _ (INR_S_pos n)).
    assert (e : / INR 1 = 1)
      by (simpl; rewrite Rplus_0_r; field_paths; exact (Rlt_Req_neq' _ Rlt_0_1)).
    rewrite e in h. linarith.
  Qed.

  (** * 3. The limit *)

  Theorem stirling_log_cv : {l : R & prod (/ 2 ≤ l) (Un_cv stirling_log l)}.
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

  Lemma stirling_ratio_decreasing (n : nat) : stirling_ratio (S n) ≤ stirling_ratio n.
  Proof.
    rewrite (stirling_ratio_exp n), (stirling_ratio_exp (S n)).
    exact (exp_le _ _ (stirling_log_decreasing n)).
  Qed.

  (** The Stirling constant exists: [m! / (mᵐ e⁻ᵐ √m)] converges to a
      limit at least [exp (1 / 2)]. *)
  Theorem stirling_ratio_cv : {L : R & prod (exp (/ 2) ≤ L) (Un_cv stirling_ratio L)}.
  Proof.
    destruct stirling_log_cv as [l [hl cv]].
    exists (exp l). split; [exact (exp_le _ _ hl) |].
    exact (Un_cv_ext _ _ _ (fun n => (stirling_ratio_exp n)^)
             (continuity_seq exp _ l (continuity_exp l) cv)).
  Qed.

End Bounds.
