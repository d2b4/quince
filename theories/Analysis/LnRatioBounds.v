(** Strict bounds on [ln ((1 + t) / (1 - t))] for [0 < t < 1], under
    [ExcludedMiddle]:
    [2 t < ln (1 + t) - ln (1 - t) < 2 t + 2 t³ / (3 (1 - t²))].
    Each gap vanishes at [0] and has a positive derivative on [(0, 1)],
    [2 t² / (1 - t²)] and [4 t⁴ / (3 (1 - t²)²)], so it is strictly
    increasing there (MeanValue's [strict_incr_of_deriv]). The two
    bounds are the first term of the series
    [ln ((1 + t) / (1 - t)) = 2 (t + t³/3 + t⁵/5 + ⋯)] and that term with
    the rest bounded by the geometric series [(2/3) t³ (1 + t² + ⋯)]; they
    give the step of Stirling's formula with its error,
    [0 < (s + 1/2) ln (1 + 1/s) - 1 < 1/(12 s) - 1/(12 (s + 1))] for
    [s > 0], used in [StirlingError].

    Original; the textbook bounds, as in Flajolet and Sedgewick,
    *Analytic Combinatorics* (Cambridge University Press, 2009; the book
    site's PDF), p. 747, where the formula they serve is stated.

    Contents:
    1. The two gaps and their derivatives
    2. The bounds
    3. The step of Stirling's formula

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Hierarchy Require DecField.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Ln Derivatives ChainRule LnDerivative Reciprocal TaylorPoly
  MeanValue.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The two gaps and their derivatives *)

(** [ln (1 + t) - ln (1 - t) - 2 t]. *)
Definition ln_ratio_lower_gap `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : R := ln (1 + t) - ln (1 - t) - 2 * t.

(** [2 t + 2 t³ / (3 (1 - t²)) - (ln (1 + t) - ln (1 - t))]. *)
Definition ln_ratio_upper_gap `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : R
  := 2 * t + 2 * (t * t * t) / (3 * (1 - t * t)) - (ln (1 + t) - ln (1 - t)).

Example ln_ratio_lower_gap_0 `{lem : ExcludedMiddle} `{ua : Univalence} : ln_ratio_lower_gap 0 = 0.
Proof.
  unfold ln_ratio_lower_gap.
  assert (e1 : 1 + 0 = (1 : R)) by cring_paths. assert (e2 : 1 - 0 = (1 : R)) by cring_paths.
  rewrite e1, e2, ln_1. cring_paths.
Qed.

Example ln_ratio_upper_gap_0 `{lem : ExcludedMiddle} `{ua : Univalence} : ln_ratio_upper_gap 0 = 0.
Proof.
  unfold ln_ratio_upper_gap.
  assert (e1 : 1 + 0 = (1 : R)) by cring_paths. assert (e2 : 1 - 0 = (1 : R)) by cring_paths.
  rewrite e1, e2, ln_1. cring_paths.
Qed.

Lemma derivable_ln_ratio_lower_gap `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (h0 : - (1 : R) < t) (h1 : t < 1)
  : derivable_pt_lim ln_ratio_lower_gap t (2 * (t * t) / ((1 + t) * (1 - t))).
Proof.
  assert (hp : 0 < 1 + t) by linarith. assert (hm : 0 < 1 - t) by linarith.
  pose proof (derivable_pt_lim_comp (fun y => 1 + y) ln t _ _
                (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const 1 t)
                   (derivable_pt_lim_id t))
                (derivable_pt_lim_ln _ hp)) as d1.
  pose proof (derivable_pt_lim_comp (fun y => 1 - y) ln t _ _
                (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const 1 t)
                   (derivable_pt_lim_id t))
                (derivable_pt_lim_ln _ hm)) as d2.
  pose proof (derivable_pt_lim_mult (fun _ => 2) (fun y => y) t _ _ (derivable_pt_lim_const 2 t)
                (derivable_pt_lim_id t)) as d3.
  refine (derivable_pt_lim_value _ _ _ _ _
            (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_minus _ _ t _ _ d1 d2) d3)).
  cfield_paths. exact (Rlt_neq _ hp, Rlt_neq _ hm).
Qed.

Lemma derivable_ln_ratio_upper_gap `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (h0 : - (1 : R) < t) (h1 : t < 1)
  : derivable_pt_lim ln_ratio_upper_gap t
      (4 * (t * t * (t * t)) / (3 * ((1 + t) * (1 - t) * ((1 + t) * (1 - t))))).
Proof.
  assert (hp : 0 < 1 + t) by linarith. assert (hm : 0 < 1 - t) by linarith.
  assert (e : 1 - t * t = (1 + t) * (1 - t)) by cring_paths.
  assert (h3 : (0 : R) < 3) by linarith.
  assert (hne : 3 * (1 - t * t) <> 0).
  { intro e'. pose proof (Rmult_lt_0_compat _ _ h3 (Rmult_lt_0_compat _ _ hp hm)) as k.
    rewrite <- e, e' in k. exact (Rlt_irrefl _ k). }
  pose proof (derivable_pt_lim_comp (fun y => 1 + y) ln t _ _
                (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const 1 t)
                   (derivable_pt_lim_id t))
                (derivable_pt_lim_ln _ hp)) as d1.
  pose proof (derivable_pt_lim_comp (fun y => 1 - y) ln t _ _
                (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const 1 t)
                   (derivable_pt_lim_id t))
                (derivable_pt_lim_ln _ hm)) as d2.
  pose proof (derivable_pt_lim_mult (fun _ => 2) (fun y => y) t _ _ (derivable_pt_lim_const 2 t)
                (derivable_pt_lim_id t)) as d3.
  pose proof (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_id t) (derivable_pt_lim_id t))
    as dsq.
  pose proof (derivable_pt_lim_mult (fun _ => 2) _ t _ _ (derivable_pt_lim_const 2 t)
                (derivable_pt_lim_mult _ _ t _ _ dsq (derivable_pt_lim_id t))) as dnum.
  pose proof (derivable_pt_lim_mult (fun _ => 3) _ t _ _ (derivable_pt_lim_const 3 t)
                (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const 1 t) dsq)) as dden.
  pose proof (derivable_pt_lim_div (fun y => 2 * (y * y * y)) (fun y => 3 * (1 - y * y)) t _ _ hne
                dnum dden) as dq.
  refine (derivable_pt_lim_value _ _ _ _ _
            (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_plus _ _ t _ _ d3 dq)
               (derivable_pt_lim_minus _ _ t _ _ d1 d2))).
  cbn beta. rewrite <- !e. cfield_paths.
  repeat split; first [exact (Rlt_neq _ h3) | exact (Rlt_neq _ hp) | exact (Rlt_neq _ hm)
                      | rewrite e; exact (Rlt_neq _ (Rmult_lt_0_compat _ _ hp hm))].
Qed.

(** * 2. The bounds *)

Section Bounds.

  Theorem ln_ratio_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (h0 : 0 < t) (h1 : t < 1) : 2 * t < ln (1 + t) - ln (1 - t).
  Proof.
    assert (hpos : forall x, 0 < x -> x < t -> 0 < 2 * (x * x) / ((1 + x) * (1 - x))).
    { intros x p q.
      refine (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 (Rmult_lt_0_compat _ _ p p)) _).
      refine (Rmult_lt_0_compat _ _ _ _); linarith. }
    pose proof (strict_incr_of_deriv ln_ratio_lower_gap _ 0 t
                  (fun x p q => derivable_continuous_pt _ x _
                                  (derivable_ln_ratio_lower_gap x ltac:(linarith) ltac:(linarith)))
                  (fun x p q => derivable_ln_ratio_lower_gap x ltac:(linarith) ltac:(linarith))
                  hpos 0 t (Rle_refl 0) h0 (Rle_refl t)) as k.
    rewrite ln_ratio_lower_gap_0 in k. unfold ln_ratio_lower_gap in k. linarith.
  Qed.

  Theorem ln_ratio_upper `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (h0 : 0 < t) (h1 : t < 1)
    : ln (1 + t) - ln (1 - t) < 2 * t + 2 * (t * t * t) / (3 * (1 - t * t)).
  Proof.
    assert (hpos : forall x, 0 < x -> x < t
                   -> 0 < 4 * (x * x * (x * x)) / (3 * ((1 + x) * (1 - x) * ((1 + x) * (1 - x))))).
    { intros x p q. assert (hp : 0 < 1 + x) by linarith. assert (hm : 0 < 1 - x) by linarith.
      assert (h3 : (0 : R) < 3) by linarith. assert (h4 : (0 : R) < 4) by linarith.
      pose proof (Rmult_lt_0_compat _ _ hp hm) as hpm. pose proof (Rmult_lt_0_compat _ _ p p) as pp.
      refine (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ h4 (Rmult_lt_0_compat _ _ pp pp)) _).
      exact (Rmult_lt_0_compat _ _ h3 (Rmult_lt_0_compat _ _ hpm hpm)). }
    pose proof (strict_incr_of_deriv ln_ratio_upper_gap _ 0 t
                  (fun x p q => derivable_continuous_pt _ x _
                                  (derivable_ln_ratio_upper_gap x ltac:(linarith) ltac:(linarith)))
                  (fun x p q => derivable_ln_ratio_upper_gap x ltac:(linarith) ltac:(linarith))
                  hpos 0 t (Rle_refl 0) h0 (Rle_refl t)) as k.
    rewrite ln_ratio_upper_gap_0 in k. unfold ln_ratio_upper_gap in k. linarith.
  Qed.

End Bounds.

(** * 3. The step of Stirling's formula *)

(** [g s = (s + 1/2) ln (1 + 1/s) - 1], the step of [μ]. *)
Definition stirling_step `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : R) : R := (s + / 2) * ln (1 + / s) - 1.

Example stirling_step_one `{lem : ExcludedMiddle} `{ua : Univalence}
  : stirling_step 1 = (1 + / 2) * ln 2 - 1.
Proof.
  unfold stirling_step. rewrite DecField.decfield_inv_one. reflexivity.
Qed.

Section Step.

(** At [t = 1 / (2s + 1)], [1 + 1/s = (1 + t) / (1 - t)] and
    [s + 1/2 = 1 / (2t)]. *)
Theorem stirling_step_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s)
  : (0 < stirling_step s) * (stirling_step s < / (12 * s) - / (12 * (s + 1))).
Proof.
  assert (h2s : 0 < 2 * s + 1) by linarith.
  set (t := / (2 * s + 1)).
  assert (ht0 : 0 < t) by exact (Rinv_pos _ h2s).
  assert (ht1 : t < 1).
  { assert (e : 1 - t = 2 * s * t) by (unfold t; cfield_paths; exact (Rlt_neq _ h2s)).
    pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 hs) ht0). linarith. }
  assert (hp : 0 < 1 + t) by linarith. assert (hm : 0 < 1 - t) by linarith.
  (* [1 + 1/s = (1 + t) / (1 - t)] and [s + 1/2 = 1 / (2t)]. *)
  assert (e1 : ln (1 + / s) = ln (1 + t) - ln (1 - t)).
  { rewrite <- (ln_div _ _ hp hm). apply ap. unfold t. cfield_paths.
    exact (Rlt_neq _ hs, (Rlt_neq _ h2s, Rlt_neq _ hm)). }
  assert (hh : 0 < s + / 2) by (pose proof (Rinv_pos _ Rlt_0_2); linarith).
  assert (e2 : (s + / 2) * (2 * t) = 1).
  { unfold t. cfield_paths. exact (Rlt_neq _ Rlt_0_2, Rlt_neq _ h2s). }
  assert (e3 : (s + / 2) * (2 * t + 2 * (t * t * t) / (3 * (1 - t * t)))
               = 1 + (/ (12 * s) - / (12 * (s + 1)))).
  { assert (eq : 1 - t * t = 4 * (s * (s + 1)) * (t * t))
      by (unfold t; cfield_paths; exact (Rlt_neq _ h2s)).
    rewrite eq.
    assert (h3 : (0 : R) < 3) by linarith. assert (hs1 : 0 < s + 1) by linarith.
    assert (k1 : 2 * (t * t * t) / (3 * (4 * (s * (s + 1)) * (t * t)))
                 = 2 * t / (12 * (s * (s + 1)))).
    { cfield_paths. pose proof Rlt_0_1.
      repeat split; apply Rlt_neq; first [assumption | linarith]. }
    assert (k2 : / (12 * s) - / (12 * (s + 1)) = / (12 * (s * (s + 1)))).
    { cfield_paths. pose proof Rlt_0_1.
      repeat split; apply Rlt_neq; first [assumption | linarith]. }
    rewrite k1, k2.
    refine (_ @ ap (fun w => w * (1 + / (12 * (s * (s + 1))))) e2 @ _); cring_paths. }
  unfold stirling_step. rewrite e1.
  pose proof (Rmult_lt_compat_l _ _ _ hh (ln_ratio_lower t ht0 ht1)) as k1.
  pose proof (Rmult_lt_compat_l _ _ _ hh (ln_ratio_upper t ht0 ht1)) as k2.
  rewrite e2 in k1. rewrite e3 in k2.
  split; linarith.
Qed.

End Step.
