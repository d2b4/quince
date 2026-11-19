(** Ramps between rays. For [a < b], [ramp a b] is the continuous
    function that is [1] up to [a], [0] from [b] on, and linear between:
    [ramp a b x = clamp 0 1 ((b - x) / (b - a))]. It lies between the
    indicators of the rays [(-∞, a]] and [(-∞, b]]. WeakDistribution
    proves from this that its expectation under a probability measure
    on the Borel reals lies between the distribution function at [a]
    and at [b], and uses ramps as continuous test functions in place of
    the indicators.

    A ramp is continuous because [clamp] is ([continuity_pt_clamp]).

    Original over Reals MinMax, Analysis Continuity and Measure
    IndicatorReal; the ramps are the textbook approximations of the
    indicator of a half-line by continuous functions.

    Contents:
    1. The ramp
    2. The ramp between two indicators
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FunctionLimits Continuity.
From Quince.Measure Require Import IndicatorReal Borel.

Local Open Scope hierarchy_scope.

(** * 1. The ramp *)

Definition ramp `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : R := clamp 0 1 (/ (b - a) * (b - x)).

Lemma continuity_pt_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x0 : R) : continuity_pt (ramp a b) x0.
Proof.
  refine (continuity_pt_comp (fun x => / (b - a) * (b - x)) (clamp 0 1) x0 _
            (continuity_pt_clamp 0 1 _)).
  exact (continuity_pt_scal _ _ x0 (continuity_pt_minus _ _ x0 (continuity_pt_const b x0)
                                      (continuity_pt_id x0))).
Qed.

Lemma ramp_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (a b x : R) : 0 ≤ ramp a b x.
Proof. exact (clamp_lo 0 1 _). Qed.

Lemma ramp_le_one `{lem : ExcludedMiddle} `{ua : Univalence} (a b x : R) : ramp a b x ≤ 1.
Proof. exact (clamp_hi 0 1 _ (Rlt_le_incl _ _ Rlt_0_1)). Qed.

Section Ramp.

  Context (a b : R) (hab : a < b).

  Let hinv `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < / (b - a) := Rinv_pos (b - a) ltac:(linarith).

  Lemma ramp_left `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : x ≤ a) : ramp a b x = 1.
  Proof.
    apply (clamp_above 0 1 _ (Rlt_le_incl _ _ Rlt_0_1)).
    assert (e : / (b - a) * (b - a) = 1).
    { apply Rinv_l_left. intro p. assert (q : 0 < b - a) by linarith. rewrite p in q.
      exact (Rlt_irrefl _ q). }
    rewrite <- e. apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hinv)). linarith.
  Qed.

  Lemma ramp_right `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : b ≤ x) : ramp a b x = 0.
  Proof.
    apply clamp_below.
    assert (e : / (b - a) * 0 = 0) by cring_paths.
    rewrite <- e. apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hinv)). linarith.
  Qed.

End Ramp.

(** * 2. The ramp between two indicators *)

Section Indicators.

  Context (a b : R) (hab : a < b).

  Lemma rind_le_ramp `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : rind (ray_le a) x ≤ ramp a b x.
  Proof.
    destruct (Rle_lt_dec x a) as [h | h].
    - rewrite (rind_in _ x h), (ramp_left a b hab x h). exact (Rle_refl 1).
    - rewrite (rind_out _ x (fun k => Rlt_not_le _ _ h k)). exact (ramp_nonneg a b x).
  Qed.

  Lemma ramp_le_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : ramp a b x ≤ rind (ray_le b) x.
  Proof.
    destruct (Rle_lt_dec x b) as [h | h].
    - rewrite (rind_in _ x h). exact (ramp_le_one a b x).
    - rewrite (ramp_right a b hab x (Rlt_le_incl _ _ h)). exact (rind_nonneg _ x).
  Qed.

End Indicators.

(** * 3. Examples *)

Example ramp_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b x : R) : ramp a b x = clamp 0 1 (/ (b - a) * (b - x)) := idpath.

Example ramp_zero_one_at_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : ramp 0 1 0 = 1 := ramp_left 0 1 Rlt_0_1 0 (Rle_refl 0).
