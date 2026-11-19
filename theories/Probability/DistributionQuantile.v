(** The left limits and the quantiles of a distribution function. For
    a probability measure [Q] on [R] with distribution function [F], the
    left limit [F(t-)] is [Q(-∞, t)] ([left_distribution]): the limit of
    [F(t - 1/(n+1))] ([distribution_left_limit]), at most [F(t)], and at
    least [F(s)] for [s < t]. For [0 < u < 1], the infimum [s] of
    [{y : u ≤ F(y)}], from the completeness axiom, has
    [F(s-) ≤ u ≤ F(s)] ([quantile_exists]); [quantile_total] gives a
    point for every level, with these bounds when [0 < u < 1].

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), the proof of Theorem 1.71 (printed p. 136), which
    defines [φ(u) = inf {x : u ≤ F(x)}] and notes
    [F(φ(u)-) ≤ u ≤ F(φ(u))].

    Contents:
    1. The open ray
    2. The left limit
    3. Quantiles
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist Archimedean
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder.
From Quince.Topology Require Import RealContinuous.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone MeasureContinuity
  Borel.
From Quince.Probability Require Import ProbabilityMeasure DistributionFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The open ray *)

(** The open ray [(-∞, t)]. *)
Definition ray_lt (t : R) : R -> HProp := fun y => Build_HProp (y < t).

(** [F(t-) = Q(-∞, t)]. *)
Definition left_distribution (Q : (R -> HProp) -> R) (t : R) : R := Q (ray_lt t).

Lemma borel_ray_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (t : R) : measurable_R (ray_lt t).
Proof. exact (borel_open _ (open_R_lt t)). Qed.

(** * 2. The left limit *)

Section Left.

  Context (Q : (R -> HProp) -> R).

  Local Notation F := (distribution_function Q).

  Lemma left_distribution_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (t : R) : left_distribution Q t ≤ F t.
  Proof.
    exact (measure_mono Q _ _ (borel_ray_lt t) (borel_ray_le t) (fun y q => Rlt_le_incl _ _ q)).
  Qed.

  Lemma distribution_le_left `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      (s t : R) (p : s < t) : F s ≤ left_distribution Q t.
  Proof.
    exact (measure_mono Q _ _ (borel_ray_le s) (borel_ray_lt t)
             (fun y q => Rle_lt_trans _ _ _ q p)).
  Qed.

  (** [F(t - 1/(n+1)) → F(t-)], by continuity from below. *)
  Theorem distribution_left_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (t : R)
    : Un_cv (fun n => F (t - / INR (S n))) (left_distribution Q t).
  Proof.
    pose (U := fun n => ray_le (t - / INR (S n))).
    refine (transport (Un_cv _) _
              (measure_continuous_below Q U (fun n => borel_ray_le _) _)).
    - apply (measure_ext Q).
      + intros y s. strip_truncations. destruct s as [n q]. change (y ≤ t - / INR (S n)) in q.
        pose proof (Rinv_pos _ (INR_S_pos n)). change (y < t). linarith.
      + intros y q. change (y < t) in q.
        pose proof (archimedes_inv (t - y) (Rlt_minus_pos _ _ q)) as m. strip_truncations.
        destruct m as [N r]. apply tr. exists N. change (y ≤ t - / INR (S N)). linarith.
    - intros n y le. change (y ≤ t - / INR (S n)) in le. change (y ≤ t - / INR (S (S n))).
      pose proof (inv_INR_S_le n). linarith.
  Qed.

End Left.

(** * 3. Quantiles *)

Section Quantile.

  Context (Q : (R -> HProp) -> R).

  Local Notation F := (distribution_function Q).
  Local Notation L := (left_distribution Q).

  (** [F(s-) ≤ u ≤ F(s)] at [s = inf {y : u ≤ F(y)}], for [0 < u < 1]. *)
  Theorem quantile_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (u : R) (h0 : 0 < u) (h1 : u < 1)
    : {s : R & prod (L s ≤ u) (u ≤ F s)}.
  Proof.
    (* [T y] says [-y] lies in [{y : u ≤ F(y)}]; [s = - sup T]. *)
    pose (T := fun y : R => Build_HProp (u ≤ F (- y))).
    assert (bT : bound T).
    { pose proof (distribution_lim_neg Q u h0) as c. strip_truncations. destruct c as [N c].
      pose proof (c N (leq_refl _)) as cN. unfold Rdist in cN.
      pose proof (Rle_abs (F (- INR N) - 0)) as a.
      apply tr. exists (INR N). intros y Ty. change (u ≤ F (- y)) in Ty.
      destruct (Rle_lt_dec y (INR N)) as [l | l]; [exact l |].
      assert (k : - y ≤ - INR N) by linarith.
      pose proof (distribution_mono Q _ _ k). apply Empty_rec. linarith. }
    assert (nT : merely {y : R & T y}).
    { assert (e : 0 < 1 - u) by linarith.
      pose proof (distribution_lim_pos Q (1 - u) e) as c. strip_truncations. destruct c as [N c].
      pose proof (c N (leq_refl _)) as cN. unfold Rdist in cN.
      pose proof (Rle_abs (- (F (INR N) - 1))) as a. rewrite Rabs_Ropp in a.
      apply tr. exists (- INR N). change (u ≤ F (- - INR N)).
      assert (e2 : - - INR N = INR N) by cring_paths. rewrite e2. linarith. }
    destruct (completeness T bT nT) as [m [ub lub]].
    exists (- m). split.
    - (* Below [s], [F < u]. *)
      refine (Un_cv_le_const _ _ _ (distribution_left_limit Q (- m)) _). intros n.
      pose proof (Rinv_pos _ (INR_S_pos n)) as he.
      destruct (Rle_lt_dec (F (- m - / INR (S n))) u) as [l | l]; [exact l |].
      assert (k : - (- m - / INR (S n)) ≤ m).
      { apply ub. change (u ≤ F (- - (- m - / INR (S n)))).
        assert (e : - - (- m - / INR (S n)) = - m - / INR (S n)) by cring_paths.
        rewrite e. exact (Rlt_le_incl _ _ l). }
      apply Empty_rec. linarith.
    - (* From the right, [u ≤ F(s)]. *)
      refine (Un_cv_ge_const _ _ _ (distribution_right_continuous Q (- m)) _). intros n.
      pose proof (Rinv_pos _ (INR_S_pos n)) as he.
      destruct (LEM (merely {y : R & prod (T y) (m - / INR (S n) < y)}) _) as [w | w].
      + strip_truncations. destruct w as [y [Ty l]]. change (u ≤ F (- y)) in Ty.
        refine (Rle_trans _ _ _ Ty (distribution_mono Q _ _ _)). linarith.
      + assert (k : m ≤ m - / INR (S n)).
        { apply lub. intros y s. destruct (Rle_lt_dec y (m - / INR (S n))) as [l | l];
            [exact l | elim (w (tr (y; (s, l))))]. }
        apply Empty_rec. linarith.
  Qed.

  (** A point for every level, meeting the bounds when [0 < u < 1]. *)
  Lemma quantile_total `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (u : R)
    : {s : R & 0 < u -> u < 1 -> prod (L s ≤ u) (u ≤ F s)}.
  Proof.
    destruct (Rle_lt_dec u 0) as [a | a].
    - exists 0. intros h. apply Empty_rec. linarith.
    - destruct (Rle_lt_dec 1 u) as [b | b].
      + exists 0. intros _ h. apply Empty_rec. linarith.
      + exists (quantile_exists u a b).1. intros _ _. exact (quantile_exists u a b).2.
  Qed.

End Quantile.

(** * 4. Examples *)

Example ray_lt_at (t y : R) : ray_lt t y = Build_HProp (y < t) := idpath.

Example left_distribution_at (Q : (R -> HProp) -> R) (t : R)
  : left_distribution Q t = Q (fun y => Build_HProp (y < t)) := idpath.
