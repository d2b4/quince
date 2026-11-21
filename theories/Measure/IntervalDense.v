(** Functions continuous on [R] and zero off [(a, b)] are dense in [L²] of
    [Measure/IntervalMeasure]'s measure on [[a, b)]: the [L²] norm there
    is the [L²] norm over Lebesgue measure of the function cut off to
    [[a, b)] ([lp_norm_interval]), and [Measure/ContinuousDense]
    approximates the cut-off function.

    Written here, following the use of [L²(0, 1)] in J. K. Hunter, Notes
    on Partial Differential Equations (UC Davis, revised 2014-06-18),
    Example 4.8, p. 97. The proof is [Fourier/CircleDense]'s first step,
    without the periodic extension.

    Contents:
    1. The norm over Lebesgue measure
    2. Continuous functions are dense
    3. Examples

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import MeasurableMap.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import IntegralAE.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import IntervalLength.
From Quince.Measure Require Import LebesgueIntervals.
From Quince.Measure Require Import LebesgueBorel.
From Quince.Measure Require Import WithDensity.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import StepFunction.
From Quince.Measure Require Import ContinuousDense.
From Quince.Measure Require Import IntervalMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section IntervalDense.

  Context `{HasTrChoice 0 nat} (a b : R).

  (** * 1. The norm over Lebesgue measure *)

  Lemma square_cut_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> HProp) (h : R -> R) (x : R)
    : (rind A x * h x) * (rind A x * h x) = (h x * h x) * rind A x.
  Proof.
    refine (_ @ ap (fun u => h x * h x * u) (rind_square A x)). cring_paths.
  Qed.

  Lemma lp_norm_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{mh : !IsMeasurableMap h}
    : lp_norm (interval_measure a b) 2 h = lp_norm lebesgue 2 (fun x => rind (ico a b) x * h x).
  Proof.
    unfold lp_norm. apply (ap (fun u => power u (/ 2))).
    rewrite <- !l2_inner_self, !l2_inner_at.
    pose proof (measurable_real_mult h h) as m2.
    refine (integral_with_density lebesgue (rind (ico a b)) (rind_nonneg (ico a b))
              (fun x => h x * h x) @ _).
    apply ap, path_forall. intros x. exact (square_cut_interval (ico a b) h x)^.
  Qed.

  Lemma islp_cut_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp (interval_measure a b) 2 f}
    : IsLp lebesgue 2 (fun x => rind (ico a b) x * f x).
  Proof.
    pose proof (@lp_measurable _ _ (interval_measure a b) _ _ 2 f _) as mf.
    pose proof (measurable_real_mult (rind (ico a b)) f) as mc.
    apply (islp_two_of_square lebesgue); [exact mc |].
    pose proof (measurable_real_mult f f) as m2.
    pose proof (integrable_of_with_density lebesgue (rind (ico a b)) (rind_nonneg (ico a b))
                  (fun x => f x * f x)) as i.
    exact (integrable_ext lebesgue _ _ (fun x => (square_cut_interval (ico a b) f x)^)).
  Qed.

  (** * 2. Continuous functions are dense *)

  Theorem continuous_dense_l2_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp (interval_measure a b) 2 f} (eps : R) (he : 0 < eps)
    : merely {g : R -> R & ((forall x, continuity_pt g x)
        * (forall x, (x ≤ a) + (b ≤ x) -> g x = 0)
        * (lp_norm (interval_measure a b) 2 (fun x => f x - g x) < eps))%type}.
  Proof.
    pose proof Rlt_0_2 as h2.
    assert (h20 : 0 < 2) by linarith.
    pose proof (@lp_measurable _ _ (interval_measure a b) _ _ 2 f _) as mf.
    pose proof (islp_cut_interval f) as lF1.
    pose (U := open_interval a b).
    pose (F1 := fun x => rind (ico a b) x * f x).
    pose (F := fun x => rind U x * f x).
    pose (nea := Build_ae lebesgue (point a) (measurable_point a) (lebesgue_point a)
                   (fun _ n e => n e) : ae lebesgue (fun t => t <> a)).
    assert (ne : forall x, x <> a -> F1 x = F x).
    { intros x n. unfold F1, F. apply (ap (fun u => u * f x)). unfold rind.
      destruct (LEM (ico a b x) _) as [p | p], (LEM (U x) _) as [q | q]; try reflexivity.
      - elim q. destruct p as [p1 p2]. refine (_, p2).
        destruct (Rle_lt_dec x a) as [c | c]; [elim (n (Rle_antisym _ _ c p1)) | exact c].
      - elim p. destruct q as [q1 q2]. exact (Rlt_le_incl _ _ q1, q2). }
    pose proof (measurable_rind U (measurable_open_interval a b)) as mU.
    pose proof (measurable_real_mult (rind U) f) as mF.
    assert (aF : ae_eq lebesgue F1 F) by exact (ae_mono lebesgue _ _ ne nea).
    pose proof (islp_ae_eq lebesgue 2 h20 F1 F (IsLp0 := lF1) (IsMeasurableMap0 := mF) aF) as lF.
    assert (off : forall x, (x ≤ a) + (b ≤ x) -> F x = 0).
    { intros x c. unfold F. rewrite (rind_out U x); [cring_paths |].
      intros [u1 u2]. destruct c as [c | c].
      - exact (Rlt_not_le _ _ u1 c).
      - exact (Rlt_not_le _ _ u2 c). }
    pose proof (continuous_dense_lp_interval 2 h20 a b F off eps he) as t.
    strip_truncations. destruct t as [g [[[cg zg] _] ng]].
    pose proof (measurable_of_continuity_pt g cg) as mg.
    refine (tr (g; (cg, zg, _))).
    assert (cut : forall x, rind (ico a b) x * (f x - g x) = F1 x - g x).
    { intros x. unfold F1.
      destruct (Rle_lt_dec a x) as [c1 | c1]; [destruct (Rle_lt_dec b x) as [c2 | c2] |].
      - rewrite (rind_out (ico a b) x), (zg x (inr c2)); [cring_paths |].
        intros [_ l]. exact (Rlt_not_le _ _ l c2).
      - rewrite (rind_in (ico a b) x (c1, c2)). cring_paths.
      - rewrite (rind_out (ico a b) x), (zg x (inl (Rlt_le_incl _ _ c1))); [cring_paths |].
        intros [l _]. exact (Rlt_not_le _ _ c1 l). }
    pose proof (measurable_real_opp g) as mgn.
    pose proof (measurable_real_plus f (fun x => - g x)) as mD.
    rewrite (lp_norm_interval (fun x => f x - g x) (mh := mD)).
    rewrite (ap (lp_norm lebesgue 2) (path_forall _ _ cut)).
    rewrite (lp_norm_ae_eq lebesgue 2 (fun x => F1 x - g x) (fun x => F x - g x)).
    - exact ng.
    - refine (ae_mono lebesgue _ _ (fun x n => _) nea).
      cbn beta. rewrite (ne x n). reflexivity.
  Qed.

End IntervalDense.

(** * 3. Examples *)

(** On [[0, 1)] the norm of [h] is that of [h] cut off to [[0, 1)]. *)
Example lp_norm_unit_interval `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h : R -> R) `{!IsMeasurableMap h}
  : lp_norm (interval_measure 0 1) 2 h = lp_norm lebesgue 2 (fun x => rind (ico 0 1) x * h x)
  := lp_norm_interval 0 1 h.
