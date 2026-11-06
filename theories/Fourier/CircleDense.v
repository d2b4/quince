(** Density in [L²] of the circle. A function of [L²] of [circle_measure] is within
    any [ε] of a continuous function of period [2π], so by Fejér's theorem within any
    [ε] of a finite combination of the trigonometric system. The first step takes the
    function to Lebesgue measure on [R], cut off to [(-π, π)], applies
    [continuous_dense_lp_interval], and extends the result periodically; the point
    [-π], where the cut-off and [circle_set] differ, is null.

    Original over [Measure/ContinuousDense], [Fourier/PeriodicExtend] and [Fourier/Fejer].
    This follows C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021), p. 85,
    read on the rendered page, where continuous functions with zero ends are dense in
    [L²] and are treated as periodic.

    Contents:
    1. The circle's norm over Lebesgue measure
    2. Continuous periodic functions are dense
    3. A sup bound on the norm
    4. Trigonometric polynomials are dense

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity RealPower Pi Sqrt.
From Quince.Measure Require Import ExtendedReal Measure MeasurableMap MeasurableReal Borel
  IntegralAE AlmostEverywhere IndicatorReal IntervalLength LebesgueIntervals LebesgueBorel
  WithDensity LpIntegrable L2Inner L2Hilbert Minkowski StepFunction ContinuousDense.
From Quince.Fourier Require Import CircleMeasure TrigSystem FejerKernel Periodic PeriodicExtend
  PartialSums Fejer.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CircleDense.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The circle's norm over Lebesgue measure *)

  Lemma square_cut (A : R -> HProp) (h : R -> R) (x : R)
    : (rind A x * h x) * (rind A x * h x) = (h x * h x) * rind A x.
  Proof.
    refine (_ @ ap (fun u => h x * h x * u) (rind_square A x)). ring_paths.
  Qed.

  Lemma lp_norm_circle (h : R -> R) `{mh : !IsMeasurableMap h}
    : lp_norm circle_measure 2 h = lp_norm lebesgue 2 (fun x => rind circle_set x * h x).
  Proof.
    unfold lp_norm. apply (ap (fun u => power u (/ 2))).
    rewrite <- !l2_inner_self, !l2_inner_at.
    pose proof (measurable_real_mult h h) as m2.
    refine (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set)
              (fun x => h x * h x) @ _).
    apply ap, path_forall. intros x. exact (square_cut circle_set h x)^.
  Qed.

  Lemma islp_cut (f : R -> R) `{!IsLp circle_measure 2 f}
    : IsLp lebesgue 2 (fun x => rind circle_set x * f x).
  Proof.
    pose proof (@lp_measurable _ _ _ _ circle_measure 2 f _) as mf.
    pose proof (measurable_real_mult (rind circle_set) f) as mc.
    apply (islp_two_of_square lebesgue); [exact mc |].
    pose proof (measurable_real_mult f f) as m2.
    pose proof (integrable_of_with_density lebesgue (rind circle_set) (rind_nonneg circle_set)
                  (fun x => f x * f x)) as i.
    exact (integrable_ext lebesgue _ _ (fun x => (square_cut circle_set f x)^)).
  Qed.

  Lemma ae_ne_point (a : R) : ae lebesgue (fun x => x <> a).
  Proof.
    refine (Build_ae lebesgue (fun y => Build_HProp (y = a))
              (measurable_point a) (lebesgue_point a) _).
    intros x n e. exact (n e).
  Qed.

  (** * 2. Continuous periodic functions are dense *)

  Theorem continuous_periodic_dense (f : R -> R) `{!IsLp circle_measure 2 f} (eps : R) (he : 0 < eps)
    : merely {G : R -> R & ((forall x, continuity_pt G x) * periodic G
        * (lp_norm circle_measure 2 (fun x => f x - G x) < eps))%type}.
  Proof.
    pose proof pi_pos as hpi. pose proof Rlt_0_2 as h2. pose proof Rlt_0_1 as h1.
    assert (h20 : 0 < 2) by linarith.
    pose proof (@lp_measurable _ _ _ _ circle_measure 2 f _) as mf.
    pose proof (islp_cut f) as lF1.
    pose (U := open_interval (- pi) pi).
    pose (F1 := fun x => rind circle_set x * f x).
    pose (F := fun x => rind U x * f x).
    assert (ne : forall x, x <> - pi -> F1 x = F x).
    { intros x n. unfold F1, F. apply (ap (fun u => u * f x)). unfold rind.
      destruct (LEM (circle_set x) _) as [a | a], (LEM (U x) _) as [b | b]; try reflexivity.
      - elim b. destruct a as [a1 a2]. refine (_, a2).
        destruct (Rle_lt_dec x (- pi)) as [c | c]; [elim (n (Rle_antisym _ _ c a1)) | exact c].
      - elim a. destruct b as [b1 b2]. exact (Rlt_le_incl _ _ b1, b2). }
    pose proof (measurable_rind U (measurable_open_interval (- pi) pi)) as mU.
    pose proof (measurable_real_mult (rind U) f) as mF.
    assert (aF : ae_eq lebesgue F1 F) by exact (ae_mono lebesgue _ _ ne (ae_ne_point (- pi))).
    pose proof (islp_ae_eq lebesgue 2 h20 F1 F (IsLp0 := lF1) (IsMeasurableMap0 := mF) aF) as lF.
    assert (off : forall x, (x ≤ - pi) + (pi ≤ x) -> F x = 0).
    { intros x c. unfold F. rewrite (rind_out U x); [ring_paths |].
      intros [u1 u2]. destruct c as [c | c].
      - exact (Rlt_not_le _ _ u1 c).
      - exact (Rlt_not_le _ _ u2 c). }
    pose proof (continuous_dense_lp_interval 2 h20 (- pi) pi F off eps he) as t.
    strip_truncations. destruct t as [g [[[cg zg] _] ng]].
    pose (G := periodic_extend g).
    assert (cG : forall x, continuity_pt G x) by exact (continuity_pt_periodic_extend g zg cg).
    pose proof (measurable_of_continuity_pt G cG) as mG.
    refine (tr (G; (cG, periodic_extend_periodic g zg, _))).
    assert (cut : forall x, rind circle_set x * (f x - G x) = F1 x - g x).
    { intros x. unfold F1.
      destruct (Rle_lt_dec (- pi) x) as [c1 | c1]; [destruct (Rle_lt_dec pi x) as [c2 | c2] |].
      - rewrite (rind_out circle_set x), (zg x (inr c2)); [ring_paths |].
        intros [_ l]. exact (Rlt_not_le _ _ l c2).
      - rewrite (rind_in circle_set x (c1, c2)).
        unfold G. rewrite (periodic_extend_eq g zg x c1 (Rlt_le_incl _ _ c2)). ring_paths.
      - rewrite (rind_out circle_set x), (zg x (inl (Rlt_le_incl _ _ c1))); [ring_paths |].
        intros [l _]. exact (Rlt_not_le _ _ c1 l). }
    pose proof (measurable_real_opp G) as mGn.
    pose proof (measurable_real_plus f (fun x => - G x)) as mD.
    rewrite (lp_norm_circle (fun x => f x - G x) (mh := mD)).
    rewrite (ap (lp_norm lebesgue 2) (path_forall _ _ cut)).
    rewrite (lp_norm_ae_eq lebesgue 2 (fun x => F1 x - g x) (fun x => F x - g x)).
    - exact ng.
    - refine (ae_mono lebesgue _ _ (fun x n => _) (ae_ne_point (- pi))).
      cbn beta. rewrite (ne x n). reflexivity.
  Qed.

  (** * 3. A sup bound on the norm *)

  Lemma islp_circle_continuous (h : R -> R) (hc : forall x, continuity_pt h x)
    : IsLp circle_measure 2 h.
  Proof.
    pose proof (measurable_of_continuity_pt h hc) as mh.
    apply (islp_two_of_square circle_measure); [exact mh |].
    exact (integrable_circle_continuous (fun x => h x * h x)
             (fun x => continuity_pt_mult _ _ x (hc x) (hc x))).
  Qed.

  Lemma lp_norm_square (mu : (R -> HProp) -> ennreal) `{!IsMeasure mu} (h : R -> R)
    : lp_norm mu 2 h * lp_norm mu 2 h = l2_inner mu h h.
  Proof.
    pose proof Rlt_0_2. pose proof Rlt_0_1.
    assert (hp : 0 < 2) by linarith.
    rewrite l2_inner_self, <- (lp_norm_power mu 2 hp h).
    exact (power_two _ (lp_norm_nonneg mu 2 h))^.
  Qed.

  Lemma lp_norm_circle_sup (h : R -> R) (hc : forall x, continuity_pt h x) (M : R) (hM0 : 0 ≤ M)
    (hM : forall x, - pi ≤ x -> x ≤ pi -> Rabs (h x) ≤ M)
    : lp_norm circle_measure 2 h ≤ sqrt (2 * pi) * M.
  Proof.
    pose proof two_pi_pos as hT.
    pose proof (sqrt_sqrt (2 * pi) (Rlt_le_incl _ _ hT)) as es.
    apply le_of_square_le.
    - exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (sqrt_lt_pos _ hT)) hM0).
    - rewrite (lp_norm_square circle_measure h), l2_inner_at.
      assert (e : sqrt (2 * pi) * M * (sqrt (2 * pi) * M) = M * M * (2 * pi)).
      { refine (_ @ ap (fun u => M * M * u) es). ring_paths. }
      rewrite e, <- (circle_const (M * M)).
      refine (circle_le _ _ (fun x => continuity_pt_mult _ _ x (hc x) (hc x))
                (fun x => continuity_pt_const _ x) (fun t l1 l2 => _)).
      exact (sq_le_of_abs_le _ _ (hM t l1 l2)).
  Qed.

  (** * 4. Trigonometric polynomials are dense *)

  Lemma continuity_pt_trig_sum (a : nat -> R) (M : nat) (x : R)
    : continuity_pt (fun y => sum_range (fun n => a n * trig n y) M) x.
  Proof.
    apply (continuity_pt_sum_range (fun n y => a n * trig n y)). intros k.
    exact (continuity_pt_scal _ _ x (continuity_pt_trig k x)).
  Qed.

  Theorem trig_poly_dense (f : R -> R) `{!IsLp circle_measure 2 f} (eps : R) (he : 0 < eps)
    : merely {N : nat & {a : nat -> R &
        lp_norm circle_measure 2 (fun x => f x - sum_range (fun n => a n * trig n x) N) < eps}}.
  Proof.
    pose proof Rlt_0_2 as h2. pose proof two_pi_pos as hT.
    pose proof (sqrt_lt_pos _ hT) as hr.
    assert (hh : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ h2)).
    pose proof (continuous_periodic_dense f (eps / 2) hh) as t.
    strip_truncations. destruct t as [G [[cG pG] nG]].
    pose (r := sqrt (2 * pi)).
    assert (hr' : 0 < r) by exact hr.
    assert (hd : 0 < eps / 2 / (2 * r)).
    { exact (Rmult_lt_0_compat _ _ hh (Rinv_pos _ (Rmult_lt_0_compat _ _ h2 hr'))). }
    pose proof (fejer G cG pG (- pi) pi _ hd) as tN.
    strip_truncations. destruct tN as [N hN].
    destruct (fejer_mean_trig G N) as [a ea].
    refine (tr ((S (N + N))%nat; (a; _))).
    pose (P := fun x => sum_range (fun n => a n * trig n x) (S (N + N))%nat).
    pose proof (continuity_pt_trig_sum a (S (N + N))%nat) as cP.
    assert (cD : forall x, continuity_pt (fun y => G y - P y) x).
    { intros x. exact (continuity_pt_minus _ _ x (cG x) (cP x)). }
    pose proof (islp_circle_continuous G cG) as lG.
    pose proof (islp_circle_continuous _ cD) as lD.
    pose proof (islp_minus circle_measure 2 one_le_two f G) as lfG.
    assert (bD : lp_norm circle_measure 2 (fun y => G y - P y) ≤ r * (eps / 2 / (2 * r))).
    { refine (lp_norm_circle_sup _ cD _ (Rlt_le_incl _ _ hd) (fun x l1 l2 => _)).
      pose proof (hN N x (leq_refl N) l1 l2) as q.
      rewrite (ea x) in q. unfold Rdist in q. apply Rlt_le_incl.
      refine (transport (fun u => u < _) (Rabs_minus_sym _ _) q). }
    assert (er : r * (eps / 2 / (2 * r)) = eps / 2 / 2).
    { clearbody r. field_lra. }
    rewrite er in bD.
    pose proof (minkowski circle_measure 2 one_le_two (fun x => f x - G x) (fun y => G y - P y)) as mk.
    assert (ee : (fun x => f x - G x + (G x - P x)) = (fun x => f x - P x)).
    { apply path_forall. intros x. ring_paths. }
    rewrite ee in mk.
    assert (hal : eps / 2 + eps / 2 = eps) by field_lra.
    assert (hq : eps / 2 / 2 < eps / 2).
    { assert (e4 : eps / 2 / 2 + eps / 2 / 2 = eps / 2) by field_lra.
      assert (0 < eps / 2 / 2) by exact (Rmult_lt_0_compat _ _ hh (Rinv_pos _ h2)). linarith. }
    change (lp_norm circle_measure 2 (fun x => f x - P x) < eps).
    linarith.
  Qed.

End CircleDense.
