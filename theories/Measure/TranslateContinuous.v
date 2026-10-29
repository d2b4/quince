(** Translation is continuous in [Lᵖ] of Lebesgue measure on [R], for
    [1 ≤ p]. For [g] continuous and zero off [[-M, M]], Heine–Cantor
    bounds [|g - g_h|] by [η χ_K] for [K = [-L, L)] once [|h|] is small,
    so [‖g - g_h‖ₚ → 0] ([translate_small_continuous], any [0 < p]); for
    [f] in [Lᵖ] a continuous [g] near [f] (Measure/ContinuousDense) and
    Minkowski's inequality give [‖f - f_h‖ₚ ≤ 2 ‖f - g‖ₚ + ‖g - g_h‖ₚ]
    ([lp_translate_small]). Then [t ↦ ‖f - f_t‖ₚ] is bounded by
    [2 ‖f‖ₚ] and uniformly continuous, its values at [s] and [t] apart by
    at most [‖f - f_(s - t)‖ₚ] ([lp_translate_uniform]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), Exercise
    7A.23(a) (p. 201), read in the extracted text of that page.

    Contents:
    1. Continuous functions of bounded support
    2. Every [f] in [Lᵖ]

    Layer: Measure.
    Dependencies: ContinuousDense, LpTranslate, IntegralTranslate, StepFunction, LpIndicatorBound, Minkowski,
    LpIntegrable, IntegralLinear, IntegralScaling, Integrable,
    IndicatorReal, LebesgueIntervals, LebesgueBorel, MeasurableReal, MeasurableMap,
    Measure, Borel, SigmaAlgebra, ExtendedReal; Analysis Continuity,
    UniformContinuity, RealPower; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, Dist, MinMax; Hierarchy Operations,
    Notations, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity UniformContinuity RealPower.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel MeasurableReal Measure
  LebesgueBorel LebesgueIntervals IndicatorReal Integrable IntegralScaling IntegralLinear
  LpIntegrable Minkowski StepFunction LpIndicatorBound IntegralTranslate LpTranslate ContinuousDense.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Continuous functions of bounded support *)

Section Continuous.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma translate_small_continuous (p : R) (hp : 0 < p) (g : R -> R) `{!IsMeasurableMap g}
    (cg : forall x, continuity_pt g x) (M : R) (hM : forall x, M ≤ Rabs x -> g x = 0)
    (eps : R) (he : 0 < eps)
    : merely {d : R & (0 < d) * forall h, Rabs h < d
        -> IsLp lebesgue p (fun x => g x - g (x - h))
           * (lp_norm lebesgue p (fun x => g x - g (x - h)) < eps)}%type.
  Proof.
    pose (L := Rabs M + 1). pose proof (Rabs_pos M) as hM0. pose proof (Rle_abs M) as hML.
    pose proof Rlt_0_1 as o1.
    assert (pL : 0 < L) by (unfold L; linarith).
    pose (K := ico (- L) L).
    pose (q := power eps p * / (L + L + 1)).
    assert (pq : 0 < q).
    { apply Rmult_lt_0_compat; [exact (power_pos eps p he) | apply Rinv_pos; linarith]. }
    assert (eq1 : q * (L + L + 1) = power eps p).
    { unfold q. assert (p1 : 0 < L + L + 1) by linarith.
      transitivity (power eps p * (/ (L + L + 1) * (L + L + 1))). 1: ring_paths.
      rewrite (Rinv_l_left _ (fun z => Rlt_irrefl 0 (transport (fun r => 0 < r) z p1))).
      ring_paths. }
    pose (eta := power q (/ p)).
    assert (peta : 0 < eta) by exact (power_pos _ _ pq).
    assert (eeta : power eta p = q) by exact (power_cancel_inv q p (Rlt_le_incl _ _ pq) hp).
    pose proof (Heine_cor2 g (- L - 1) (L + 1) (fun x _ _ => cg x) eta peta) as uc.
    strip_truncations. destruct uc as [d [pd md]].
    refine (tr (Rmin d 1; (Rmin_glb_lt _ _ _ pd o1, fun h hh => _))).
    pose proof (Rmin_l d 1). pose proof (Rmin_r d 1).
    pose proof (Rle_abs h) as h1. pose proof (Rle_abs (- h)) as h2. rewrite Rabs_Ropp in h2.
    (** [|g - g_h| ≤ η χ_K]. *)
    assert (b : forall x, Rabs (g x - g (x - h)) ≤ eta * rind K x).
    { intro x.
      assert (out : (x < - L) + (L ≤ x) -> Rabs (g x - g (x - h)) ≤ eta * rind K x).
      { intro ho. pose proof (Rle_abs x) as a1. pose proof (Rle_abs (- x)) as a2.
        rewrite Rabs_Ropp in a2. pose proof (Rle_abs (x - h)) as a3.
        pose proof (Rle_abs (- (x - h))) as a4. rewrite Rabs_Ropp in a4.
        assert (g1 : g x = 0) by (apply hM; destruct ho; unfold L in *; linarith).
        assert (g2 : g (x - h) = 0) by (apply hM; destruct ho; unfold L in *; linarith).
        rewrite g1, g2. assert (z : (0 : R) - 0 = 0) by ring_paths. rewrite z, Rabs_R0.
        exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ peta) (rind_nonneg K x)). }
      destruct (Rle_lt_dec (- L) x) as [x1 | x1]; [| exact (out (inl x1))].
      destruct (Rle_lt_dec L x) as [x2 | x2]; [exact (out (inr x2)) |].
      rewrite (rind_in K x (x1, x2)), Rmult_1_r.
      refine (Rlt_le_incl _ _ (md x (x - h) _ _ _ _ _)); try linarith.
      unfold Rdist. assert (e : x - (x - h) = h) by ring_paths. rewrite e. linarith. }
    assert (IsMeasurableMap (fun x => g (x - h))) by exact (measurable_compose (fun x => x - h) g).
    assert (mu : IsMeasurableMap (fun x => g x - g (x - h))) by exact _.
    pose proof (measurable_ico (- L) L) as mK.
    pose proof (lebesgue_ico_finite (- L) L) as fK.
    pose proof (islp_of_rind_bound p hp _ eta (Rlt_le_incl _ _ peta) K mK fK b) as iu.
    refine (iu, _).
    (** [∫ |g - g_h|ᵖ ≤ ηᵖ λ(K) = q (L + L) < εᵖ]. *)
    pose proof (@lp_integrable _ _ _ _ lebesgue p _ iu).
    pose proof (integrable_rind lebesgue K mK fK).
    pose proof (measurable_rind K mK).
    assert (le1 : lp_integral lebesgue p (fun x => g x - g (x - h))
                  ≤ integral lebesgue (fun x => power eta p * rind K x)).
    { refine (integral_mono lebesgue _ _ (fun x => _)).
      rewrite <- (power_rind_mult eta p (Rlt_le_incl _ _ peta) hp K x).
      exact (power_le_base _ _ _ (Rlt_le_incl _ _ hp) (b x)). }
    rewrite (integral_scal lebesgue (power eta p) (rind K)), (integral_rind lebesgue K mK) in le1.
    rewrite (lebesgue_ico (- L) L ltac:(linarith)), to_real_of_real in le1 by linarith.
    rewrite eeta in le1.
    assert (lt1 : lp_integral lebesgue p (fun x => g x - g (x - h)) < power eps p).
    { refine (Rle_lt_trans _ _ _ le1 _). assert (e : L - - L = L + L) by ring_paths.
      rewrite e. linarith. }
    unfold lp_norm. rewrite <- (power_inv_cancel eps p (Rlt_le_incl _ _ he) hp).
    exact (power_lt_base _ _ _ (lp_integral_nonneg lebesgue _ _) lt1 (Rinv_pos p hp)).
  Qed.

End Continuous.

(** * 2. Every [f] in [Lᵖ] *)

Section Translate.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** [‖f - f_h‖ₚ → 0] as [h → 0], for [1 ≤ p]. *)
  Theorem lp_translate_small (p : R) (hp : 1 ≤ p) (f : R -> R) `{!IsLp lebesgue p f}
    (eps : R) (he : 0 < eps)
    : merely {d : R & (0 < d) * forall h, Rabs h < d
        -> lp_norm lebesgue p (fun x => f x - f (x - h)) < eps}%type.
  Proof.
    pose proof Rlt_0_1 as o1.
    assert (hp0 : 0 < p) by linarith.
    pose (e3 := eps * / (1 + 1 + 1)).
    assert (pe3 : 0 < e3) by (apply Rmult_lt_0_compat; [exact he | apply Rinv_pos; linarith]).
    pose proof (continuous_dense_lp p hp0 f e3 pe3) as c.
    strip_truncations. destruct c as [g [[[cg [M hM]] igl] ngl]].
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    pose proof (@lp_measurable _ _ _ _ lebesgue p _ igl).
    assert (mg : IsMeasurableMap g).
    { assert (e : (fun x => f x - (f x - g x)) = g) by (apply path_forall; intro x; ring_paths).
      exact (transport IsMeasurableMap e _). }
    pose proof (translate_small_continuous p hp0 g cg M hM e3 pe3) as k.
    strip_truncations. destruct k as [d [pd kd]].
    refine (tr (d; (pd, fun h hh => _))).
    destruct (kd h hh) as [ig ng].
    pose (u := fun x => f x - g x).
    pose proof (islp_translate p h u).
    pose proof (islp_minus lebesgue p hp u (fun x => u (x - h))) as iw.
    assert (e : (fun x => f x - f (x - h))
                = (fun x => (u x - u (x - h)) + (g x - g (x - h)))).
    { apply path_forall. intro x. unfold u. ring_paths. }
    rewrite e. refine (Rle_lt_trans _ _ _ (minkowski lebesgue p hp _ _) _).
    pose proof (minkowski_minus lebesgue p hp u (fun x => u (x - h))) as m.
    rewrite (lp_norm_translate p hp0 h u) in m.
    assert (e3e : e3 + e3 + e3 = eps) by (unfold e3; linarith).
    change (lp_norm lebesgue p u < e3) in ngl. linarith.
  Qed.

  (** Axler's Exercise 7A.23(a): for [1 ≤ p], [t ↦ ‖f - f_t‖ₚ] is
      bounded and uniformly continuous on [R]. *)
  Theorem lp_translate_uniform (p : R) (hp : 1 ≤ p) (f : R -> R) `{!IsLp lebesgue p f}
    : (forall t, lp_norm lebesgue p (fun x => f x - f (x - t)) ≤ (1 + 1) * lp_norm lebesgue p f)
      * (forall eps, 0 < eps -> merely {d : R & (0 < d) * forall s t, Rabs (s - t) < d
           -> Rabs (lp_norm lebesgue p (fun x => f x - f (x - s))
                    - lp_norm lebesgue p (fun x => f x - f (x - t))) < eps})%type.
  Proof.
    refine (lp_norm_translate_le p hp f, fun eps he => _).
    assert (hp0 : 0 < p) by (pose proof Rlt_0_1; linarith).
    pose proof (lp_translate_small p hp f eps he) as k.
    strip_truncations. destruct k as [d [pd kd]].
    refine (tr (d; (pd, fun s t hst => _))).
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    (** [‖f - f_s‖ₚ ≤ ‖f - f_t‖ₚ + ‖f_t - f_s‖ₚ], and
        [‖f_t - f_s‖ₚ = ‖f - f_(s - t)‖ₚ]. *)
    assert (step : forall s t, Rabs (s - t) < d
                   -> lp_norm lebesgue p (fun x => f x - f (x - s))
                      < lp_norm lebesgue p (fun x => f x - f (x - t)) + eps).
    { clear s t hst. intros s t hst.
      pose proof (islp_translate p s f). pose proof (islp_translate p t f).
      pose proof (islp_minus lebesgue p hp f (fun x => f (x - t))).
      pose proof (islp_minus lebesgue p hp (fun x => f (x - t)) (fun x => f (x - s))).
      assert (e : (fun x => f x - f (x - s))
                  = (fun x => (f x - f (x - t)) + (f (x - t) - f (x - s)))).
      { apply path_forall. intro x. ring_paths. }
      rewrite e. refine (Rle_lt_trans _ _ _ (minkowski lebesgue p hp _ _) _).
      rewrite (lp_norm_translate_diff p hp0 t s f).
      pose proof (kd (s - t) hst). linarith. }
    pose proof (step s t hst). rewrite Rabs_minus_sym in hst. pose proof (step t s hst).
    apply Rabs_def1; linarith.
  Qed.

End Translate.
