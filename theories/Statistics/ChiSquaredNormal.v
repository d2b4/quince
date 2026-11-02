(** [χ²₁] is the law of [Z²] for a standard normal [Z]
    ([chi2_one_law]): their distribution functions agree at every [t].

    For [t > 0] both are [H t = Φ (√t) - Φ (-√t)], with [Φ y = ∫₀ʸ φ]
    the standard normal primitive ([std_Phi]). On the normal side
    [z² ≤ t] is the closed interval [[-√t, √t]], whose integral of [φ]
    is [H t] by the fundamental theorem of calculus. On the [χ²] side,
    [H] has derivative [x^{-1/2} φ (√x)] at every [x > 0]
    ([derivable_sq_cdf]), which is the [χ²₁] density ([chi2_one_dens]),
    so [∫_c^t] of the density is [H t - H c], and [H c → 0] as [c → 0⁺]
    ([improper_sq_dens]); HalfLineCdf turns that improper integral into
    the Lebesgue integral over [(0, t]]. For [t ≤ 0] both are [0]: the
    set [z² ≤ t] is at most the point [0], and the density vanishes on
    [x ≤ 0].

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Example 1.13, (1.126), p. 57, which finds the density
    [y^{-1/2} e^{-y/2} / √(2π)] of [X²] by change of variables on the two
    halves of the line. Here the substitution [x = z²] is replaced by
    differentiating [H].

    Contents:
    1. The distribution function of [Z²]
    2. The [χ²₁] density
    3. Both distribution functions

    Layer: Statistics.
    Dependencies: Statistics ChiSquared, GammaLaw; Probability HalfLineCdf,
    DensityHalfLine, DensityMeasure, NormalDensity, Density,
    RandomVariable, DistributionFunction; Measure RadonNikodymUnique,
    WithDensity, LebesgueContinuous, LebesgueRiemann, LebesgueIntervals,
    IndicatorReal, IntegralScaling, Integrable, IntegralAdditive, Integral, ExtendedArith,
    ExtendedSeries, ExtendedReal, MeasurableReal, LebesgueBorel, Borel, MeasurableMap,
    SigmaAlgebra; Topology CompactInterval; Analysis GammaHalfInt, GammaHalf,
    GammaReal, ImproperPower, ImproperLeft, FTC, Primitive,
    IntegralContinuous, Integral, ChainRule, Derivatives, Continuity, Pi,
    Sqrt, Rpower, Ln, Exp; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, Dist; Hierarchy OrderedSquares, Operations,
    Notations, Projective; HoTT Basics, Types, Truncations.Core,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import CompactInterval.
From Quince.Analysis Require Import Exp Ln Rpower Sqrt Pi Continuity Derivatives ChainRule
  Integral IntegralContinuous Primitive FTC ImproperLeft ImproperPower GammaReal GammaHalf
  GammaHalfInt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith LebesgueBorel MeasurableReal Integral IntegralAdditive Integrable IntegralScaling
  IndicatorReal LebesgueIntervals LebesgueRiemann LebesgueContinuous WithDensity
  RadonNikodymUnique.
From Quince.Probability Require Import Density NormalDensity DensityMeasure RandomVariable
  DistributionFunction DensityHalfLine HalfLineCdf.
From Quince.Statistics Require Import GammaLaw ChiSquared.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section ChiSquaredNormal.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The distribution function of [Z²] *)

  Local Notation root x := (Rpower x (/ 2)).

  (** [Φ y = ∫₀ʸ φ]. *)
  Definition std_Phi (y : R) : R := primitive std_normal continuity_std_normal 0 y.

  Example std_Phi_0 : std_Phi 0 = 0 := primitive_a _ _ 0.

  (** [H x = Φ (√x) - Φ (-√x)]. *)
  Definition sq_cdf (x : R) : R := std_Phi (root x) - std_Phi (- root x).

  Example sq_cdf_at (x : R)
    : sq_cdf x = std_Phi (Rpower x (/ 2)) - std_Phi (- Rpower x (/ 2)) := idpath.

  (** Gentle's (1.126): [x^{-1/2} φ (√x)]. *)
  Definition sq_dens (x : R) : R := Rpower x (/ 2 - 1) * std_normal (root x).

  Example sq_dens_at (x : R)
    : sq_dens x = Rpower x (/ 2 - 1) * normal 0 1 (Rpower x (/ 2)) := idpath.

  Lemma sq_dens_nonneg (x : R) : 0 ≤ sq_dens x.
  Proof.
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (std_normal_pos _))).
  Qed.

  Lemma continuity_sq_dens (x : R) (hx : 0 < x) : continuity_pt sq_dens x.
  Proof.
    refine (continuity_pt_mult _ _ x (continuity_Rpower _ x hx) _).
    exact (continuity_pt_comp _ std_normal x (continuity_Rpower _ x hx)
             (continuity_std_normal _)).
  Qed.

  Lemma derivable_std_Phi (y : R) : derivable_pt_lim std_Phi y (std_normal y).
  Proof. exact (derivable_pt_lim_primitive std_normal continuity_std_normal 0 y). Qed.

  Lemma derivable_sq_cdf (x : R) (hx : 0 < x) : derivable_pt_lim sq_cdf x (sq_dens x).
  Proof.
    pose proof (derivable_pt_lim_Rpower (/ 2) x hx) as d.
    pose proof (derivable_pt_lim_comp _ std_Phi x _ _ d (derivable_std_Phi _)) as a.
    pose proof (derivable_pt_lim_comp _ std_Phi x _ _ (derivable_pt_lim_opp _ x _ d)
                  (derivable_std_Phi _)) as b.
    refine (transport (derivable_pt_lim sq_cdf x) _ (derivable_pt_lim_minus _ _ x _ _ a b)).
    unfold sq_dens. rewrite std_normal_opp. field_paths. apply Rlt_Req_neq'; exact Rlt_0_2.
  Qed.

  (** [∫_{-√t}^{√t} φ = H t]. *)
  Lemma riemann_sq_cdf (t : R) (pr : Riemann_integrable std_normal (- root t) (root t))
    : RiemannInt std_normal _ _ pr = sq_cdf t.
  Proof. exact (FTC_Riemann std_Phi std_normal _ _ pr (fun y _ _ => derivable_std_Phi y)). Qed.

  Lemma continuity_std_Phi_0 : continuity_pt std_Phi 0.
  Proof. exact (derivable_continuous_pt _ 0 _ (derivable_std_Phi 0)). Qed.

  (** [∫_c^t x^{-1/2} φ (√x) dx → H t] as [c → 0⁺]. *)
  Theorem improper_sq_dens (t : R) (ht : 0 < t) : is_improper_left sq_dens 0 t (sq_cdf t).
  Proof.
    refine (fun c h1 h2 => continuity_implies_RiemannInt _ c t h2
                             (fun x l _ => continuity_sq_dens x (Rlt_le_trans _ _ _ h1 l)),
            fun eps he => _).
    pose proof (continuity_pt_full _ 0 continuity_std_Phi_0 (eps / 2) ltac:(linarith)) as w1.
    pose proof (Rpower_small (/ 2) (Rinv_pos 2 Rlt_0_2)) as w2.
    strip_truncations. destruct w1 as [d1 [hd1 hG]].
    refine (Trunc_functor (-1) _ (w2 d1 hd1)). clear w2.
    intros [d [hd hp]]. refine (d; (hd, fun c pr hc cd => _)).
    rewrite (FTC_Riemann sq_cdf sq_dens _ _ pr
               (fun x l _ => derivable_sq_cdf x (Rlt_le_trans _ _ _ hc l))).
    pose proof (Rpower_pos c (/ 2)) as p0.
    pose proof (hp c hc ltac:(linarith)) as p1.
    assert (q1 : Rdist (root c) 0 < d1) by (apply Rdist_lt_of_bounds; linarith).
    assert (q2 : Rdist (- root c) 0 < d1) by (apply Rdist_lt_of_bounds; linarith).
    pose proof (Rdist_lt_bounds _ _ _ (hG _ q1)) as [a1 a2].
    pose proof (Rdist_lt_bounds _ _ _ (hG _ q2)) as [b1 b2].
    rewrite std_Phi_0 in a1, a2, b1, b2.
    unfold sq_cdf. refine (Rdist_lt_of_bounds _ _ _ _ _); linarith.
  Qed.

  (** * 2. The [χ²₁] density *)

  (** [χ²₁]'s density is Gentle's (1.126), cut to [x > 0]. *)
  Theorem chi2_one_dens (hk : 0 < INR 1 / 2) (x : R) : chi2_dens 1 hk x = half_line sq_dens x.
  Proof.
    destruct (Rle_lt_dec x 0) as [l | l].
    - unfold chi2_dens, gamma_dens, half_line.
      assert (l' : / 2 * x ≤ 0).
      { pose proof (Rinv_pos 2 Rlt_0_2) as p. assert (m : 0 ≤ - x) by linarith.
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ p) m).
        assert (e : / 2 * - x = - (/ 2 * x)) by ring_paths. linarith. }
      rewrite (rind_out (level_gt (fun y => y) 0) (/ 2 * x) (fun r => Rlt_not_le _ _ r l')),
        (rind_out (level_gt (fun y => y) 0) x (fun r => Rlt_not_le _ _ r l)).
      ring_paths.
    - unfold half_line. rewrite (rind_in (level_gt (fun y => y) 0) x l), Rmult_1_l.
      rewrite (chi2_formula 1 hk x l).
      assert (e1 : INR 1 / 2 = / 2) by (cbn [INR]; ring_paths).
      rewrite (gamma_path _ _ hk (Rinv_pos 2 Rlt_0_2) e1), gamma_half, e1.
      unfold sq_dens, std_normal. rewrite (normal_formula 0 1 Rlt_0_1).
      assert (e2 : (root x - 0) * (root x - 0) = x)
        by (refine (_ @ Rpower_half_sq x l); ring_paths).
      rewrite e2.
      assert (e3 : root 2 = sqrt 2).
      { rewrite (sqrt_exp_ln 2 Rlt_0_2). unfold Rpower. apply ap. ring_paths. }
      rewrite e3, (sqrt_mult 2 pi Rlt_0_2 pi_pos).
      pose proof (sqrt_lt_pos 2 Rlt_0_2). pose proof sqrt_pi_pos.
      assert (e4 : - x / (2 * (1 * 1)) = - (x / 2))
        by (field_paths; apply Rlt_Req_neq'; exact Rlt_0_2).
      rewrite e4. field_paths; split; apply Rlt_Req_neq'; assumption.
  Qed.

  (** * 3. Both distribution functions *)

  Context `{!IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1))}.

  #[local] Instance measurable_std_normal : IsMeasurableMap std_normal
    := measurable_f _ continuity_std_normal.

  (** For [t > 0], [P(Z² ≤ t) = H t]. *)
  Lemma normal_sq_le (t : R) (ht : 0 < t)
    : dprob (normal_density 0 1 Rlt_0_1) (fun z => Build_HProp (z * z ≤ t)) = sq_cdf t.
  Proof.
    pose proof (Rpower_pos t (/ 2)) as p0.
    assert (hab : - root t ≤ root t) by linarith.
    assert (e : forall z, of_real (dens (normal_density 0 1 Rlt_0_1) z
                                   * rind (fun z => Build_HProp (z * z ≤ t)) z)
                          = of_real (rind (closed_interval (- root t) (root t)) z * std_normal z)).
    { intros z. apply ap. cbn [dens normal_density]. unfold std_normal.
      destruct (LEM (closed_interval (- root t) (root t) z) _) as [[l u] | no].
      - assert (q : z * z ≤ t).
        { rewrite <- (Rpower_half_sq t ht).
          assert (s : 0 ≤ (root t - z) * (root t + z)) by (apply Rmult_le_pos; linarith).
          assert (s' : (root t - z) * (root t + z) = root t * root t - z * z) by ring_paths.
          rewrite s' in s. linarith. }
        rewrite (rind_in (closed_interval _ _) z (l, u)), (rind_in _ z q). ring_paths.
      - assert (q : z * z ≤ t -> Empty).
        { intros q. apply no. pose proof (abs_le_sqrt z t q) as a.
          assert (r : sqrt t = root t)
            by (rewrite (sqrt_exp_ln t ht); unfold Rpower; apply ap; ring_paths).
          rewrite r in a. pose proof (Rle_abs z). pose proof (Rle_abs (- z)) as a2.
          rewrite Rabs_Ropp in a2. split; linarith. }
        rewrite (rind_out (closed_interval _ _) z no), (rind_out _ z q). ring_paths. }
    unfold dprob, dmeasure. rewrite with_density_at, (lintegral_ext lebesgue _ _ e).
    rewrite <- (integral_nonneg_eq lebesgue _ (fun z => Rmult_le_pos _ _ (rind_nonneg _ _)
                                                    (Rlt_le_incl _ _ (std_normal_pos z)))),
      (lebesgue_riemann_closed std_normal
               (locally_bounded_continuous std_normal continuity_std_normal) _ _ hab),
      <- (lebesgue_riemann_continuous std_normal continuity_std_normal _ _ hab).
    exact (riemann_sq_cdf t _).
  Qed.

  (** Gentle's Example 1.13: [Z²] has the law [χ²₁ = Γ(1/2, 1/2)]. *)
  Theorem chi2_one_law (hk : 0 < INR 1 / 2) (t : R)
    : distribution_function (law (dprob (normal_density 0 1 Rlt_0_1)) (fun z => z * z)) t
      = distribution_function (fun U => to_real (gamma_law (INR 1 / 2) (/ 2) hk U)) t.
  Proof.
    rewrite distribution_function_law, distribution_function_at.
    unfold gamma_law. rewrite with_density_at.
    rewrite (lintegral_ext lebesgue _
               (fun x => of_real (half_line sq_dens x * rind (fun y => Build_HProp (y ≤ t)) x))
               (fun x => ap (fun w => of_real (w * _)) (chi2_one_dens hk x))).
    destruct (Rle_lt_dec t 0) as [l | l].
    - assert (r : forall x, of_real (half_line sq_dens x
                                       * rind (fun y => Build_HProp (y ≤ t)) x) = 0).
      { intros x. rewrite <- of_real_zero. apply ap. unfold half_line.
        destruct (Rle_lt_dec x t) as [u | u].
        - rewrite (rind_out (level_gt (fun y => y) 0) x
                     (fun r => Rlt_not_le _ _ r (Rle_trans _ _ _ u l))).
          ring_paths.
        - rewrite (rind_out (fun y => Build_HProp (y ≤ t)) x (Rlt_not_le _ _ u)). ring_paths. }
      rewrite (lintegral_ext lebesgue _ _ r), (lintegral_zero lebesgue), to_real_zero.
      (** [z² ≤ t ≤ 0] only at [z = 0], a Lebesgue-null point. *)
      assert (z0 : forall z, z * z ≤ t -> z = 0).
      { intros z q. pose proof (Rle_0_sqr z). apply (square_zero _).
        apply zero_of_le_zero; [assumption | linarith]. }
      unfold dprob, dmeasure. refine (_ @ to_real_zero). apply ap. apply le_zero_eq.
      rewrite <- (with_density_null lebesgue (dens (normal_density 0 1 Rlt_0_1)) (point 0)
                    (measurable_point 0) (lebesgue_point 0)).
      rewrite !with_density_at. apply lintegral_mono. intros z. apply of_real_le.
      refine (Rmult_le_compat_l _ _ _ _ (rind_mono _ _ z (z0 z))).
      exact (Rlt_le_incl _ _ (std_normal_pos z)).
    - rewrite (lintegral_half_line_le t l sq_dens (fun x _ => sq_dens_nonneg x) continuity_sq_dens
                 _ (improper_sq_dens t l)), (normal_sq_le t l).
      symmetry. apply to_real_of_real.
      rewrite <- (normal_sq_le t l). unfold dprob. exact (to_real_nonneg _).
  Qed.

End ChiSquaredNormal.
