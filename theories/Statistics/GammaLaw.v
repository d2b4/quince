(** The gamma law and the χ² law. For [a, b > 0] the gamma density
    with shape [a] and rate [b] is

      [bᵃ xᵃ⁻¹ e⁻ᵇˣ / Γ(a)] for [x > 0], and [0] for [x ≤ 0]

    ([gamma_dens], [gamma_dens_formula]): [b / Γ(a)] times Euler's
    integrand [tᵃ⁻¹ e⁻ᵗ] at [t = b x], cut to [t > 0]. By
    Probability/DensityHalfLine, Euler's integrand cut to [t > 0] has
    Lebesgue integral [Γ(a)] ([integral_euler]), and dilating by [b]
    divides it by [b], so the density has integral [1]
    ([integral_gamma_dens]) and is the density of a probability measure
    ([gamma_law_total]). Since [Γ(a + 1) = a Γ(a)], [x] times the
    density of [Γ(a, b)] is [a / b] times that of [Γ(a + 1, b)]
    ([gamma_dens_shift]), so the mean is [a / b] ([gamma_dens_mean]). The χ²
    laws are Statistics/ChiSquared.

    Original; the gamma density in shape and rate is the standard one,
    as in Gentle, *Theory of Statistics* (the author's PDF ©2000–2025),
    whose Table A.3 (p. 841) gives its χ² case.

    Contents:
    1. Euler's integrand on the half-line
    2. The gamma density
    3. Total mass and mean

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Rpower ImproperExp GammaReal GammaRecurrence GammaConvex.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith LebesgueBorel MeasurableReal Integral IntegralAdditive Integrable IntegralLinear
  IntegralScaling IndicatorReal IntegralDilate WithDensity.
From Quince.Probability Require Import DensityHalfLine.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section GammaLaw.

  Context `{HasTrChoice 0 nat}.

  (** * 1. Euler's integrand on the half-line *)

  Local Notation euler_pos s := (half_line (euler_integrand s)).

  #[local] Instance measurable_euler_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : R) : IsMeasurableMap (euler_pos s)
    := measurable_half_line (euler_integrand s) (continuity_euler_integrand s).

  Lemma euler_pos_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : R) (t : R) : 0 ≤ euler_pos s t.
  Proof. exact (half_line_nonneg _ (fun t _ => euler_integrand_nonneg s t) t). Qed.

  Lemma lintegral_euler `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s)
    : lintegral lebesgue (fun t => of_real (euler_pos s t)) = of_real (gamma s hs).
  Proof.
    exact (lintegral_improper_pos (euler_integrand s) (fun t _ => euler_integrand_nonneg s t)
             (continuity_euler_integrand s) _ _ (euler_head s hs).2 (euler_tail s).2).
  Qed.

  #[local] Instance integrable_euler_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : R) (hs : 0 < s)
    : IsIntegrable lebesgue (euler_pos s).
  Proof.
    split; [exact _ |].
    rewrite (lintegral_ext lebesgue _ (fun t => of_real (euler_pos s t))
               (fun t => ap of_real (Rabs_pos_eq _ (euler_pos_nonneg s t)))).
    rewrite (lintegral_euler s hs). exact (of_real_ne_infty _).
  Qed.

  Theorem integral_euler `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : R) (hs : 0 < s) : integral lebesgue (euler_pos s) = gamma s hs.
  Proof.
    rewrite (integral_nonneg_eq lebesgue _ (euler_pos_nonneg s)), (lintegral_euler s hs).
    exact (to_real_of_real _ (Rlt_le_incl _ _ (gamma_pos s hs))).
  Qed.

  (** * 2. The gamma density *)

  Definition gamma_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (x : R) : R
    := b / gamma a ha * euler_pos a (b * x).

  Example gamma_dens_at `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (ha : 0 < a) (x : R)
    : gamma_dens a b ha x
      = b / gamma a ha * (rind (level_gt (fun y => y) 0) (b * x) * euler_integrand a (b * x))
    := idpath.

  Section GammaDensity.

  Context (a b : R) (ha : 0 < a) (hb : 0 < b).

  Lemma gamma_dens_formula `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x)
    : gamma_dens a b ha x = Rpower b a * Rpower x (a - 1) * exp (- (b * x)) / gamma a ha.
  Proof.
    pose proof (Rmult_lt_0_compat _ _ hb hx) as hbx.
    unfold gamma_dens, half_line, euler_integrand, exp_decay.
    rewrite (rind_in (level_gt (fun y => y) 0) (b * x) hbx), (Rpower_mult_base _ _ _ hb hx),
      (Rpower_pred b a hb).
    assert (e : (1 : R) * (b * x) = b * x) by cring_paths. rewrite e. cring_paths.
  Qed.

  (** At [x ≤ 0] the density vanishes. *)
  Lemma gamma_dens_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : x ≤ 0) : gamma_dens a b ha x = 0.
  Proof.
    unfold gamma_dens, half_line.
    assert (n : ~ (level_gt (fun y => y) 0 (b * x))).
    { intros p. cbn in p. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hb) hx) as q.
      assert (e : b * 0 = 0) by cring_paths. rewrite e in q.
      exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ p q)). }
    rewrite (rind_out _ _ n). cring_paths.
  Qed.

  Lemma gamma_dens_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : 0 ≤ gamma_dens a b ha x.
  Proof.
    apply Rmult_le_pos; [| exact (euler_pos_nonneg a _)].
    exact (Rlt_le_incl _ _ (Rdiv_pos _ _ hb (gamma_pos a ha))).
  Qed.

  #[local] Instance measurable_euler_dilate `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (fun x => euler_pos a (b * x)).
  Proof.
    pose proof (measurable_scale b). exact (measurable_compose (fun x => b * x) (euler_pos a)).
  Qed.

  #[local] Instance measurable_gamma_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (gamma_dens a b ha).
  Proof. unfold gamma_dens. exact (measurable_real_scal _ _). Qed.

  Lemma b_neq_0 : b <> 0.
  Proof. intro e. rewrite e in hb. exact (Rlt_irrefl _ hb). Qed.

  #[local] Instance integrable_gamma_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable lebesgue (gamma_dens a b ha).
  Proof.
    pose proof (integrable_dilate b b_neq_0 (euler_pos a)
                  (IsIntegrable0 := integrable_euler_pos a ha)).
    unfold gamma_dens. exact _.
  Qed.

  (** * 3. Total mass and mean *)

  Theorem integral_gamma_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : integral lebesgue (gamma_dens a b ha) = 1.
  Proof.
    unfold gamma_dens.
    rewrite (integral_scal lebesgue _ (fun x => euler_pos a (b * x))),
      (integral_dilate b b_neq_0 (euler_pos a)), (integral_euler a ha),
      (Rabs_pos_eq _ (Rlt_le_incl _ _ hb)).
    pose proof (gamma_pos a ha) as hg.
    assert (gn : gamma a ha <> 0) by (intro e; rewrite e in hg; exact (Rlt_irrefl _ hg)).
    transitivity ((b * / b) * (gamma a ha * / gamma a ha)); [cring_paths |].
    rewrite (Rinv_l _ b_neq_0), (Rinv_l _ gn). cring_paths.
  Qed.

  Theorem lintegral_gamma_dens `{lem : ExcludedMiddle} `{ua : Univalence}
    : lintegral lebesgue (fun x => of_real (gamma_dens a b ha x)) = of_real 1.
  Proof.
    rewrite (lintegral_integral lebesgue _ gamma_dens_nonneg).
    exact (ap of_real integral_gamma_dens).
  Qed.

  (** The gamma law [Γ(a, b)], a probability measure on the line. *)
  Definition gamma_law `{lem : ExcludedMiddle} `{ua : Univalence}
      : (R -> HProp) -> ennreal := with_density lebesgue (gamma_dens a b ha).

  Example gamma_law_at `{lem : ExcludedMiddle} `{ua : Univalence} (U : R -> HProp)
    : gamma_law U
      = lintegral lebesgue (fun x => of_real (gamma_dens a b ha x * rind U x)) := idpath.

  Theorem gamma_law_total `{lem : ExcludedMiddle} `{ua : Univalence} : gamma_law ⊤ = of_real 1.
  Proof.
    unfold gamma_law. rewrite with_density_at. rewrite <- lintegral_gamma_dens.
    apply lintegral_ext. intro x. apply ap.
    rewrite (rind_in ⊤ x tt). cring_paths.
  Qed.

  (** [x] times the density of [Γ(a, b)] is [a / b] times that of [Γ(a + 1, b)]. *)
  Lemma gamma_dens_shift `{lem : ExcludedMiddle} `{ua : Univalence} (ha1 : 0 < a + 1) (x : R)
    : x * gamma_dens a b ha x = a / b * gamma_dens (a + 1) b ha1 x.
  Proof.
    unfold gamma_dens. rewrite (gamma_succ a ha ha1).
    pose proof (gamma_pos a ha) as hg.
    assert (gn : gamma a ha <> 0) by (intro e; rewrite e in hg; exact (Rlt_irrefl _ hg)).
    assert (an : a <> 0) by (intro e; pose proof ha as q; rewrite e in q; exact (Rlt_irrefl _ q)).
    assert (agn : a * gamma a ha <> 0).
    { intro e. pose proof (Rmult_lt_0_compat _ _ ha hg) as q. rewrite e in q.
      exact (Rlt_irrefl _ q). }
    assert (inv_mult : / (a * gamma a ha) = / a * / gamma a ha).
    { transitivity (/ (a * gamma a ha) * ((a * / a) * (gamma a ha * / gamma a ha))).
      - rewrite (Rinv_l _ an), (Rinv_l _ gn). cring_paths.
      - transitivity (((a * gamma a ha) * / (a * gamma a ha)) * (/ a * / gamma a ha));
          [cring_paths |].
        rewrite (Rinv_l _ agn). cring_paths. }
    assert (sh : euler_pos (a + 1) (b * x) = (b * x) * euler_pos a (b * x)).
    { unfold half_line, euler_integrand.
      destruct (LEM (level_gt (fun y => y) 0 (b * x)) _) as [p | p].
      - rewrite !(rind_in _ _ p).
        assert (e : a + 1 - 1 = a) by cring_paths. rewrite e.
        rewrite (Rpower_pred (b * x) a p). cring_paths.
      - rewrite !(rind_out _ _ p). cring_paths. }
    rewrite sh, inv_mult.
    transitivity (x * (b / gamma a ha * euler_pos a (b * x)) * ((a * / a) * (b * / b))).
    - rewrite (Rinv_l _ an), (Rinv_l _ b_neq_0). cring_paths.
    - cring_paths.
  Qed.

  End GammaDensity.

  Theorem gamma_dens_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : integral lebesgue (fun x => x * gamma_dens a b ha x) = a / b.
  Proof.
    assert (ha1 : 0 < a + 1) by linarith.
    rewrite (path_forall _ _ (gamma_dens_shift a b ha hb ha1)).
    pose proof (measurable_gamma_dens (a + 1) b ha1).
    rewrite (integral_scal lebesgue (a / b) (gamma_dens (a + 1) b ha1)),
      (integral_gamma_dens (a + 1) b ha1 hb).
    cring_paths.
  Qed.

End GammaLaw.
