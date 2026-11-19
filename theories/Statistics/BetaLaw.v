(** The beta law. For [a, b > 0] the beta density is

      [xᵃ⁻¹ (1 - x)ᵇ⁻¹ / B(a, b)] for [0 < x < 1], and [0] otherwise

    ([beta_dens], [beta_dens_formula]): the Beta function's integrand
    cut to the open unit interval, divided by its integral. By
    Probability/DensityUnitInterval the cut integrand has Lebesgue
    integral [B(a, b)] ([integral_beta_unit]), the sum of the two heads
    that define [B] in Analysis/BetaReal, so the density has integral
    [1] ([integral_beta_dens]) and is the density of a probability
    measure ([beta_law_total]). Since [B(a + 1, b) = a / (a + b) B(a, b)],
    [x] times the density of [beta(a, b)] is [a / (a + b)] times that of
    [beta(a + 1, b)] ([beta_dens_shift]), so the mean is [a / (a + b)]
    ([beta_dens_mean]).

    Original; the density is Gentle, *Theory of Statistics* (the
    author's PDF ©2000–2025), eq. (4.25), p. 338, there written with
    [Γ(a + b) / (Γ(a) Γ(b))], which is [1 / B(a, b)] by
    Analysis/BetaGamma.

    Contents:
    1. The Beta integrand on the unit interval
    2. The beta density
    3. Total mass and mean

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Rpower ImproperLeft BetaReal BetaRecurrence.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  LebesgueBorel MeasurableReal Integral IntegralAdditive Integrable IntegralLinear
  IntegralScaling IndicatorReal WithDensity.
From Quince.Probability Require Import UnitIntervalCuts DensityUnitInterval.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section BetaLaw.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The Beta integrand on the unit interval *)

  Local Notation beta_unit a b := (unit_cut (beta_integrand a b)).

  Lemma beta_unit_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b x : R) : 0 ≤ beta_unit a b x.
  Proof.
    exact (unit_cut_nonneg _ (fun t _ _ => Rlt_le_incl _ _ (beta_integrand_pos a b t)) x).
  Qed.

  #[local] Instance measurable_beta_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) : IsMeasurableMap (beta_unit a b)
    := measurable_unit_cut _ (continuity_beta_integrand a b).

  Lemma lintegral_beta_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : lintegral lebesgue (fun x => of_real (beta_unit a b x)) = of_real (beta a b ha hb).
  Proof.
    assert (e : (fun t => beta_integrand a b (1 - t)) = beta_integrand b a)
      by exact (path_forall _ _ (beta_integrand_flip b a)).
    exact (lintegral_unit_cut _ (fun t _ _ => Rlt_le_incl _ _ (beta_integrand_pos a b t))
             (continuity_beta_integrand a b) _ _ (beta_head a b ha).2
             (transport (fun f => is_improper_left f 0 (/ 2) _) e^ (beta_head b a hb).2)).
  Qed.

  #[local] Instance integrable_beta_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : IsIntegrable lebesgue (beta_unit a b).
  Proof.
    split; [exact _ |].
    rewrite (lintegral_ext lebesgue _ (fun t => of_real (beta_unit a b t))
               (fun t => ap of_real (Rabs_pos_eq _ (beta_unit_nonneg a b t)))).
    rewrite (lintegral_beta_unit a b ha hb). exact (of_real_ne_infty _).
  Qed.

  Theorem integral_beta_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : integral lebesgue (beta_unit a b) = beta a b ha hb.
  Proof.
    rewrite (integral_nonneg_eq lebesgue _ (beta_unit_nonneg a b)), (lintegral_beta_unit a b ha hb).
    exact (to_real_of_real _ (Rlt_le_incl _ _ (beta_pos a b ha hb))).
  Qed.

  (** * 2. The beta density *)

  Definition beta_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b) (x : R) : R
    := / beta a b ha hb * beta_unit a b x.

  Example beta_dens_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b) (x : R)
    : beta_dens a b ha hb x = / beta a b ha hb * (rind unit_open x * beta_integrand a b x)
    := idpath.

  Section BetaDensity.

  Context (a b : R) (ha : 0 < a) (hb : 0 < b).

  Lemma beta_dens_formula `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h0 : 0 < x) (h1 : x < 1)
    : beta_dens a b ha hb x = Rpower x (a - 1) * Rpower (1 - x) (b - 1) / beta a b ha hb.
  Proof.
    unfold beta_dens, unit_cut. rewrite (rind_in unit_open x (h0, h1)). unfold beta_integrand.
    cring_paths.
  Qed.

  Lemma beta_dens_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (no : unit_open x -> Empty) : beta_dens a b ha hb x = 0.
  Proof. unfold beta_dens, unit_cut. rewrite (rind_out unit_open x no). cring_paths. Qed.

  Lemma beta_dens_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : 0 ≤ beta_dens a b ha hb x.
  Proof.
    apply Rmult_le_pos; [| exact (beta_unit_nonneg a b x)].
    exact (Rlt_le_incl _ _ (Rinv_pos _ (beta_pos a b ha hb))).
  Qed.

  #[local] Instance measurable_beta_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (beta_dens a b ha hb).
  Proof. unfold beta_dens. exact (measurable_real_scal _ _). Qed.

  #[local] Instance integrable_beta_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable lebesgue (beta_dens a b ha hb).
  Proof. pose proof (integrable_beta_unit a b ha hb). unfold beta_dens. exact _. Qed.

  (** * 3. Total mass and mean *)

  Theorem integral_beta_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : integral lebesgue (beta_dens a b ha hb) = 1.
  Proof.
    unfold beta_dens.
    rewrite (integral_scal lebesgue _ (beta_unit a b)), (integral_beta_unit a b ha hb).
    pose proof (beta_pos a b ha hb) as hB.
    assert (bn : beta a b ha hb <> 0) by (intro e; rewrite e in hB; exact (Rlt_irrefl _ hB)).
    rewrite Rmult_comm. exact (Rinv_l _ bn).
  Qed.

  Theorem lintegral_beta_dens `{lem : ExcludedMiddle} `{ua : Univalence}
    : lintegral lebesgue (fun x => of_real (beta_dens a b ha hb x)) = of_real 1.
  Proof.
    rewrite (lintegral_integral lebesgue _ beta_dens_nonneg).
    exact (ap of_real integral_beta_dens).
  Qed.

  (** The beta law [beta(a, b)], a probability measure on the line. *)
  Definition beta_law `{lem : ExcludedMiddle} `{ua : Univalence}
      : (R -> HProp) -> ennreal := with_density lebesgue (beta_dens a b ha hb).

  Example beta_law_at `{lem : ExcludedMiddle} `{ua : Univalence} (U : R -> HProp)
    : beta_law U = lintegral lebesgue (fun x => of_real (beta_dens a b ha hb x * rind U x))
    := idpath.

  Theorem beta_law_total `{lem : ExcludedMiddle} `{ua : Univalence} : beta_law ⊤ = of_real 1.
  Proof.
    unfold beta_law. rewrite with_density_at. rewrite <- lintegral_beta_dens.
    apply lintegral_ext. intro x. apply ap.
    rewrite (rind_in ⊤ x tt). cring_paths.
  Qed.

  (** [x] times the density of [beta(a, b)] is [a / (a + b)] times that of [beta(a + 1, b)]. *)
  Lemma beta_dens_shift `{lem : ExcludedMiddle} `{ua : Univalence} (ha1 : 0 < a + 1) (x : R)
    : x * beta_dens a b ha hb x = a / (a + b) * beta_dens (a + 1) b ha1 hb x.
  Proof.
    unfold beta_dens. rewrite (beta_succ a b ha hb ha1).
    pose proof (beta_pos a b ha hb) as hB. assert (hab : 0 < a + b) by linarith.
    assert (bn : beta a b ha hb <> 0) by (intro e; rewrite e in hB; exact (Rlt_irrefl _ hB)).
    assert (sh : beta_unit (a + 1) b x = x * beta_unit a b x).
    { unfold unit_cut, beta_integrand. destruct (LEM (unit_open x) _) as [[p q] | p].
      - rewrite !(rind_in unit_open x (p, q)). assert (e : a + 1 - 1 = a) by cring_paths.
        rewrite e, (Rpower_pred x a p). cring_paths.
      - rewrite !(rind_out unit_open x p). cring_paths. }
    rewrite sh.
    pose proof (Rmult_lt_0_compat _ _ (Rdiv_pos _ _ ha hab) hB) as hcB.
    assert (cn : a / (a + b) * beta a b ha hb <> 0)
      by (intro e; rewrite e in hcB; exact (Rlt_irrefl _ hcB)).
    assert (k : a / (a + b) * / (a / (a + b) * beta a b ha hb) = / beta a b ha hb).
    { transitivity (a / (a + b) * / (a / (a + b) * beta a b ha hb)
                    * (beta a b ha hb * / beta a b ha hb)).
      - rewrite (Rinv_l _ bn). cring_paths.
      - transitivity ((a / (a + b) * beta a b ha hb) * / (a / (a + b) * beta a b ha hb)
                      * / beta a b ha hb); [cring_paths |].
        rewrite (Rinv_l _ cn). cring_paths. }
    transitivity (a / (a + b) * / (a / (a + b) * beta a b ha hb) * (x * beta_unit a b x));
      [rewrite k; cring_paths | cring_paths].
  Qed.

  End BetaDensity.

  Theorem beta_dens_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : integral lebesgue (fun x => x * beta_dens a b ha hb x) = a / (a + b).
  Proof.
    assert (ha1 : 0 < a + 1) by linarith.
    rewrite (path_forall _ _ (beta_dens_shift a b ha hb ha1)).
    pose proof (measurable_beta_dens (a + 1) b ha1 hb).
    rewrite (integral_scal lebesgue (a / (a + b)) (beta_dens (a + 1) b ha1 hb)),
      (integral_beta_dens (a + 1) b ha1 hb).
    cring_paths.
  Qed.

End BetaLaw.
