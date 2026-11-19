(** The t density. For independent [Z] of law [N(0, 1)] and [V] of law
    [χ²_ν], [Z/√(V/ν)] has the density

      [Γ((ν+1)/2) / (Γ(ν/2) √(νπ)) · (1 + w²/ν)^{-(ν+1)/2}]

    on the whole line ([t_law]).

    Probability/QuotientMap gives [X/g(Y)] the density
    [w ↦ ∫ f_X(w g(v)) f_Y(v) g(v) dv]. At [g(v) = √(v/ν)], the
    standard normal density and [χ²_ν = Γ(ν/2, 1/2)], the integrand is
    the t density at [w] times the density of
    [Γ((ν+1)/2, (1 + w²/ν)/2)] at [v] ([t_integrand]), whose integral
    is [1]. So the square root is read inside the integrand, and no
    change of variables through it is needed.

    Original, following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Table A.3, p. 841, read and rendered, for the density,
    here for natural [ν] where the table's is a positive real; the
    table's mean and variance are not proved (map row (d4d)).
    This is (d4c) in the route of docs/hints/22-statistics.md.

    Contents:
    1. The t density
    2. The t law
    3. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt Rpower Pi GammaReal GammaConvex Gaussian.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive IntegralScaling
  IndicatorReal WithDensity
  ProductSigma LebesgueContinuous MeasurableSqrt.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  DensityHalfLine NormalDensity QuotientMap.
From Quince.Statistics Require Import GammaLaw ChiSquared.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. The t density *)

Section TDensity.

  Lemma t_shape_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (hnu : 0 < INR nu / 2) : 0 < (INR nu + 1) / 2.
  Proof. pose proof Rlt_0_1. assert (e : (INR nu + 1) / 2 = INR nu / 2 + / 2) by cring_paths.
    rewrite e. pose proof inv_two_pos. linarith. Qed.

  (** Table A.3's [Γ((ν+1)/2) / (Γ(ν/2) √(νπ)) · (1 + w²/ν)^{-(ν+1)/2}]. *)
  Definition t_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (hnu : 0 < INR nu / 2) (w : R) : R
    := gamma ((INR nu + 1) / 2) (t_shape_pos nu hnu) / (gamma (INR nu / 2) hnu * sqrt (INR nu * pi))
       * Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2)).

  Lemma t_dens_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (hnu : 0 < INR nu / 2) (w : R) : 0 < (t_dens nu hnu) w.
  Proof.
    pose proof (gamma_pos _ (t_shape_pos nu hnu)). pose proof (gamma_pos _ hnu).
    assert (pn : 0 < INR nu) by linarith.
    pose proof (sqrt_lt_pos _ (Rmult_lt_0_compat _ _ pn pi_pos)).
    unfold t_dens. apply Rmult_lt_0_compat; [| exact (Rpower_pos _ _)].
    apply Rdiv_pos; [assumption |]. apply Rmult_lt_0_compat; assumption.
  Qed.

  (** The rate [(1 + w²/ν)/2] of the gamma law in [v]. *)
  Definition t_rate `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (w : R) : R := / 2 * (1 + w * w / INR nu).

  Lemma t_rate_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (hnu : 0 < INR nu / 2) (w : R) : 0 < (t_rate nu) w.
  Proof.
    assert (pn : 0 < INR nu) by linarith.
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr w) (Rlt_le_incl _ _ (Rinv_pos _ pn))).
    unfold t_rate. apply Rmult_lt_0_compat; [exact inv_two_pos |]. linarith.
  Qed.

  (** [φ(w √(v/ν)) f_{χ²_ν}(v) √(v/ν) = t(w) f_{Γ((ν+1)/2, (1+w²/ν)/2)}(v)]. *)
  Lemma t_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (hnu : 0 < INR nu / 2) (w v : R)
    : std_normal (w * sqrt (v / INR nu)) * chi2_dens nu hnu v * sqrt (v / INR nu)
      = (t_dens nu hnu) w * gamma_dens ((INR nu + 1) / 2) (t_rate nu w) (t_shape_pos nu hnu) v.
  Proof.
    assert (pn : 0 < INR nu) by linarith.
    pose proof (t_rate_pos nu hnu w) as hr.
    destruct (Rle_lt_dec v 0) as [hv | hv].
    { unfold chi2_dens. rewrite (gamma_dens_nonpos _ _ hnu inv_two_pos v hv),
        (gamma_dens_nonpos _ _ (t_shape_pos nu hnu) hr v hv). cring_paths. }
    pose proof (sqrt_lt_pos _ pn) as sn. pose proof (sqrt_lt_pos _ hv) as sv.
    pose proof (sqrt_lt_pos _ Rlt_0_2) as s2. pose proof sqrt_pi_pos as sp.
    assert (es : sqrt (v / INR nu) = sqrt v / sqrt (INR nu)).
    { apply sqrt_unique; [exact (Rlt_le_incl _ _ (Rdiv_pos _ _ sv sn)) |].
      transitivity (sqrt v * sqrt v / (sqrt (INR nu) * sqrt (INR nu))).
      { cfield_paths. apply Rlt_neq; assumption. }
      rewrite (sqrt_sqrt v (Rlt_le_incl _ _ hv)), (sqrt_sqrt _ (Rlt_le_incl _ _ pn)). reflexivity. }
    rewrite es. unfold std_normal. rewrite (normal_formula 0 1 Rlt_0_1).
    unfold chi2_dens. rewrite (gamma_dens_formula _ _ hnu inv_two_pos v hv),
      (gamma_dens_formula _ _ (t_shape_pos nu hnu) hr v hv).
    unfold t_dens.
    assert (ex : (w * (sqrt v / sqrt (INR nu)) - 0) * (w * (sqrt v / sqrt (INR nu)) - 0)
                 = w * w * v / INR nu).
    { transitivity (w * w * (sqrt v * sqrt v) / (sqrt (INR nu) * sqrt (INR nu))).
      { cfield_paths. apply Rlt_neq; assumption. }
      rewrite (sqrt_sqrt v (Rlt_le_incl _ _ hv)), (sqrt_sqrt _ (Rlt_le_incl _ _ pn)). reflexivity. }
    rewrite ex.
    (* The rate splits the exponential and the power of [(1 + w²/ν)/2]. *)
    assert (e1 : exp (- (t_rate nu w * v))
                 = exp (- (w * w * v / INR nu) / (2 * (1 * 1))) * exp (- (/ 2 * v))).
    { rewrite <- exp_plus. apply ap. unfold t_rate. cfield_paths.
      split; apply Rlt_neq; [exact Rlt_0_2 | exact pn]. }
    assert (hz : 0 < 1 + w * w / INR nu).
    { pose proof (Rmult_le_pos _ _ (Rle_0_sqr w) (Rlt_le_incl _ _ (Rinv_pos _ pn))).
      pose proof Rlt_0_1. linarith. }
    assert (e2 : Rpower (t_rate nu w) ((INR nu + 1) / 2)
                 = Rpower (/ 2) (INR nu / 2) * Rpower (/ 2) (/ 2)
                   * Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)).
    { unfold t_rate. rewrite (Rpower_mult_base _ _ _ inv_two_pos hz), <- Rpower_plus.
      apply (ap (fun t => Rpower (/ 2) t * _)). cring_paths. }
    assert (e4 : Rpower v ((INR nu + 1) / 2 - 1) = Rpower v (INR nu / 2 - 1) * sqrt v).
    { rewrite (sqrt_exp_ln v hv).
      assert (e : exp (ln v / 2) = Rpower v (/ 2)) by (unfold Rpower; apply ap; cring_paths).
      rewrite e, <- Rpower_plus. apply ap. cring_paths. }
    assert (e5 : Rpower (/ 2) (/ 2) = / sqrt 2).
    { rewrite (Rpower_inv_base 2 _ Rlt_0_2), (sqrt_exp_ln 2 Rlt_0_2). apply ap. unfold Rpower. apply ap. cring_paths. }
    rewrite e1, e2, e4, e5, (sqrt_mult 2 pi Rlt_0_2 pi_pos), (sqrt_mult _ pi pn pi_pos).
    pose proof (Rpower_pos (1 + w * w / INR nu) ((INR nu + 1) / 2)) as pB.
    assert (eA : Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2))
                 = / Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)).
    { transitivity (Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2))
                    * Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)
                    * / Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)).
      { cfield_paths. apply Rlt_neq; exact pB. }
      rewrite <- Rpower_plus.
      assert (e : - ((INR nu + 1) / 2) + (INR nu + 1) / 2 = 0) by cring_paths.
      rewrite e, Rpower_O. cring_paths. }
    rewrite eA.
    pose proof (gamma_pos _ (t_shape_pos nu hnu)). pose proof (gamma_pos _ hnu).
    cfield_paths. repeat split; apply Rlt_neq; assumption.
  Qed.

  (** QuotientMap's inner integral at [g(v) = √(v/ν)] is the t density. *)
  Lemma t_quot `{lem : ExcludedMiddle} `{ua : Univalence}
      (nu : nat) (hnu : 0 < INR nu / 2) `{HasTrChoice 0 nat} (w : R)
    : quot_map_dens_e (fun v => sqrt (v / INR nu)) std_normal (chi2_dens nu hnu) w
      = of_real (t_dens nu hnu w).
  Proof.
    unfold quot_map_dens_e.
    pose proof (Rlt_le_incl _ _ (t_dens_pos nu hnu w)) as hK.
    transitivity (lintegral lebesgue (fun v => inl (t_dens nu hnu w; hK)
                    * of_real (gamma_dens ((INR nu + 1) / 2) (t_rate nu w) (t_shape_pos nu hnu) v))).
    { apply lintegral_ext. intros v. rewrite <- of_real_scale. apply ap. exact (t_integrand nu hnu w v). }
    assert (mg : IsMeasurableMap (fun v => of_real (gamma_dens ((INR nu + 1) / 2) (t_rate nu w)
                                                    (t_shape_pos nu hnu) v)))
      by exact (measurable_of_real _
                  (IsMeasurableMap0 := measurable_gamma_dens _ (t_rate nu w) (t_shape_pos nu hnu))).
    refine (lintegral_scale lebesgue (t_dens nu hnu w; hK) _ (IsMeasurableMap0 := mg) @ _).
    rewrite (lintegral_gamma_dens _ _ (t_shape_pos nu hnu) (t_rate_pos nu hnu w)), <- of_real_scale.
    apply ap. cbn. cring_paths.
  Qed.

End TDensity.

(** * 2. The t law *)

#[local] Instance measurable_std_normal_t `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsMeasurableMap std_normal := measurable_f _ continuity_std_normal.

(** [Z/√(V/ν)] has the t density for independent [Z] of law [N(0, 1)]
    and [V] of law [χ²_ν]. Stated outside a section, as [f_law] is. *)
Theorem t_law `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
  (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P} (nu : nat) (hnu : 0 < INR nu / 2)
  (Z V : Ω -> R) `{!IsMeasurableMap Z} `{!IsMeasurableMap V} (hi : IndependentRV P Z V)
  (lZ : forall E, is_measurable E -> pmeasure P (preimage Z E) = with_density lebesgue std_normal E)
  (lV : forall E, is_measurable E -> pmeasure P (preimage V E) = with_density lebesgue (chi2_dens nu hnu) E)
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => Z x / sqrt (V x / INR nu)) B)
    = with_density lebesgue (t_dens nu hnu) B.
Proof.
  assert (pn : 0 < INR nu) by linarith.
  assert (mg : IsMeasurableMap (fun v : R => sqrt (v / INR nu))).
  { pose proof (measurable_real_mult (X := R) idmap (fun _ => / INR nu)).
    exact (measurable_sqrt (fun v : R => v / INR nu)). }
  assert (mgp : IsMeasurableMap (fun p : R * R => sqrt (fst p / INR nu))).
  { pose proof (measurable_real_mult (X := R * R) fst (fun _ => / INR nu)
                  (IsMeasurableMap0 := measurable_fst)).
    exact (measurable_sqrt (fun p : R * R => fst p / INR nu)). }
  assert (mXp : IsMeasurableMap (fun p : R * R => std_normal (sqrt (fst p / INR nu) * snd p))).
  { pose proof (measurable_real_mult (X := R * R) (fun p => sqrt (fst p / INR nu)) snd
                  (IsMeasurableMap1 := measurable_snd)).
    exact (measurable_compose (fun p : R * R => sqrt (fst p / INR nu) * snd p) std_normal). }
  exact (quotient_map_density P Z V (fun v => sqrt (v / INR nu))
           (fun v hv => sqrt_lt_pos _ (Rdiv_pos _ _ hv pn)) std_normal (chi2_dens nu hnu)
           (fun x => Rlt_le_incl _ _ (std_normal_pos x)) (gamma_dens_nonneg _ _ hnu inv_two_pos)
           (gamma_dens_nonpos _ _ hnu inv_two_pos) hi mgp
           (IsMeasurableMap4 := measurable_gamma_dens _ _ hnu) mXp lZ lV _ (t_quot nu hnu) B mB).
Qed.

(** * 3. Examples *)

Example t_dens_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (nu : nat) (hnu : 0 < INR nu / 2) (w : R)
  : t_dens nu hnu w
    = gamma ((INR nu + 1) / 2) (t_shape_pos nu hnu) / (gamma (INR nu / 2) hnu * sqrt (INR nu * pi))
      * Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2))
  := idpath.

Example t_rate_at `{lem : ExcludedMiddle} `{ua : Univalence} (nu : nat) (w : R)
  : t_rate nu w = / 2 * (1 + w * w / INR nu)
  := idpath.
