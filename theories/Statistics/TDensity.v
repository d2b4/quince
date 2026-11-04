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
    ©2000–2025), Table A.3, p. 841, read and rendered, for the density.
    This is (d4c) in the route of docs/hints/22-statistics.md.

    Contents:
    1. The square root, measurable
    2. The t density
    3. The t law
    4. Examples

    Layer: Statistics.
    Dependencies: Statistics FDensity, GammaLaw, ChiSquared; Probability
    QuotientMap, NormalDensity, DensityHalfLine, Independence,
    LebesgueExpectation, ProbabilityMeasure; Measure WithDensity,
    Integral, IntegralAdditive, IntegralScaling, IndicatorReal,
    LebesgueContinuous, MeasurableExtended,
    MeasurableReal, MeasurableMap, ProductSigma, ExtendedArith,
    ExtendedReal, ExtendedSeries, SigmaAlgebra, Borel, LebesgueBorel;
    Analysis Sqrt, Exp, Ln, Rpower, Pi, GammaReal, GammaConvex,
    Gaussian; Reals Axioms,
    Derived, Ring, Order, Inequalities; Numbers Linarith; Hierarchy
    Operations, Notations, HPropLattice, Subsets, Projective; HoTT
    Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt Rpower Pi GammaReal GammaConvex Gaussian.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive IntegralScaling
  IndicatorReal WithDensity
  ProductSigma LebesgueContinuous.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  DensityHalfLine NormalDensity QuotientMap.
From Quince.Statistics Require Import GammaLaw ChiSquared FDensity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. The square root, measurable *)

Section SqrtMeasurable.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  (** [√x ≤ t] is [x ≤ t²] for [t ≥ 0] and never holds for [t < 0]. *)
  Lemma measurable_sqrt (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => sqrt (f x)).
  Proof.
    apply measurable_real_of_le. intros t.
    destruct (Rle_lt_dec 0 t) as [ht | ht].
    - refine (measurable_ext (preimage f (ray_le (t * t))) _ _ _ (IsMeasurableMap0 _ (borel_ray_le _))).
      + intros x q; cbn in *. destruct (Rle_lt_dec (f x) 0) as [l | l].
        * assert (s : sqrt (f x) = 0).
          { unfold sqrt. destruct (Rlt_trichotomy 0 (f x)) as [[a | a] | a];
              [destruct (Rlt_not_le _ _ a l) | reflexivity | reflexivity]. }
          rewrite s. exact ht.
        * rewrite <- (sqrt_square t ht). exact (sqrt_le_mono _ _ (Rlt_le_incl _ _ l) q).
      + intros x q; cbn in *. destruct (Rle_lt_dec (f x) 0) as [l | l].
        * pose proof (Rmult_le_pos _ _ ht ht). linarith.
        * rewrite <- (sqrt_sqrt (f x) (Rlt_le_incl _ _ l)).
          pose proof (Rmult_le_compat_l _ _ _ (sqrt_pos (f x)) q).
          pose proof (Rmult_le_compat_r _ _ _ ht q). linarith.
    - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
      intros x q; cbn in q. pose proof (sqrt_pos (f x)). linarith.
  Qed.

End SqrtMeasurable.

(** * 2. The t density *)

Section TDensity.

  Context `{Univalence} `{ExcludedMiddle} (nu : nat) (hnu : 0 < INR nu / 2).

  Lemma t_shape_pos : 0 < (INR nu + 1) / 2.
  Proof. pose proof Rlt_0_1. assert (e : (INR nu + 1) / 2 = INR nu / 2 + / 2) by ring_paths.
    rewrite e. pose proof inv_two_pos. linarith. Qed.

  (** Table A.3's [Γ((ν+1)/2) / (Γ(ν/2) √(νπ)) · (1 + w²/ν)^{-(ν+1)/2}]. *)
  Definition t_dens (w : R) : R
    := gamma ((INR nu + 1) / 2) t_shape_pos / (gamma (INR nu / 2) hnu * sqrt (INR nu * pi))
       * Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2)).

  Lemma t_dens_pos (w : R) : 0 < t_dens w.
  Proof.
    pose proof (gamma_pos _ t_shape_pos). pose proof (gamma_pos _ hnu).
    assert (pn : 0 < INR nu) by linarith.
    pose proof (sqrt_lt_pos _ (Rmult_lt_0_compat _ _ pn pi_pos)).
    unfold t_dens. apply Rmult_lt_0_compat; [| exact (Rpower_pos _ _)].
    apply Rdiv_pos; [assumption |]. apply Rmult_lt_0_compat; assumption.
  Qed.

  (** The rate [(1 + w²/ν)/2] of the gamma law in [v]. *)
  Definition t_rate (w : R) : R := / 2 * (1 + w * w / INR nu).

  Lemma t_rate_pos (w : R) : 0 < t_rate w.
  Proof.
    assert (pn : 0 < INR nu) by linarith.
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr w) (Rlt_le_incl _ _ (Rinv_pos _ pn))).
    unfold t_rate. apply Rmult_lt_0_compat; [exact inv_two_pos |]. linarith.
  Qed.

  (** [φ(w √(v/ν)) f_{χ²_ν}(v) √(v/ν) = t(w) f_{Γ((ν+1)/2, (1+w²/ν)/2)}(v)]. *)
  Lemma t_integrand (w v : R)
    : std_normal (w * sqrt (v / INR nu)) * chi2_dens nu hnu v * sqrt (v / INR nu)
      = t_dens w * gamma_dens ((INR nu + 1) / 2) (t_rate w) t_shape_pos v.
  Proof.
    assert (pn : 0 < INR nu) by linarith.
    pose proof (t_rate_pos w) as hr.
    destruct (Rle_lt_dec v 0) as [hv | hv].
    { unfold chi2_dens. rewrite (gamma_dens_nonpos _ _ hnu inv_two_pos v hv),
        (gamma_dens_nonpos _ _ t_shape_pos hr v hv). ring_paths. }
    pose proof (sqrt_lt_pos _ pn) as sn. pose proof (sqrt_lt_pos _ hv) as sv.
    pose proof (sqrt_lt_pos _ Rlt_0_2) as s2. pose proof sqrt_pi_pos as sp.
    assert (es : sqrt (v / INR nu) = sqrt v / sqrt (INR nu)).
    { apply sqrt_unique; [exact (Rlt_le_incl _ _ (Rdiv_pos _ _ sv sn)) |].
      transitivity (sqrt v * sqrt v / (sqrt (INR nu) * sqrt (INR nu))).
      { field_paths. apply Rlt_Req_neq'; assumption. }
      rewrite (sqrt_sqrt v (Rlt_le_incl _ _ hv)), (sqrt_sqrt _ (Rlt_le_incl _ _ pn)). reflexivity. }
    rewrite es. unfold std_normal. rewrite (normal_formula 0 1 Rlt_0_1).
    unfold chi2_dens. rewrite (gamma_dens_formula _ _ hnu inv_two_pos v hv),
      (gamma_dens_formula _ _ t_shape_pos hr v hv).
    unfold t_dens.
    assert (ex : (w * (sqrt v / sqrt (INR nu)) - 0) * (w * (sqrt v / sqrt (INR nu)) - 0)
                 = w * w * v / INR nu).
    { transitivity (w * w * (sqrt v * sqrt v) / (sqrt (INR nu) * sqrt (INR nu))).
      { field_paths. apply Rlt_Req_neq'; assumption. }
      rewrite (sqrt_sqrt v (Rlt_le_incl _ _ hv)), (sqrt_sqrt _ (Rlt_le_incl _ _ pn)). reflexivity. }
    rewrite ex.
    (* The rate splits the exponential and the power of [(1 + w²/ν)/2]. *)
    assert (e1 : exp (- (t_rate w * v))
                 = exp (- (w * w * v / INR nu) / (2 * (1 * 1))) * exp (- (/ 2 * v))).
    { rewrite <- exp_plus. apply ap. unfold t_rate. field_paths.
      split; apply Rlt_Req_neq'; [exact Rlt_0_2 | exact pn]. }
    assert (hz : 0 < 1 + w * w / INR nu).
    { pose proof (Rmult_le_pos _ _ (Rle_0_sqr w) (Rlt_le_incl _ _ (Rinv_pos _ pn))).
      pose proof Rlt_0_1. linarith. }
    assert (e2 : Rpower (t_rate w) ((INR nu + 1) / 2)
                 = Rpower (/ 2) (INR nu / 2) * Rpower (/ 2) (/ 2)
                   * Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)).
    { unfold t_rate. rewrite (Rpower_mult_base _ _ _ inv_two_pos hz), <- Rpower_plus.
      apply (ap (fun t => Rpower (/ 2) t * _)). ring_paths. }
    assert (e4 : Rpower v ((INR nu + 1) / 2 - 1) = Rpower v (INR nu / 2 - 1) * sqrt v).
    { rewrite (sqrt_exp_ln v hv).
      assert (e : exp (ln v / 2) = Rpower v (/ 2)) by (unfold Rpower; apply ap; ring_paths).
      rewrite e, <- Rpower_plus. apply ap. ring_paths. }
    assert (e5 : Rpower (/ 2) (/ 2) = / sqrt 2).
    { rewrite Rpower_inv_2, (sqrt_exp_ln 2 Rlt_0_2). apply ap. unfold Rpower. apply ap. ring_paths. }
    rewrite e1, e2, e4, e5, (sqrt_mult 2 pi Rlt_0_2 pi_pos), (sqrt_mult _ pi pn pi_pos).
    pose proof (Rpower_pos (1 + w * w / INR nu) ((INR nu + 1) / 2)) as pB.
    assert (eA : Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2))
                 = / Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)).
    { transitivity (Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2))
                    * Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)
                    * / Rpower (1 + w * w / INR nu) ((INR nu + 1) / 2)).
      { field_paths. apply Rlt_Req_neq'; exact pB. }
      rewrite <- Rpower_plus.
      assert (e : - ((INR nu + 1) / 2) + (INR nu + 1) / 2 = 0) by ring_paths.
      rewrite e, Rpower_O. ring_paths. }
    rewrite eA.
    pose proof (gamma_pos _ t_shape_pos). pose proof (gamma_pos _ hnu).
    field_paths. repeat split; apply Rlt_Req_neq'; assumption.
  Qed.

  (** QuotientMap's inner integral at [g(v) = √(v/ν)] is the t density. *)
  Lemma t_quot `{HasTrChoice 0 nat} (w : R)
    : quot_map_dens_e (fun v => sqrt (v / INR nu)) std_normal (chi2_dens nu hnu) w
      = of_real (t_dens w).
  Proof.
    unfold quot_map_dens_e.
    pose proof (Rlt_le_incl _ _ (t_dens_pos w)) as hK.
    transitivity (lintegral lebesgue (fun v => inl (t_dens w; hK)
                    * of_real (gamma_dens ((INR nu + 1) / 2) (t_rate w) t_shape_pos v))).
    { apply lintegral_ext. intros v. rewrite <- of_real_scale. apply ap. exact (t_integrand w v). }
    assert (mg : IsMeasurableMap (fun v => of_real (gamma_dens ((INR nu + 1) / 2) (t_rate w)
                                                    t_shape_pos v)))
      by exact (measurable_of_real _
                  (IsMeasurableMap0 := measurable_gamma_dens _ (t_rate w) t_shape_pos)).
    refine (lintegral_scale lebesgue (t_dens w; hK) _ (IsMeasurableMap0 := mg) @ _).
    rewrite (lintegral_gamma_dens _ _ t_shape_pos (t_rate_pos w)), <- of_real_scale.
    apply ap. cbn. ring_paths.
  Qed.

End TDensity.

(** * 3. The t law *)

#[local] Instance measurable_std_normal_t `{Univalence} `{ExcludedMiddle}
  : IsMeasurableMap std_normal := measurable_f _ continuity_std_normal.

(** [Z/√(V/ν)] has the t density for independent [Z] of law [N(0, 1)]
    and [V] of law [χ²_ν]. Stated outside a section, as [f_law] is. *)
Theorem t_law `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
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
  exact (quotient_map_density P Z V hi (fun v => sqrt (v / INR nu))
           (fun v hv => sqrt_lt_pos _ (Rdiv_pos _ _ hv pn)) mgp std_normal (chi2_dens nu hnu)
           (IsMeasurableMap4 := measurable_gamma_dens _ _ hnu) mXp
           (fun x => Rlt_le_incl _ _ (std_normal_pos x)) (gamma_dens_nonneg _ _ hnu inv_two_pos)
           (gamma_dens_nonpos _ _ hnu inv_two_pos) lZ lV _ (t_quot nu hnu) B mB).
Qed.

(** * 4. Examples *)

Example t_dens_at `{Univalence} `{ExcludedMiddle} (nu : nat) (hnu : 0 < INR nu / 2) (w : R)
  : t_dens nu hnu w
    = gamma ((INR nu + 1) / 2) (t_shape_pos nu hnu) / (gamma (INR nu / 2) hnu * sqrt (INR nu * pi))
      * Rpower (1 + w * w / INR nu) (- ((INR nu + 1) / 2))
  := idpath.

Example t_rate_at `{Univalence} `{ExcludedMiddle} (nu : nat) (w : R)
  : t_rate nu w = / 2 * (1 + w * w / INR nu)
  := idpath.
