(** The F density. A random variable of law [Γ(a, b)], the law with
    density [b^a x^{a-1} e^{-bx} / Γ(a)] on [x > 0], divided by [c > 0]
    has law [Γ(a, bc)] ([gamma_law_div]). For independent [X] of law
    [Γ(a₁, b₁)] and [Y] of law [Γ(a₂, b₂)], [X/Y] has the density
    [b₁^{a₁} b₂^{a₂} Γ(a₁+a₂) / (Γ(a₁) Γ(a₂)) · w^{a₁-1} / (b₁w + b₂)^{a₁+a₂}]
    on [w > 0] ([gamma_ratio_law]). For independent [Y₁] of law [χ²_m]
    and [Y₂] of law [χ²_n], [χ²_k = Γ(k/2, 1/2)], so
    [(Y₁/m)/(Y₂/n)] has the F density with [m] and [n] degrees of freedom
    ([f_law]),
    [m^{m/2} n^{n/2} Γ((m+n)/2) / (Γ(m/2) Γ(n/2)) · f^{m/2-1} / (n + mf)^{(m+n)/2}]
    on [f > 0] ([f_dens_formula]).

    For [w > 0] the integrand [f_X(wv) f_Y(v) v] of
    Probability/QuotientDensity's [quotient_law] is [K(w)] times the
    density of [Γ(a₁+a₂, b₁w + b₂)] at [v] ([gamma_ratio_integrand]), whose
    integral is [1]; for [w ≤ 0] it vanishes. [f_law] reads the F
    statistic as [(Y₁/(m/n))/Y₂], the same function since [/0 = 0], so
    that only the numerator is rescaled.

    Original, following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Example 1.15 and (1.131), p. 60, which find the density
    of [Y₁/Y₂] by the change of variables [z = (w+1)v], and Table A.3,
    p. 841, for the F density, all read and rendered. Table A.3 prints
    [Γ(ν₁ + ν₂)] in the numerator; the derivation gives
    [Γ((ν₁ + ν₂)/2)]. This is (d4b) in the route of
    docs/hints/22-statistics.md.

    Contents:
    1. Gamma densities at zero and under dilation
    2. Dividing a gamma variable by a constant
    3. The quotient of two gamma variables
    4. The F density
    5. Examples

    Layer: Statistics.
    Dependencies: Statistics GammaLaw, ChiSquared; Probability
    QuotientDensity, DensityHalfLine, Independence, LebesgueExpectation,
    ProbabilityMeasure; Measure WithDensity, Integral, IntegralAdditive,
    IntegralScaling, IndicatorReal, MeasurableReal, MeasurableMap,
    MeasurableConst, ProductSigma, ExtendedArith, ExtendedReal,
    ExtendedSeries, SigmaAlgebra, Borel, LebesgueBorel; Analysis Exp,
    Rpower, GammaReal, GammaConvex; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy Operations, Notations,
    HPropLattice, Subsets, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Rpower GammaReal GammaConvex.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith LebesgueBorel MeasurableReal MeasurableExtended MeasurableConst Integral IntegralAdditive
  IntegralScaling IndicatorReal WithDensity ProductSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  DensityHalfLine QuotientDensity.
From Quince.Statistics Require Import GammaLaw ChiSquared.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Gamma densities at zero and under dilation *)

Section GammaFacts.

  Context `{Univalence} `{ExcludedMiddle}.

  Lemma gamma_dens_nonpos (a b : R) (ha : 0 < a) (hb : 0 < b) (x : R) (hx : x ≤ 0)
    : gamma_dens a b ha x = 0.
  Proof.
    unfold gamma_dens, half_line.
    assert (n : ~ (level_gt (fun y => y) 0 (b * x))).
    { intros p. cbn in p. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hb) hx) as q.
      assert (e : b * 0 = 0) by ring_paths. rewrite e in q.
      exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ p q)). }
    rewrite (rind_out _ _ n). ring_paths.
  Qed.

  (** [c f_{Γ(a,b)}(cx) = f_{Γ(a,bc)}(x)]. *)
  Lemma gamma_dens_dilate (a b c : R) (ha : 0 < a) (x : R)
    : gamma_dens a b ha (c * x) * c = gamma_dens a (b * c) ha x.
  Proof.
    unfold gamma_dens.
    assert (e : b * (c * x) = b * c * x) by ring_paths. rewrite e. ring_paths.
  Qed.

End GammaFacts.

(** * 2. Dividing a gamma variable by a constant *)

Section GammaDiv.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}.

  Local Notation mu := (pmeasure P).

  (** [Y/c] has law [Γ(a, bc)] when [Y] has law [Γ(a, b)]. *)
  Theorem gamma_law_div (a b : R) (ha : 0 < a) (hb : 0 < b) (Y : Ω -> R)
    (hY : forall E, is_measurable E -> mu (preimage Y E) = with_density lebesgue (gamma_dens a b ha) E)
    (c : R) (hc : 0 < c) (E : R -> HProp) (mE : is_measurable E)
    : mu (preimage (fun x => Y x / c) E) = with_density lebesgue (gamma_dens a (b * c) ha) E.
  Proof.
    change (mu (preimage (fun x => Y x / c) E)) with (mu (preimage Y (fun y => E (y / c)))).
    assert (mEc : is_measurable (fun y => E (y / c))).
    { pose proof (measurable_real_mult (X := R) idmap (fun _ => / c)) as m. exact (m E mE). }
    rewrite (hY _ mEc), <- (ennreal_mult_one_l (with_density lebesgue (gamma_dens a b ha) _)),
      <- of_real_one.
    rewrite (section_quotient (gamma_dens a b ha) (IsMeasurableMap0 := measurable_gamma_dens a b ha)
               (gamma_dens_nonneg a b ha hb) 1 (Rlt_le_incl _ _ Rlt_0_1) c hc E mEc).
    rewrite with_density_at. apply lintegral_ext. intros w.
    rewrite <- of_real_rind, (of_real_mult_nonneg _ _
      (Rmult_le_pos _ _ (gamma_dens_nonneg a b ha hb _)
         (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ hc)))).
    apply ap. rewrite <- (gamma_dens_dilate a b c ha w). ring_paths.
  Qed.

End GammaDiv.

(** * 3. The quotient of two gamma variables *)

Section GammaRatio.

  Context `{Univalence} `{ExcludedMiddle} (a1 b1 a2 b2 : R) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (ha : 0 < a1 + a2) (hb1 : 0 < b1) (hb2 : 0 < b2).

  (** [K(w) = b₁^{a₁} b₂^{a₂} Γ(a₁+a₂)/(Γ(a₁)Γ(a₂)) · w^{a₁-1} / (b₁w + b₂)^{a₁+a₂}]. *)
  Definition gamma_ratio_const (w : R) : R
    := Rpower b1 a1 * Rpower b2 a2 * gamma (a1 + a2) ha / (gamma a1 ha1 * gamma a2 ha2)
       * Rpower w (a1 - 1) / Rpower (b1 * w + b2) (a1 + a2).

  (** The density of the quotient, [K(w)] on [w > 0] and [0] elsewhere. *)
  Definition gamma_ratio_dens (w : R) : R := half_line gamma_ratio_const w.

  (** For [w > 0], [f_X(wv) f_Y(v) v = K(w) f_{Γ(a₁+a₂, b₁w+b₂)}(v)]. *)
  Lemma gamma_ratio_integrand (w : R) (hw : 0 < w) (v : R)
    : gamma_dens a1 b1 ha1 (w * v) * gamma_dens a2 b2 ha2 v * v
      = gamma_ratio_const w * gamma_dens (a1 + a2) (b1 * w + b2) ha v.
  Proof.
    assert (hc : 0 < b1 * w + b2) by (pose proof (Rmult_lt_0_compat _ _ hb1 hw); linarith).
    destruct (Rle_lt_dec v 0) as [hv | hv].
    { rewrite (gamma_dens_nonpos a2 b2 ha2 hb2 v hv), (gamma_dens_nonpos (a1 + a2) _ ha hc v hv).
      ring_paths. }
    pose proof (Rmult_lt_0_compat _ _ hw hv) as hwv.
    rewrite (gamma_dens_formula a1 b1 ha1 hb1 _ hwv), (gamma_dens_formula a2 b2 ha2 hb2 _ hv),
      (gamma_dens_formula (a1 + a2) _ ha hc _ hv).
    unfold gamma_ratio_const. rewrite (Rpower_mult_base _ _ _ hw hv).
    assert (e2 : Rpower v (a1 + a2 - 1) = Rpower v (a1 - 1) * Rpower v (a2 - 1) * v).
    { refine (_ @ ap (fun t => Rpower v (a1 - 1) * Rpower v (a2 - 1) * t) (Rpower_1 v hv)).
      rewrite <- !Rpower_plus. apply ap. ring_paths. }
    assert (e3 : exp (- ((b1 * w + b2) * v)) = exp (- (b1 * (w * v))) * exp (- (b2 * v))).
    { rewrite <- exp_plus. apply ap. ring_paths. }
    rewrite e2, e3.
    pose proof (gamma_pos a1 ha1). pose proof (gamma_pos a2 ha2). pose proof (gamma_pos _ ha).
    pose proof (Rpower_pos (b1 * w + b2) (a1 + a2)).
    field_paths. repeat split; apply Rlt_Req_neq'; assumption.
  Qed.

  Lemma gamma_ratio_const_pos (w : R) : 0 < gamma_ratio_const w.
  Proof.
    unfold gamma_ratio_const.
    pose proof (gamma_pos a1 ha1) as g1. pose proof (gamma_pos a2 ha2) as g2.
    pose proof (gamma_pos _ ha) as g.
    apply Rdiv_pos; [| exact (Rpower_pos _ _)].
    apply Rmult_lt_0_compat; [| exact (Rpower_pos _ _)].
    apply Rdiv_pos; [| exact (Rmult_lt_0_compat _ _ g1 g2)].
    apply Rmult_lt_0_compat; [| exact g].
    exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (Rpower_pos _ _)).
  Qed.

  Lemma gamma_ratio_dens_nonneg (w : R) : 0 ≤ gamma_ratio_dens w.
  Proof.
    exact (Rmult_le_pos _ _ (rind_nonneg _ w) (Rlt_le_incl _ _ (gamma_ratio_const_pos w))).
  Qed.

  (** QuotientDensity's inner integral at two gamma densities is the
      density of the quotient. *)
  Lemma gamma_ratio_quot `{HasTrChoice 0 nat} (w : R)
    : quot_dens_e (gamma_dens a1 b1 ha1) (gamma_dens a2 b2 ha2) w = of_real (gamma_ratio_dens w).
  Proof.
    unfold quot_dens_e, gamma_ratio_dens, half_line.
    destruct (Rle_lt_dec w 0) as [hw | hw].
    - assert (n : ~ (level_gt (fun y => y) 0 w)).
      { intros p. cbn in p. exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ p hw)). }
      assert (e0 : rind (level_gt (fun y => y) 0) w * gamma_ratio_const w = 0)
        by (rewrite (rind_out _ _ n); ring_paths).
      rewrite e0, of_real_zero.
      refine (_ @ lintegral_zero lebesgue). apply lintegral_ext. intros v.
      destruct (Rle_lt_dec v 0) as [hv | hv].
      + rewrite (gamma_dens_nonpos a2 b2 ha2 hb2 v hv), <- of_real_zero. apply ap. ring_paths.
      + assert (hwv : w * v ≤ 0).
        { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hv) hw) as q.
          assert (e : 0 * v = 0) by ring_paths. rewrite e in q. exact q. }
        rewrite (gamma_dens_nonpos a1 b1 ha1 hb1 _ hwv), <- of_real_zero. apply ap. ring_paths.
    - assert (hc : 0 < b1 * w + b2) by (pose proof (Rmult_lt_0_compat _ _ hb1 hw); linarith).
      pose proof (Rlt_le_incl _ _ (gamma_ratio_const_pos w)) as hK.
      rewrite (rind_in (level_gt (fun y => y) 0) w hw).
      transitivity (lintegral lebesgue (fun v => inl (gamma_ratio_const w; hK)
                                               * of_real (gamma_dens (a1 + a2) (b1 * w + b2) ha v))).
      { apply lintegral_ext. intros v. rewrite <- of_real_scale. apply ap.
        exact (gamma_ratio_integrand w hw v). }
      assert (mg : IsMeasurableMap (fun v => of_real (gamma_dens (a1 + a2) (b1 * w + b2) ha v)))
        by exact (measurable_of_real _
                    (IsMeasurableMap0 := measurable_gamma_dens (a1 + a2) (b1 * w + b2) ha)).
      refine (lintegral_scale lebesgue (gamma_ratio_const w; hK) _ (IsMeasurableMap0 := mg) @ _).
      rewrite (lintegral_gamma_dens (a1 + a2) (b1 * w + b2) ha hc), <- of_real_scale.
      apply ap. cbn. ring_paths.
  Qed.

End GammaRatio.

(** * 4. The F density *)

Section FLaw.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}.

  Local Notation mu := (pmeasure P).

  (** [X/Y] for independent [X] of law [Γ(a₁, b₁)] and [Y] of law
      [Γ(a₂, b₂)]. *)
  Theorem gamma_ratio_law (a1 b1 a2 b2 : R) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha : 0 < a1 + a2)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (X Y : Ω -> R) `{!IsMeasurableMap X} `{!IsMeasurableMap Y}
    (hi : IndependentRV P X Y)
    (lX : forall E, is_measurable E -> mu (preimage X E) = with_density lebesgue (gamma_dens a1 b1 ha1) E)
    (lY : forall E, is_measurable E -> mu (preimage Y E) = with_density lebesgue (gamma_dens a2 b2 ha2) E)
    (B : R -> HProp) (mB : is_measurable B)
    : mu (preimage (fun x => X x / Y x) B)
      = with_density lebesgue (gamma_ratio_dens a1 b1 a2 b2 ha1 ha2 ha) B.
  Proof.
    pose proof (measurable_real_mult (X := R * R) fst snd (IsMeasurableMap0 := measurable_fst)
                  (IsMeasurableMap1 := measurable_snd)).
    (* A fresh instance of [measurable_gamma_dens] for the product. *)
    assert (mXp : IsMeasurableMap (fun p : R * R => gamma_dens a1 b1 ha1 (fst p * snd p)))
      by exact (measurable_compose (fun p : R * R => fst p * snd p) (gamma_dens a1 b1 ha1)
                  (IsMeasurableMap1 := measurable_gamma_dens a1 b1 ha1)).
    exact (quotient_density P X Y hi (gamma_dens a1 b1 ha1) (gamma_dens a2 b2 ha2)
             (IsMeasurableMap2 := measurable_gamma_dens a1 b1 ha1)
             (IsMeasurableMap3 := measurable_gamma_dens a2 b2 ha2) mXp
             (gamma_dens_nonneg a1 b1 ha1 hb1) (gamma_dens_nonneg a2 b2 ha2 hb2)
             (gamma_dens_nonpos a2 b2 ha2 hb2) lX lY _
             (gamma_ratio_quot a1 b1 a2 b2 ha1 ha2 ha hb1 hb2) B mB).
  Qed.

End FLaw.

(** The F density with [m] and [n] degrees of freedom: the quotient
    density at [Γ(m/2, m/(2n))] and [Γ(n/2, 1/2)], the laws of [Y₁/(m/n)]
    and [Y₂]. *)
Definition f_dens `{Univalence} `{ExcludedMiddle} (m n : nat) (hm : 0 < INR m / 2)
  (hn : 0 < INR n / 2) (hmn : 0 < INR m / 2 + INR n / 2) : R -> R
  := gamma_ratio_dens (INR m / 2) (/ 2 * (INR m / INR n)) (INR n / 2) (/ 2) hm hn hmn.

(** [(Y₁/m)/(Y₂/n)] has the F density for independent [Y₁] of law
    [χ²_m] and [Y₂] of law [χ²_n].  Stated outside a section so that the
    universe of [Ω]'s events stays free (see the pitfall of 2026-11-04). *)
Theorem f_law `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
  (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P} (m n : nat) (hm : 0 < INR m / 2)
  (hn : 0 < INR n / 2) (hmn : 0 < INR m / 2 + INR n / 2) (Y1 Y2 : Ω -> R)
  `{!IsMeasurableMap Y1} `{!IsMeasurableMap Y2} (hi : IndependentRV P Y1 Y2)
  (l1 : forall E, is_measurable E -> pmeasure P (preimage Y1 E) = with_density lebesgue (chi2_dens m hm) E)
  (l2 : forall E, is_measurable E -> pmeasure P (preimage Y2 E) = with_density lebesgue (chi2_dens n hn) E)
  (B : R -> HProp) (mB : is_measurable B)
  : pmeasure P (preimage (fun x => (Y1 x / INR m) / (Y2 x / INR n)) B)
    = with_density lebesgue (f_dens m n hm hn hmn) B.
Proof.
  assert (pm : 0 < INR m) by linarith.
  assert (pn : 0 < INR n) by linarith.
  assert (pc : 0 < INR m / INR n) by exact (Rdiv_pos _ _ pm pn).
  (* With [/ 0 = 0], [(Y₁/m)/(Y₂/n) = (Y₁/(m/n))/Y₂] everywhere; scaling
     the denominator instead clashes in universes with [gamma_ratio_law]. *)
  assert (e : (fun x => (Y1 x / INR m) / (Y2 x / INR n)) = (fun x => (Y1 x / (INR m / INR n)) / Y2 x)).
  { apply path_forall; intros x.
    destruct (LEM (Y2 x = 0) _) as [z | z].
    - rewrite z. assert (e0 : 0 / INR n = 0) by ring_paths. rewrite e0, Rinv_0. ring_paths.
    - field_paths.
      repeat split; first [exact (neq_not_Req _ _ z) | apply Rlt_Req_neq'; assumption]. }
  rewrite e.
  pose proof (measurable_real_mult Y1 (fun _ => / (INR m / INR n))).
  assert (hi' : IndependentRV P (fun x => Y1 x / (INR m / INR n)) Y2).
  { intros A C mA mC.
    pose proof (measurable_real_mult (X := R) idmap (fun _ => / (INR m / INR n))) as m1.
    exact (hi (fun y => A (y / (INR m / INR n))) C (m1 A mA) mC). }
  exact (gamma_ratio_law P (INR m / 2) (/ 2 * (INR m / INR n)) (INR n / 2) (/ 2) hm hn hmn
    (Rmult_lt_0_compat _ _ inv_two_pos pc) inv_two_pos
    (fun x => Y1 x / (INR m / INR n)) Y2 hi'
    (gamma_law_div P (INR m / 2) (/ 2) hm inv_two_pos Y1 l1 (INR m / INR n) pc) l2 B mB).
Qed.

(** Table A.3's form, with [Γ((m+n)/2)]. *)
Lemma f_dens_formula `{Univalence} `{ExcludedMiddle} (m n : nat) (hm : 0 < INR m / 2)
  (hn : 0 < INR n / 2) (hmn : 0 < INR m / 2 + INR n / 2) (f : R) (hf : 0 < f)
  : f_dens m n hm hn hmn f
    = Rpower (INR m) (INR m / 2) * Rpower (INR n) (INR n / 2)
      * gamma (INR m / 2 + INR n / 2) hmn / (gamma (INR m / 2) hm * gamma (INR n / 2) hn)
      * Rpower f (INR m / 2 - 1) / Rpower (INR n + INR m * f) (INR m / 2 + INR n / 2).
Proof.
  assert (pm : 0 < INR m) by linarith.
  assert (pn : 0 < INR n) by linarith.
  assert (pk : 0 < / 2 * / INR n) by exact (Rdiv_pos _ _ inv_two_pos pn).
  assert (pnf : 0 < INR n + INR m * f) by (pose proof (Rmult_lt_0_compat _ _ pm hf); linarith).
  pose proof Rlt_0_2 as p2.
  unfold f_dens, gamma_ratio_dens, half_line.
  rewrite (rind_in (level_gt (fun y => y) 0) f hf).
  unfold gamma_ratio_const.
  (* Factor [k = 1/(2n)] out of each base. *)
  assert (r1 : Rpower (/ 2 * (INR m / INR n)) (INR m / 2)
               = Rpower (/ 2 * / INR n) (INR m / 2) * Rpower (INR m) (INR m / 2)).
  { rewrite <- (Rpower_mult_base _ _ _ pk pm). apply (ap (fun t => Rpower t _)). ring_paths. }
  assert (r2 : Rpower (/ 2) (INR n / 2)
               = Rpower (/ 2 * / INR n) (INR n / 2) * Rpower (INR n) (INR n / 2)).
  { rewrite <- (Rpower_mult_base _ _ _ pk pn). apply (ap (fun t => Rpower t _)).
    field_paths. repeat split; apply Rlt_Req_neq'; assumption. }
  assert (r3 : Rpower (/ 2 * (INR m / INR n) * f + / 2) (INR m / 2 + INR n / 2)
               = Rpower (/ 2 * / INR n) (INR m / 2) * Rpower (/ 2 * / INR n) (INR n / 2)
                 * Rpower (INR n + INR m * f) (INR m / 2 + INR n / 2)).
  { rewrite <- Rpower_plus, <- (Rpower_mult_base _ _ _ pk pnf). apply (ap (fun t => Rpower t _)).
    field_paths. repeat split; apply Rlt_Req_neq'; assumption. }
  rewrite r1, r2, r3.
  pose proof (gamma_pos _ hm). pose proof (gamma_pos _ hn).
  pose proof (Rpower_pos (/ 2 / INR n) (INR m / 2)). pose proof (Rpower_pos (/ 2 / INR n) (INR n / 2)).
  pose proof (Rpower_pos (INR n + INR m * f) (INR m / 2 + INR n / 2)).
  field_paths. repeat split; apply Rlt_Req_neq'; assumption.
Qed.

(** * 5. Examples *)

Example gamma_ratio_const_at `{Univalence} `{ExcludedMiddle} (a1 b1 a2 b2 : R) (ha1 : 0 < a1)
  (ha2 : 0 < a2) (ha : 0 < a1 + a2) (w : R)
  : gamma_ratio_const a1 b1 a2 b2 ha1 ha2 ha w
    = Rpower b1 a1 * Rpower b2 a2 * gamma (a1 + a2) ha / (gamma a1 ha1 * gamma a2 ha2)
      * Rpower w (a1 - 1) / Rpower (b1 * w + b2) (a1 + a2)
  := idpath.

Example gamma_ratio_dens_at `{Univalence} `{ExcludedMiddle} (a1 b1 a2 b2 : R) (ha1 : 0 < a1)
  (ha2 : 0 < a2) (ha : 0 < a1 + a2) (w : R)
  : gamma_ratio_dens a1 b1 a2 b2 ha1 ha2 ha w
    = rind (level_gt (fun y => y) 0) w * gamma_ratio_const a1 b1 a2 b2 ha1 ha2 ha w
  := idpath.

Example f_dens_at `{Univalence} `{ExcludedMiddle} (m n : nat) (hm : 0 < INR m / 2)
  (hn : 0 < INR n / 2) (hmn : 0 < INR m / 2 + INR n / 2) (f : R)
  : f_dens m n hm hn hmn f
    = gamma_ratio_dens (INR m / 2) (/ 2 * (INR m / INR n)) (INR n / 2) (/ 2) hm hn hmn f
  := idpath.
