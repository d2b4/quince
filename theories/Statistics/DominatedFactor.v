(** The factorisation's converse for a family dominated by a σ-finite
    measure. If a sub-σ-algebra [G] is sufficient for a family of finite
    measures [mu θ] dominated by a σ-finite [ν], there are a measurable
    [h ≥ 0] and, for each member, a [G]-measurable [f_θ ≥ 0] with
    [dP_θ = f_θ · h dν] ([factor_of_sufficient]).

    The Halmos–Savage lemma (Statistics/HalmosSavage) gives members
    [θᵢ] whose common null sets are null for every member. Their
    weighted sum [λ = Σᵢ cᵢ P_θᵢ], [cᵢ = 2⁻⁽ⁱ⁺¹⁾ / (1 + P_θᵢ(X))]
    ([hs_measure], each term the measure with constant density [cᵢ]
    with respect to [P_θᵢ]), is a finite measure dominating the family
    ([hs_measure_finite], [abs_cont_hs]). A version of [P_θ(B | G)]
    lies in [[0, 1]] almost everywhere, so clamping it to [[0, 1]] keeps
    it a version ([cond_exp_clamp], with Probability/NoiseMoment's
    [measurable_unit_clamp]); a clamped common version is a
    version under every term of [λ] (Statistics/DensityVersion's
    [cond_exp_of_density] at a constant density) and, being bounded,
    under [λ] (Measure/MeasureSum's [integral_measure_sum_eq])
    ([cond_exp_hs]). So [G] is sufficient for the family with [λ]
    adjoined, which [λ] dominates, and Statistics/DominatedSufficiency's
    [density_of_sufficient] gives each member a [G]-measurable density
    [f_θ] with respect to [λ] ([density_of_sufficient_hs]). With
    [h = dλ/dν] (Radon–Nikodym), [dP_θ = f_θ h dν].

    Original, following Gentle, Theory of Statistics (the author's PDF,
    © 2000–2025, read 2026-11-01), Theorem 3.1 (p. 222), the
    factorisation theorem for a family dominated by a σ-finite measure,
    whose proof Gentle leaves blank; here [G] is any sub-σ-algebra in
    place of [σ(T)], [f_θ] is [G]-measurable where Gentle's density is
    [g_P(T(x))] for a Borel [g_P] (the two agree for [G = σ(T)] only
    through the Doob–Dynkin lemma, which Quince does not have), and the
    family is assumed nonempty. The route through [λ] is the usual one; its
    attribution to Halmos and Savage (1949) is from memory. The route is
    docs/hints/22-statistics.md, "Sufficiency (b)".

    Contents:
    1. Clamped versions
    2. The Halmos–Savage measure
    3. The converse

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel ExtendedReal
  ExtendedSeries Measure MeasurableReal MeasurableExtended AlmostEverywhere Integral Integrable
  IntegralLinear IntegralAE LpIntegrable IndicatorReal IntegrableSets DominatedConvergence
  IntegralScaling SigmaFinite SigmaFiniteWeight WithDensity MeasureAgree MeasureSum RadonNikodym.
From Quince.Probability Require Import NoiseMoment.
From Quince.Statistics Require Import RaoBlackwell DensityVersion DominatedSufficiency HalmosSavage.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Clamped versions *)

Section Clamp.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
    (sub : forall U, G U -> is_measurable U).

  (** A version of [P(B | G)] lies in [[0, 1]] almost everywhere: its
      integrals over the sets of [G] are those of [1_B], between [0]
      and those of [1]. Clamping it to [[0, 1]] keeps it a version. *)
  Theorem cond_exp_clamp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (B : X -> HProp) (mB : is_measurable B) (k : X -> R)
    (c : IsCondExpOf mu G (rind B) k)
    : IsCondExpOf mu G (rind B) (fun x => clamp 0 1 (k x)).
  Proof.
    destruct c as [[mk ik] ek].
    pose proof (integrable_rind mu B mB (hfin B)).
    pose proof (integrable_const_of_fin mu hfin 1) as i1.
    assert (lo : ae mu (fun x => 0 ≤ k x)).
    { refine (ae_nonneg_of_sets mu G sG sub k mk (fun A gA => _)).
      rewrite <- (ek A gA).
      exact (integral_nonneg mu _
               (fun x => Rmult_le_pos _ _ (rind_nonneg B x) (rind_nonneg A x))). }
    assert (hi : ae mu (fun x => 0 ≤ 1 - k x)).
    { pose proof (@measurable_real_opp X G sG _ _ k mk) as mo.
      refine (ae_nonneg_of_sets mu G sG sub (fun x => 1 - k x)
                (@measurable_real_plus X G sG _ _ _ _ (@measurable_real_const X G sG _ _ 1) mo)
                (fun A gA => _)).
      pose proof (integrable_rind mu A (sub A gA) (hfin A)).
      pose proof (integrable_mult_rind mu k A (sub A gA)).
      pose proof (integrable_mult_rind mu (rind B) A (sub A gA)).
      assert (e : integral mu (fun x => (1 - k x) * rind A x)
                  = integral mu (rind A) - integral mu (fun x => k x * rind A x)).
      { rewrite <- (integral_minus mu _ _). apply ap. apply path_forall. intros x. cring_paths. }
      rewrite e, <- (ek A gA).
      assert (le : integral mu (fun x => rind B x * rind A x) ≤ integral mu (rind A)).
      { refine (integral_mono mu _ _ (fun x => _)).
        pose proof (Rmult_le_compat_r (rind A x) _ _ (rind_nonneg A x) (rind_le_one B x)) as q.
        rewrite Rmult_1_l in q. exact q. }
      linarith. }
    pose proof (measurable_unit_clamp (H := G) (IsSigmaAlgebra0 := sG) k (IsMeasurableMap0 := mk))
      as mc.
    assert (mcX : IsMeasurableMap (fun x => clamp 0 1 (k x)))
      by (intros V mV; exact (sub _ (mc V mV))).
    assert (ae1 : ae_eq mu k (fun x => clamp 0 1 (k x))).
    { refine (ae_mono mu _ _ (fun x p => _) (ae_and mu _ _ lo hi)).
      destruct p as [p q]. exact (clamp_id 0 1 (k x) p ltac:(linarith))^. }
    pose proof (integrable_ae_eq mu k _ ae1) as ic.
    refine ((mc, ic), fun A gA => ek A gA @ integral_ae_eq mu _ _ _).
    exact (ae_mono mu _ _ (fun x p => ap (fun y => y * rind A x) p) ae1).
  Qed.

End Clamp.

(** * 2. The Halmos–Savage measure *)

Section HSMeasure.

  Context {X Th : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : Th -> (X -> HProp) -> ennreal)
    (ths : nat -> Th).

  (** The weight [cᵢ = 2⁻⁽ⁱ⁺¹⁾ / (1 + P_θᵢ(X))], so that [cᵢ P_θᵢ(X) ≤ 2⁻⁽ⁱ⁺¹⁾]. *)
  Definition hs_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : R := sf_half i * / (1 + to_real (mu (ths i) ⊤)).

  Lemma hs_const_pos `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) : 0 < hs_const i.
  Proof.
    pose proof (to_real_nonneg (mu (ths i) ⊤)).
    assert (p : 0 < 1 + to_real (mu (ths i) ⊤)) by (pose proof Rlt_0_1; linarith).
    exact (Rmult_lt_0_compat _ _ (sf_half_pos i) (Rinv_pos _ p)).
  Qed.

  Lemma hs_const_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) : 0 ≤ hs_const i.
  Proof. exact (Rlt_le_incl _ _ (hs_const_pos i)). Qed.

  (** The term [cᵢ P_θᵢ], as the measure with constant density [cᵢ], so
      that it is finite on every set, measurable or not. *)
  Definition hs_term `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) : (X -> HProp) -> ennreal
    := with_density (mu (ths i)) (fun _ => hs_const i).

  Definition hs_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      : (X -> HProp) -> ennreal := measure_sum hs_term.

  Global Instance ismeasure_hs_term `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (i : nat) : IsMeasure (hs_term i)
    := ismeasure_with_density (mu (ths i)) (fun _ => hs_const i).

  Global Instance ismeasure_hs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} : IsMeasure hs_measure := ismeasure_sum hs_term.

  Lemma hs_term_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      (i : nat) (U : X -> HProp) (mU : is_measurable U)
    : hs_term i U = of_real (hs_const i * to_real (mu (ths i) U)).
  Proof.
    pose proof (integrable_rind (mu (ths i)) U mU (hfin (ths i) U)).
    pose proof (measurable_rind U mU).
    unfold hs_term, with_density.
    rewrite (lintegral_integral (mu (ths i)) _
               (fun x => Rmult_le_pos _ _ (hs_const_nonneg i) (rind_nonneg U x))).
    rewrite (integral_scal (mu (ths i)) (hs_const i) (rind U)), (integral_rind (mu (ths i)) U mU).
    reflexivity.
  Qed.

  Lemma hs_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      (i : nat) (U : X -> HProp) : hs_term i U ≤ of_real (sf_half i).
  Proof.
    refine (Overture.transitivity (_ : hs_term i U ≤ hs_term i ⊤) _).
    - apply lintegral_mono. intros x. apply of_real_le. rewrite (rind_in ⊤ x tt).
      exact (Rmult_le_compat_l _ _ _ (hs_const_nonneg i) (rind_le_one U x)).
    - rewrite (hs_term_eq hfin i ⊤ measurable_top). apply of_real_le.
      exact (const_bound _ _ (sf_half_pos i) (to_real_nonneg _)).
  Qed.

  Lemma hs_measure_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      (U : X -> HProp) : hs_measure U ≤ of_real 1.
  Proof.
    apply esum_le. intros N.
    refine (Overture.transitivity (sum_range_mono _ _ (fun i => (hs_term_le hfin) i U) N) _).
    rewrite sum_range_of_real_half. exact (of_real_le _ _ (sf_half_sum_le N)).
  Qed.

  Lemma hs_measure_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      (U : X -> HProp) : hs_measure U <> infty.
  Proof. exact (finite_le _ _ (hs_measure_le hfin U) (of_real_ne_infty 1)). Qed.

  (** A set null for [λ] is null for every [P_θᵢ]. *)
  Lemma hs_null `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      (i : nat) (U : X -> HProp) (mU : is_measurable U) (z : hs_measure U = 0)
    : mu (ths i) U = 0.
  Proof.
    pose proof (abs_cont_sum hs_term i U mU z) as zi. rewrite (hs_term_eq hfin i U mU) in zi.
    pose proof (hs_const_pos i) as cp. pose proof (to_real_nonneg (mu (ths i) U)) as t0.
    pose proof (of_real_eq_zero _ (Rmult_le_pos _ _ (hs_const_nonneg i) t0) zi) as e.
    destruct (Rle_lt_dec (to_real (mu (ths i) U)) 0) as [l | l].
    - exact (to_real_le_zero _ (hfin (ths i) U) l).
    - apply Empty_rec. refine (mult_pos_le_zero _ _ cp l _). rewrite e. exact (Rle_refl 0).
  Qed.

  Context (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
    (sub : forall U, G U -> is_measurable U).

  (** A version with values in [[0, 1]] common to every [P_θᵢ] is a
      version under [λ]: under each term by [cond_exp_of_density] at a
      constant density, and under the sum since it is bounded. *)
  Theorem cond_exp_hs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      (B : X -> HProp) (mB : is_measurable B) (k : X -> R)
    (k0 : forall x, 0 ≤ k x) (k1 : forall x, k x ≤ 1)
    (c : forall i, IsCondExpOf (mu (ths i)) G (rind B) k)
    : IsCondExpOf hs_measure G (rind B) k.
  Proof.
    pose proof (fst (fst (c 0%nat))) as mkG.
    assert (mkX : IsMeasurableMap k) by (intros V mV; exact (sub _ (mkG V mV))).
    pose proof (integrable_const_of_fin hs_measure (hs_measure_finite hfin) 1) as i1.
    pose proof (measurable_rind B mB).
    assert (bd : forall a b : R, 0 ≤ a -> a ≤ 1 -> 0 ≤ b -> b ≤ 1 -> Rabs (a * b) ≤ Rabs 1).
    { intros a b a0 a1 b0 b1. rewrite Rabs_R1, Rabs_pos_eq by exact (Rmult_le_pos _ _ a0 b0).
      pose proof (Rmult_le_compat_l _ _ _ a0 b1) as q. rewrite Rmult_1_r in q. linarith. }
    assert (ik : IsIntegrable hs_measure k).
    { refine (integrable_dominated hs_measure k (fun _ => 1) (fun x => _)).
      rewrite Rabs_R1, (Rabs_pos_eq _ (k0 x)). exact (k1 x). }
    refine ((mkG, ik), fun A gA => _).
    pose proof (measurable_rind A (sub A gA)).
    pose proof (integrable_dominated hs_measure (fun x => rind B x * rind A x) (fun _ => 1)
                  (fun x => bd _ _ (rind_nonneg B x) (rind_le_one B x) (rind_nonneg A x)
                                    (rind_le_one A x))).
    pose proof (integrable_dominated hs_measure (fun x => k x * rind A x) (fun _ => 1)
                  (fun x => bd _ _ (k0 x) (k1 x) (rind_nonneg A x) (rind_le_one A x))).
    refine (integral_measure_sum_eq hs_term _ _ (fun i => _)).
    pose proof (integrable_rind (mu (ths i)) B mB (hfin (ths i) B)).
    pose proof (integrable_ext (mu (ths i)) (fun x => hs_const i * rind B x)
                  (fun x => rind B x * hs_const i)
                  (fun x => Rmult_comm _ _)).
    exact (snd (cond_exp_of_density (mu (ths i)) G sG sub (rind B) k (fun _ => hs_const i)
                  (fun _ => hs_const_nonneg i) (c i) (@measurable_real_const X G sG _ _ _)) A gA).
  Qed.

End HSMeasure.

(** * 3. The converse *)

Section Converse.

  Context `{HasTrChoice 0 nat} {X Th : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : Th -> (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
    (sub : forall U, G U -> is_measurable U).

  (** The family with [λ] adjoined as the member [inr tt]. *)
  Definition hs_family `{lem : ExcludedMiddle} `{ua : Univalence}
      (ths : nat -> Th) (j : sum Th Unit) : (X -> HProp) -> ennreal
    := match j with inl th => mu th | inr _ => hs_measure mu ths end.

  (** For a sufficient [G] and members [θᵢ] whose common null sets are
      null for every member, each member has a [G]-measurable density
      with respect to [λ]: clamped common versions make [G] sufficient
      for the family with [λ] adjoined, which [λ] dominates. *)
  Theorem density_of_sufficient_hs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty) (ths : nat -> Th)
    (hs : forall th U, is_measurable U -> (forall i, mu (ths i) U = 0) -> mu th U = 0)
    (suff : IsSufficientSigma G mu) (th : Th)
    : merely {f : X -> R & (@IsMeasurableMap X R G _ f * (forall x, 0 ≤ f x)
        * (forall B, is_measurable B -> mu th B = with_density (hs_measure mu ths) f B))%type}.
  Proof.
    assert (im : forall j, IsMeasure (hs_family ths j)) by (intros [th' | []]; exact _).
    assert (hf : forall j U, hs_family ths j U <> infty).
    { intros [th' | []] U; [exact (hfin th' U) | exact (hs_measure_finite mu ths hfin U)]. }
    assert (dom : forall j, abs_cont (hs_family ths j) (hs_family ths (inr tt))).
    { intros [th' | []] U mU z;
        [exact (hs th' U mU (fun i => hs_null mu ths hfin i U mU z)) | exact z]. }
    assert (suff' : IsSufficientSigma G (hs_family ths)).
    { intros B mB. pose proof (suff B mB) as c. strip_truncations. destruct c as [k sk].
      apply tr. exists (fun x => clamp 0 1 (k x)). intros [th' | []].
      - exact (cond_exp_clamp (mu th') (hfin th') G sG sub B mB k (sk th')).
      - exact (cond_exp_hs mu ths G sG sub hfin B mB _ (fun x => clamp_lo 0 1 (k x))
                 (fun x => clamp_hi 0 1 (k x) (Rlt_le_incl _ _ Rlt_0_1))
                 (fun i => cond_exp_clamp (mu (ths i)) (hfin (ths i)) G sG sub B mB k
                             (sk (ths i)))). }
    exact (density_of_sufficient (hs_family ths) G sG sub (inr tt) dom hf suff' (inl th)).
  Qed.

  (** Gentle's Theorem 3.1, the converse, with [G] for [σ(T)]: if [G]
      is sufficient for a family dominated by a σ-finite [ν], there is
      a measurable [h ≥ 0] with [dP_θ = f_θ · h dν], [f_θ ≥ 0]
      [G]-measurable, for every member. [h] is [dλ/dν]. *)
  Theorem factor_of_sufficient `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H0 : forall th, IsMeasure (mu th)} (hfin : forall th U, mu th U <> infty)
      `{IsHSet Th} (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu}
    (em : Exhaustion nu) (dom : forall th, abs_cont (mu th) nu) (inh : merely Th)
    (suff : IsSufficientSigma G mu)
    : merely {h : X -> R & (IsMeasurableMap h * (forall x, 0 ≤ h x)
        * (forall th, merely {f : X -> R & (@IsMeasurableMap X R G _ f * (forall x, 0 ≤ f x)
             * (forall B, is_measurable B
                          -> mu th B = with_density nu (fun x => (f x * h x)%hierarchy) B))%type}))
           %type}.
  Proof.
    pose proof (halmos_savage nu em mu (fun th => hfin th ⊤) dom inh) as hs. strip_truncations.
    destruct hs as [ths hs].
    assert (ac : abs_cont (hs_measure mu ths) nu).
    { intros U mU z. unfold hs_measure, measure_sum. refine (_ @ esum_zero). apply ap.
      apply path_forall. intros i. rewrite (hs_term_eq mu ths hfin i U mU), (dom (ths i) U mU z),
        to_real_zero.
      refine (ap of_real _ @ of_real_zero). cring_paths. }
    pose proof (radon_nikodym nu (hs_measure mu ths) em (hs_measure_finite mu ths hfin ⊤) ac) as r.
    strip_truncations. destruct r as [h [[mh h0] eh]].
    apply tr. exists h. refine (mh, h0, fun th => _).
    pose proof (density_of_sufficient_hs hfin ths hs suff th) as d. strip_truncations.
    destruct d as [f [[mfG f0] ef]].
    assert (mf : IsMeasurableMap f) by (intros V mV; exact (sub _ (mfG V mV))).
    apply tr. exists f. refine (mfG, f0, fun B mB => ef B mB @ _).
    pose proof (measurable_density_term f B mB).
    unfold with_density at 1.
    rewrite (lintegral_agree _ _ eh (fun x => of_real (f x * rind B x))),
      (lintegral_with_density nu h h0 (fun x => of_real (f x * rind B x))).
    unfold with_density. apply (ap (lintegral nu)). apply path_forall. intros x.
    rewrite (of_real_mult_nonneg _ _ (h0 x)). apply ap. cring_paths.
  Qed.

End Converse.

Example hs_measure_bot `{lem : ExcludedMiddle} `{ua : Univalence} {X Th : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
  (ths : nat -> Th)
  : hs_measure mu ths ⊥ = 0
  := emeasure_bot (mu := hs_measure mu ths).

Example hs_const_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Th : Type} (mu : Th -> (X -> HProp) -> ennreal)
  (ths : nat -> Th)
  : hs_const mu ths 0 = HalfPow.half_pow 1 * / (1 + to_real (mu (ths 0%nat) ⊤))
  := idpath.

Example hs_family_member `{lem : ExcludedMiddle} `{ua : Univalence} {X Th : Type} `{Measurable X}
  (mu : Th -> (X -> HProp) -> ennreal) (ths : nat -> Th) (th : Th)
  : hs_family mu ths (inl th) = mu th
  := idpath.
