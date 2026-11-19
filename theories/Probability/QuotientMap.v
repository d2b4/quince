(** The density of [X/g(Y)] for independent random variables [X] and
    [Y] with densities, where [f_Y] vanishes on [(-∞, 0]] and [g > 0] on
    [(0, ∞)]: for every Borel set [B],
    [P(X/g(Y) ∈ B) = ∫_B ∫ f_X(w g(v)) f_Y(v) g(v) dv dw]
    ([quotient_map_law]), so [X/g(Y)] has the density
    [w ↦ ∫ f_X(w g(v)) f_Y(v) g(v) dv] wherever that integral is finite
    ([quotient_map_density]). At [g v = v] this is
    Probability/QuotientDensity's [quotient_law]; at [g v = √(v/ν)] it
    gives the t density (Statistics/TDensity) without a change of
    variables through the square root.

    The proof is [quotient_law]'s, read at the pair [(g(Y), X)]:
    QuotientDensity's [quot_pair_law] gives [P(X/g(Y) ∈ B)] as a product
    measure, the law of [g(Y)] is the image of [Y]'s law under [g]
    (Measure/ChangeOfVariables' [lintegral_pushforward]), the [X]-measure
    of each section is a dilation ([section_quotient]), and Tonelli
    integrates over [v] first ([swap_quotient_map]). As in
    [swap_quotient], the measurability of [(v, w) ↦ f_X(g(v) w)] and
    [(v, w) ↦ g(v)] on [R × R] are hypotheses of their own.

    Original, following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), (1.130), p. 60, as QuotientDensity does. This is (d4c)
    in the route of docs/hints/22-statistics.md.

    Contents:
    1. Tonelli
    2. The law of [X/g(Y)]
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Measure Require Import ExtendedArith ExtendedReal ExtendedSeries SigmaAlgebra MeasurableMap Borel
  MeasurableReal MeasurableExtended Measure Integrable IndicatorReal Integral IntegralScaling
  ChangeOfVariables MeasureAgree WithDensity ProductSigma ProductMeasure Tonelli LebesgueVec
  LebesgueBorel IntegralAdditive SimpleIntegral ExtendedSets MeasurableConst.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  QuotientDensity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

#[local] Instance measurable_fst_RR `{lem : ExcludedMiddle} `{ua : Univalence}
  : @IsMeasurableMap (R * R) R _ _ fst := measurable_fst.
#[local] Instance measurable_snd_RR `{lem : ExcludedMiddle} `{ua : Univalence}
  : @IsMeasurableMap (R * R) R _ _ snd := measurable_snd.

(** * 1. Tonelli *)

Section SwapMap.

  Context `{HasTrChoice 0 nat}.

  (** Tonelli on the integrand [f_X(g(v) w) f_Y(v) g(v) 1_B(w)]. *)
  Lemma swap_quotient_map `{lem : ExcludedMiddle} `{ua : Univalence}
      (g fX fY : R -> R) `{!IsMeasurableMap fY}
    (mgp : IsMeasurableMap (fun p : R * R => g (fst p)))
    (mXp : IsMeasurableMap (fun p : R * R => fX (g (fst p) * snd p)))
    (hfX : forall x, 0 ≤ fX x) (hn : forall v, 0 ≤ fY v * g v)
    (B : R -> HProp) (mS : measurable_prod (fun p : R * R => B (snd p)))
    : lintegral lebesgue
        (fun v => lintegral lebesgue
                    (fun w => of_real (fX (g v * w) * (fY v * g v)) * indicator B w))
      = lintegral lebesgue
          (fun w => of_real (rind B w)
                    * lintegral lebesgue (fun v => of_real (fX (w * g v) * fY v * g v))).
  Proof.
    pose (F := fun p : R * R => of_real (fX (g (fst p) * snd p) * (fY (fst p) * g (fst p)))
                                * indicator (fun p : R * R => B (snd p)) p).
    assert (mF : IsMeasurableMap F).
    { assert (IsMeasurableMap (fun p : R * R => fY (fst p)))
        by exact (measurable_compose (fst : R * R -> R) fY).
      pose proof (measurable_real_mult (X := R * R) (fun p => fY (fst p)) (fun p => g (fst p))).
      pose proof (measurable_real_mult (X := R * R) (fun p => fX (g (fst p) * snd p))
                    (fun p => fY (fst p) * g (fst p))).
      exact (measurable_mult_indicator
               (fun p => of_real (fX (g (fst p) * snd p) * (fY (fst p) * g (fst p))))
               (fun p : R * R => B (snd p)) mS). }
    pose proof ismeasure_lebesgue.
    refine (tonelli (HasTrChoice0 := HasTrChoice0) lebesgue exhaustion_lebesgue lebesgue
              exhaustion_lebesgue F
              (IsMeasurableMap0 := mF) @ _).
    apply lintegral_ext. intros w.
    destruct (LEM (B w) _) as [b | nb].
    - rewrite (rind_in B w b), of_real_one, ennreal_mult_one_l.
      apply lintegral_ext. intros v. unfold F; cbn [fst snd].
      change (indicator (fun p : R * R => B (snd p)) (v, w)) with (indicator B w).
      rewrite <- of_real_rind, (rind_in B w b),
        (of_real_mult_nonneg _ _ (Rmult_le_pos _ _ (hfX _) (hn v))).
      apply ap. rewrite (Rmult_comm (g v) w). cring_paths.
    - rewrite (rind_out B w nb), of_real_zero, ennreal_mult_zero_l.
      refine (_ @ lintegral_zero lebesgue).
      apply lintegral_ext. intros v. unfold F; cbn [fst snd].
      change (indicator (fun p : R * R => B (snd p)) (v, w)) with (indicator B w).
      rewrite <- of_real_rind, (rind_out B w nb), of_real_zero, ennreal_mult_comm.
      apply ennreal_mult_zero_l.
  Qed.

End SwapMap.

(** * 2. The law of [X/g(Y)] *)

Section QuotientMap.

  Context `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (X Y : Ω -> R)
    (g : R -> R) (hg : forall v, 0 < v -> 0 < g v) (fX fY : R -> R) (hfX : forall x, 0 ≤ fX x)
    (hfY : forall v, 0 ≤ fY v) (hY0 : forall v, v ≤ 0 -> fY v = 0).

  Local Notation mu := (pmeasure P).

  (** [w ↦ ∫ f_X(w g(v)) f_Y(v) g(v) dv], in [[0, ∞]]. *)
  Definition quot_map_dens_e `{lem : ExcludedMiddle} `{ua : Univalence} (w : R) : ennreal
    := lintegral lebesgue (fun v => of_real (fX (w * g v) * fY v * g v)).

  Theorem quotient_map_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{IsMeasurableMap0 : !IsMeasurableMap X}
      `{IsMeasurableMap1 : !IsMeasurableMap Y} (hi : IndependentRV P X Y)
      `{IsMeasurableMap2 : !IsMeasurableMap g} (mgp : IsMeasurableMap (fun p : R * R => g (fst p)))
      `{IsMeasurableMap3 : !IsMeasurableMap fX} `{IsMeasurableMap4 : !IsMeasurableMap fY}
      (mXp : IsMeasurableMap (fun p : R * R => fX (g (fst p) * snd p)))
      (lX : forall E, is_measurable E -> pmeasure P (preimage X E) = with_density lebesgue fX E)
      (lY : forall E, is_measurable E -> pmeasure P (preimage Y E) = with_density lebesgue fY E)
      (B : R -> HProp) (mB : is_measurable B)
    : mu (preimage (fun x => X x / g (Y x)) B)
      = lintegral lebesgue (fun w => of_real (rind B w) * quot_map_dens_e w).
  Proof.
    assert (mgY : IsMeasurableMap (fun x => g (Y x))) by exact (measurable_compose Y g).
    assert (hi' : IndependentRV P X (fun x => g (Y x))).
    { intros A C mA mC. exact (hi A (preimage g C) mA (IsMeasurableMap2 C mC)). }
    pose proof (measurable_quot_set B mB) as mE.
    rewrite (quot_pair_law P X (fun x => g (Y x)) hi' B mB), prod_measure_at.
    pose proof (measurable_section_measure (epushforward X mu) (fun V _ => of_real_ne_infty _)
                  (quot_set B) mE).
    change (epushforward (fun x => g (Y x)) mu) with (epushforward g (epushforward Y mu)).
    rewrite (lintegral_pushforward g (epushforward Y mu)
               (fun u => epushforward X mu (section_l (quot_set B) u))).
    assert (mh : IsMeasurableMap (fun v => epushforward X mu (section_l (quot_set B) (g v))))
      by exact (measurable_compose g (fun u => epushforward X mu (section_l (quot_set B) u))).
    rewrite (lintegral_agree (epushforward Y mu) (with_density lebesgue fY) lY _),
      (lintegral_with_density lebesgue fY hfY _).
    assert (hn : forall v, 0 ≤ fY v * g v).
    { intros v. destruct (Rle_lt_dec v 0) as [hv | hv].
      - rewrite (hY0 v hv). assert (e : 0 * g v = 0) by cring_paths. rewrite e. exact (Rle_refl 0).
      - exact (Rmult_le_pos _ _ (hfY v) (Rlt_le_incl _ _ (hg v hv))). }
    assert (mS : measurable_prod (fun p : R * R => B (snd p))).
    { pose proof (measurable_real_mult (X := R * R) (fun _ => 1) snd
                    (IsMeasurableMap0 := measurable_const_map _)) as m.
      refine (transport measurable_prod _ (m B mB)).
      apply path_forall; intros p. apply (ap B). cring_paths. }
    refine (_ @ swap_quotient_map g fX fY mgp mXp hfX hn B mS).
    apply lintegral_ext. intros v. destruct (Rle_lt_dec v 0) as [hv | hv].
    - rewrite (hY0 v hv), of_real_zero, ennreal_mult_zero_l.
      refine ((lintegral_zero lebesgue)^ @ _). apply lintegral_ext. intros w.
      assert (e : fX (g v * w) * (0 * g v) = 0) by cring_paths.
      rewrite e, of_real_zero, ennreal_mult_zero_l. reflexivity.
    - pose proof (hg v hv) as hgv.
      change (epushforward X mu (section_l (quot_set B) (g v)))
        with (mu (preimage X (fun x => B (x / g v)))).
      assert (mBv : is_measurable (fun x => B (x / g v))).
      { pose proof (measurable_real_mult (X := R) idmap (fun _ => / g v)) as m. exact (m B mB). }
      rewrite (lX _ mBv). exact (section_quotient fX hfX (fY v) (hfY v) (g v) hgv B mBv).
  Qed.

  (** Where [w ↦ ∫ f_X(w g(v)) f_Y(v) g(v) dv] is a real function [q], it
      is a density of [X/g(Y)]. *)
  Corollary quotient_map_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{IsMeasurableMap0 : !IsMeasurableMap X}
      `{IsMeasurableMap1 : !IsMeasurableMap Y} (hi : IndependentRV P X Y)
      `{IsMeasurableMap2 : !IsMeasurableMap g} (mgp : IsMeasurableMap (fun p : R * R => g (fst p)))
      `{IsMeasurableMap3 : !IsMeasurableMap fX} `{IsMeasurableMap4 : !IsMeasurableMap fY}
      (mXp : IsMeasurableMap (fun p : R * R => fX (g (fst p) * snd p)))
      (lX : forall E, is_measurable E -> pmeasure P (preimage X E) = with_density lebesgue fX E)
      (lY : forall E, is_measurable E -> pmeasure P (preimage Y E) = with_density lebesgue fY E)
      (q : R -> R) (hq : forall w, quot_map_dens_e w = of_real (q w))
    (B : R -> HProp) (mB : is_measurable B)
    : mu (preimage (fun x => X x / g (Y x)) B) = with_density lebesgue q B.
  Proof.
    rewrite (quotient_map_law hi mgp mXp lX lY B mB), with_density_at. apply lintegral_ext. intros w.
    rewrite hq, (of_real_mult_nonneg _ _ (rind_nonneg B w)). apply ap. apply Rmult_comm.
  Qed.

End QuotientMap.

(** * 3. Examples *)

Example quot_map_dens_e_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (g fX fY : R -> R)
  (w : R)
  : quot_map_dens_e g fX fY w = lintegral lebesgue (fun v => of_real (fX (w * g v) * fY v * g v))
  := idpath.
