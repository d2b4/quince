(** The density of a quotient of independent random variables. Let [X]
    and [Y] be independent random variables with densities [f_X] and
    [f_Y], where [f_Y] vanishes on [(-∞, 0]]. Then for every Borel
    set [B],
    [P(X/Y ∈ B) = ∫_B ∫ f_X(wv) f_Y(v) v dv dw] ([quotient_law]), so
    [X/Y] has the density [w ↦ ∫ f_X(wv) f_Y(v) v dv] wherever that
    integral is finite ([quotient_density]).

    Lebesgue measure scales under a dilation, so
    [∫ g = |c| ∫ g(c x) dx] for [[0, ∞]]-valued [g] and [c ≠ 0]
    ([lintegral_undilate]). The pair [(Y, X)] has the product law, by
    Freezing's [law_prod] on rectangles, and the product measure of the
    set [{(v, x) : x/v ∈ B}] integrates over [v] the [X]-measure of its
    section, [∫ f_X(x) 1_B(x/v) dx = v ∫ f_X(vw) 1_B(w) dw] for [v > 0]
    ([section_quotient]). Tonelli then integrates over [v] first
    ([swap_quotient]). Tonelli's integrand needs [(v, w) ↦ f_X(vw)]
    measurable on [R × R] at universes that a single hypothesis
    "[f_X] measurable" cannot also give the dilation, so it is a
    hypothesis of its own; a concrete density gives both from one
    lemma.

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), (1.130), p. 60, read and rendered, which writes
    [v] for [|v|]; Gentle derives it from the joint density of
    [(X/Y, Y)], here Tonelli and a dilation replace that change of
    variables. This is (d4a) in the route of
    docs/hints/22-statistics.md.

    Contents:
    1. Dilating the integral, and Tonelli
    2. The law of the pair
    3. The quotient law
    4. Examples

    Layer: Probability.
    Dependencies: Probability Freezing, Independence, LebesgueExpectation,
    ProbabilityMeasure; Measure IntegralDilate, Tonelli, LebesgueVec,
    ProductMeasure, ProductSigma, WithDensity, MeasureAgree,
    ChangeOfVariables, Integral, IntegralScaling, IntegralAdditive,
    IndicatorReal, MeasurableInverse, MeasurableExtended, MeasurableReal,
    MeasurableConst, MeasurableMap, Measure, SimpleIntegral, ExtendedSets,
    SequenceSigma, LebesgueBorel, ExtendedArith, ExtendedReal,
    ExtendedSeries, Borel, SigmaAlgebra, Integrable; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs; Hierarchy Operations, Notations,
    HPropLattice, Subsets, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Measure Require Import ExtendedArith ExtendedReal ExtendedSeries SigmaAlgebra MeasurableMap Borel
  MeasurableReal MeasurableExtended MeasurableInverse Measure Integrable IndicatorReal
  Integral IntegralScaling ChangeOfVariables MeasureAgree WithDensity ProductSigma ProductMeasure
  Tonelli LebesgueVec LebesgueBorel IntegralDilate SequenceSigma IntegralAdditive
  SimpleIntegral ExtendedSets MeasurableConst.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  Freezing.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

#[local] Instance measurable_fst_R `{Univalence} `{ExcludedMiddle}
  : @IsMeasurableMap (R * R) R _ _ fst := measurable_fst.
#[local] Instance measurable_snd_R `{Univalence} `{ExcludedMiddle}
  : @IsMeasurableMap (R * R) R _ _ snd := measurable_snd.

(** * 1. Dilating the integral, and Tonelli *)

Section Undilate.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** [∫ g = |c| ∫ g(c x) dx]: Lebesgue measure is [|c|] times its
      image under [x ↦ c⁻¹ x]. *)
  Theorem lintegral_undilate (c : R) (hc : c <> 0) (g : R -> ennreal) `{!IsMeasurableMap g}
    : lintegral lebesgue g = fin (Rabs c) (Rabs_pos c) * lintegral lebesgue (fun x => g (c * x)).
  Proof.
    pose proof (epushforward_dilate (/ c) (DecField.decfield_inv_nonzero _ hc)) as e.
    rewrite (DecField.decfield_inv_inv _ hc) in e.
    assert (mg : IsMeasurableMap (fun x => g (c * x)))
      by exact (measurable_compose (fun x => c * x) g).
    rewrite <- (lintegral_measure_scale lebesgue (Rabs c; Rabs_pos c) (fun x => g (c * x))).
    change (fun A => inl (Rabs c; Rabs_pos c) * lebesgue A)
      with (fun V => fin (Rabs c) (Rabs_pos c) * lebesgue V).
    rewrite <- e, (lintegral_pushforward (fun x => / c * x) lebesgue (fun x => g (c * x))).
    apply ap. apply path_forall. intros x. apply ap.
    field_paths. exact (neq_not_Req _ _ hc).
  Qed.

  (** Dilating by [v > 0]:
      [c ∫ f_X(x) 1_B(x/v) dx = ∫ f_X(vw) c v 1_B(w) dw]. *)
  Lemma section_quotient (fX : R -> R) `{!IsMeasurableMap fX} (hfX : forall x, 0 ≤ fX x)
    (c : R) (hc : 0 ≤ c) (v : R) (hv : 0 < v) (B : R -> HProp)
    (mBv : is_measurable (fun x => B (x / v)))
    : of_real c * with_density lebesgue fX (fun x => B (x / v))
      = lintegral lebesgue (fun w => of_real (fX (v * w) * (c * v)) * indicator B w).
  Proof.
    pose proof (measurable_rind _ mBv).
    assert (hv0 : v <> 0) by (intro q; rewrite q in hv; exact (Rlt_irrefl _ hv)).
    pose (g := fun x => of_real (fX x * rind (fun x => B (x / v)) x)).
    assert (mg : IsMeasurableMap g).
    { pose proof (measurable_real_mult fX (rind (fun x => B (x / v)))).
      exact (measurable_of_real _). }
    rewrite with_density_at, (lintegral_undilate v hv0 g (IsMeasurableMap0 := mg)).
    rewrite ennreal_mult_assoc, <- (of_real_fin _ (Rabs_pos v)), (of_real_mult_nonneg _ _ hc).
    pose proof (Rmult_le_pos _ _ hc (Rabs_pos v)) as hcv.
    rewrite (of_real_fin _ hcv).
    assert (mgv : IsMeasurableMap (fun w => g (v * w)))
      by exact (measurable_compose (fun w => v * w) g).
    refine ((lintegral_scale lebesgue (c * Rabs v; hcv) (fun w => g (v * w))
               (IsMeasurableMap0 := mgv))^ @ _).
    apply lintegral_ext. intros w. unfold g.
    change (rind (fun x0 => B (x0 / v)) (v * w)) with (rind B (v * w / v)).
    assert (e : v * w / v = w) by (field_paths; exact (neq_not_Req _ _ hv0)).
    rewrite e, <- of_real_scale, <- of_real_rind.
    rewrite (of_real_mult_nonneg _ _
               (Rmult_le_pos _ _ (hfX _) (Rmult_le_pos _ _ hc (Rlt_le_incl _ _ hv)))).
    apply ap. cbn. rewrite (Rabs_pos_eq v (Rlt_le_incl _ _ hv)). ring_paths.
  Qed.

  (** Tonelli on the integrand [f_X(vw) f_Y(v) v 1_B(w)]. It takes
      [(v, w) ↦ f_X(vw)] measurable as its own hypothesis: built from a
      measurable [f_X] through [x ↦ x] times [y ↦ y], it would put the
      Borel sets of [f_X]'s source a universe above Lebesgue measure's,
      where [section_quotient] cannot use them. *)
  Lemma swap_quotient (fX fY : R -> R) `{!IsMeasurableMap fY}
    (mXp : IsMeasurableMap (fun p : R * R => fX (fst p * snd p)))
    (hfX : forall x, 0 ≤ fX x) (hn : forall v, 0 ≤ fY v * v)
    (B : R -> HProp) (mS : measurable_prod (fun p : R * R => B (snd p)))
    : lintegral lebesgue
        (fun v => lintegral lebesgue (fun w => of_real (fX (v * w) * (fY v * v)) * indicator B w))
      = lintegral lebesgue
          (fun w => of_real (rind B w)
                    * lintegral lebesgue (fun v => of_real (fX (w * v) * fY v * v))).
  Proof.
    pose (F := fun p : R * R => of_real (fX (fst p * snd p) * (fY (fst p) * fst p))
                                * indicator (fun p : R * R => B (snd p)) p).
    assert (mF : IsMeasurableMap F).
    { assert (IsMeasurableMap (fun p : R * R => fY (fst p)))
        by exact (measurable_compose (fst : R * R -> R) fY).
      pose proof (measurable_real_mult (X := R * R) (fun p => fY (fst p)) fst).
      pose proof (measurable_real_mult (X := R * R) (fun p => fX (fst p * snd p))
                    (fun p => fY (fst p) * fst p)).
      exact (measurable_mult_indicator
               (fun p => of_real (fX (fst p * snd p) * (fY (fst p) * fst p)))
               (fun p : R * R => B (snd p)) mS). }
    refine (tonelli lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue F
              (IsMeasurableMap0 := mF) @ _).
    apply lintegral_ext. intros w.
    destruct (LEM (B w) _) as [b | nb].
    - rewrite (rind_in B w b), of_real_one, ennreal_mult_one_l.
      apply lintegral_ext. intros v. unfold F; cbn [fst snd].
      change (indicator (fun p : R * R => B (snd p)) (v, w)) with (indicator B w).
      rewrite <- of_real_rind, (rind_in B w b),
        (of_real_mult_nonneg _ _ (Rmult_le_pos _ _ (hfX _) (hn v))).
      apply ap. rewrite (Rmult_comm v w). ring_paths.
    - rewrite (rind_out B w nb), of_real_zero, ennreal_mult_zero_l.
      refine (_ @ lintegral_zero lebesgue).
      apply lintegral_ext. intros v. unfold F; cbn [fst snd].
      change (indicator (fun p : R * R => B (snd p)) (v, w)) with (indicator B w).
      rewrite <- of_real_rind, (rind_out B w nb), of_real_zero, ennreal_mult_comm.
      apply ennreal_mult_zero_l.
  Qed.

End Undilate.

(** * 2. The law of the pair *)

Section QuotientLaw.

  Context `{Univalence} `{ExcludedMiddle} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (X Y : Ω -> R) `{!IsMeasurableMap X} `{!IsMeasurableMap Y} (hi : IndependentRV P X Y).

  Local Notation mu := (pmeasure P).

  (** The pair [(Y, X)], and the set of pairs [(v, x)] with [x/v ∈ B]. *)
  Definition quot_pair (x : Ω) : R * R := (Y x, X x).

  Definition quot_set (B : R -> HProp) : R * R -> HProp := fun p => B (snd p / fst p).

  Lemma measurable_quot_set (B : R -> HProp) (mB : is_measurable B)
    : measurable_prod (quot_set B).
  Proof.
    pose proof (measurable_real_inv (X := R * R) fst).
    exact (measurable_real_mult (X := R * R) snd (fun p => / fst p) B mB).
  Qed.

  Lemma quot_rect (U V : R -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : epushforward quot_pair mu (rect U V) = epushforward Y mu U * epushforward X mu V.
  Proof.
    unfold epushforward, pmeasure.
    rewrite (of_real_mult_nonneg _ _ (probability_nonneg P _ (IsMeasurableMap1 U mU))).
    apply ap. refine (_ @ hi V U mV mU @ Rmult_comm _ _).
    apply ap. apply path_subset; intros x [a b]; exact (b, a).
  Qed.

  Lemma measurable_quot_rect (U V : R -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : is_measurable (preimage quot_pair (rect U V)).
  Proof. exact (measurable_pair Y X (rect U V) (measurable_rect U V mU mV)). Qed.

  (** The pair [(Y, X)] has the product law, so the law of [X/Y] is a
      product measure. *)
  Lemma quot_pair_law (B : R -> HProp) (mB : is_measurable B)
    : mu (preimage (fun x => X x / Y x) B)
      = prod_measure (epushforward Y mu) (epushforward X mu) (quot_set B).
  Proof.
    exact (law_prod mu quot_pair measurable_quot_rect (epushforward Y mu)
             (fun U _ => of_real_ne_infty _) (epushforward X mu) (fun V _ => of_real_ne_infty _)
             quot_rect (quot_set B) (measurable_quot_set B mB)).
  Qed.

End QuotientLaw.

(** * 3. The quotient law *)

Section Quotient.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (X Y : Ω -> R) `{!IsMeasurableMap X} `{!IsMeasurableMap Y} (hi : IndependentRV P X Y)
    (fX fY : R -> R) `{!IsMeasurableMap fX} `{!IsMeasurableMap fY}
    (mXp : IsMeasurableMap (fun p : R * R => fX (fst p * snd p)))
    (hfX : forall x, 0 ≤ fX x) (hfY : forall v, 0 ≤ fY v) (hY0 : forall v, v ≤ 0 -> fY v = 0)
    (lX : forall E, is_measurable E -> pmeasure P (preimage X E) = with_density lebesgue fX E)
    (lY : forall E, is_measurable E -> pmeasure P (preimage Y E) = with_density lebesgue fY E).

  Local Notation mu := (pmeasure P).

  (** Gentle's [f_W(w) = ∫ f_X(wv) f_Y(v) v dv], in [[0, ∞]]. *)
  Definition quot_dens_e (w : R) : ennreal
    := lintegral lebesgue (fun v => of_real (fX (w * v) * fY v * v)).

  Theorem quotient_law (B : R -> HProp) (mB : is_measurable B)
    : mu (preimage (fun x => X x / Y x) B)
      = lintegral lebesgue (fun w => of_real (rind B w) * quot_dens_e w).
  Proof.
    pose proof (measurable_quot_set B mB) as mE.
    rewrite (quot_pair_law P X Y hi B mB), prod_measure_at.
    pose proof (measurable_section_measure (epushforward X mu) (fun V _ => of_real_ne_infty _)
                  (quot_set B) mE).
    rewrite (lintegral_agree (epushforward Y mu) (with_density lebesgue fY) lY _),
      (lintegral_with_density lebesgue fY hfY _).
    assert (h0 : forall v, v ≤ 0 -> fY v * v = 0)
      by (intros v hv; rewrite (hY0 v hv); ring_paths).
    assert (hn : forall v, 0 ≤ fY v * v).
    { intros v. destruct (Rle_lt_dec v 0) as [hv | hv].
      - rewrite (h0 v hv). exact (Rle_refl 0).
      - exact (Rmult_le_pos _ _ (hfY v) (Rlt_le_incl _ _ hv)). }
    (* [B ∘ snd] read through [x ↦ 1 x], whose Borel sets sit where
       Tonelli's product needs them. *)
    assert (mS : measurable_prod (fun p : R * R => B (snd p))).
    { pose proof (measurable_real_mult (X := R * R) (fun _ => 1) snd
                    (IsMeasurableMap0 := measurable_const_map _)) as m.
      refine (transport measurable_prod _ (m B mB)).
      apply path_forall; intros p. apply (ap B). ring_paths. }
    refine (_ @ swap_quotient fX fY mXp hfX hn B mS).
    apply lintegral_ext. intros v. destruct (Rle_lt_dec v 0) as [hv | hv].
    - rewrite (hY0 v hv), of_real_zero, ennreal_mult_zero_l.
      refine ((lintegral_zero lebesgue)^ @ _). apply lintegral_ext. intros w.
      assert (e : fX (v * w) * (0 * v) = 0) by ring_paths.
      rewrite e, of_real_zero, ennreal_mult_zero_l. reflexivity.
    - change (epushforward X mu (section_l (quot_set B) v))
        with (mu (preimage X (fun x => B (x / v)))).
      assert (mBv : is_measurable (fun x => B (x / v))).
      { pose proof (measurable_real_mult (X := R) idmap (fun _ => / v)) as m. exact (m B mB). }
      rewrite (lX _ mBv). exact (section_quotient fX hfX (fY v) (hfY v) v hv B mBv).
  Qed.

  (** Where [w ↦ ∫ f_X(wv) f_Y(v) v dv] is a real function [q], it is a
      density of [X/Y]. *)
  Corollary quotient_density (q : R -> R) (hq : forall w, quot_dens_e w = of_real (q w))
    (B : R -> HProp) (mB : is_measurable B)
    : mu (preimage (fun x => X x / Y x) B) = with_density lebesgue q B.
  Proof.
    rewrite (quotient_law B mB), with_density_at. apply lintegral_ext. intros w.
    rewrite hq, (of_real_mult_nonneg _ _ (rind_nonneg B w)). apply ap. apply Rmult_comm.
  Qed.

End Quotient.

(** * 4. Examples *)

Example quot_set_at (B : R -> HProp) (v x : R) : quot_set B (v, x) = B (x / v) := idpath.

Example quot_pair_at `{Univalence} `{ExcludedMiddle} {Ω : Type} (X Y : Ω -> R) (x : Ω)
  : quot_pair X Y x = (Y x, X x) := idpath.

Example quot_dens_e_at `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (fX fY : R -> R)
  (w : R)
  : quot_dens_e fX fY w = lintegral lebesgue (fun v => of_real (fX (w * v) * fY v * v))
  := idpath.
