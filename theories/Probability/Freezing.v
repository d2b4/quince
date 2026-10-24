(** The freezing lemma. Let [f] be an independent sequence of random
    variables, [s] a selection of its first [n] terms that leaves out
    [f j], and [W : X -> Y] a map measurable for the σ-algebra those
    selected terms generate. Then under [HasTrChoice 0 nat] the law of
    the pair [(W, f j)] is the product of the laws of [W] and [f j]
    ([freeze_law]), and for a measurable [φ] on [Y * R] with
    [φ (W, f j)] integrable,
    [E φ (W, f j) = E_x E_w φ (W x, f j w)] ([freeze]): the value of
    [W] may be frozen while [f j] is integrated out alone. On rectangles
    the law of the pair is a product by IndependentSelection's
    [generated_select_independent]; [prod_measure_unique] extends this
    to the measurable sets of the product, MeasureAgree turns it into
    equal integrals, and Fubini integrates over [f j]'s law first.
    Fubini in the other order gives
    [E φ (W, f j) = E_w E_x φ (W x, f j w)] ([freeze_r]).

    Original; van Handel, Probability in High Dimension (APC 550 notes,
    Princeton, version of 2016-12-21), section 3.2, uses this step, the
    Doob martingale of a function of independent variables, for
    McDiarmid's inequality (Theorem 3.11, p. 52).

    Contents:
    1. The law of the pair
    2. Freezing
    3. Integrating the frozen term first

    Layer: Probability.
    Dependencies: Measure SigmaAlgebra, MeasurableMap, Borel,
    SigmaGenerated, ExtendedReal, ExtendedSeries, ExtendedToReal,
    Measure, Integrable, SigmaFinite, ProductSigma, ProductMeasure,
    ProductUnique, Fubini, ChangeOfVariables, MeasureAgree, SequenceSigma;
    Probability
    ProbabilityMeasure, LebesgueExpectation, Independence,
    IndependentSelection; Reals Axioms; Hierarchy Operations,
    Notations, Orders, HPropLattice, Subsets, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel SigmaGenerated ExtendedReal
  ExtendedSeries ExtendedToReal Measure Integrable SigmaFinite ProductSigma ProductMeasure
  ProductUnique Fubini ChangeOfVariables MeasureAgree SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSelection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section Freezing.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (s : nat -> Bool) (n j : nat) (hj : LeavesOut s n j)
    {Y : Type} `{IsSigmaAlgebra Y} (W : X -> Y)
    (mW : @IsMeasurableMap X Y (measurable_generated (select_event f s n)) _ W).

  Local Notation mu := (pmeasure P).

  (** * 1. The law of the pair *)

  Local Instance measurable_freeze_map : IsMeasurableMap W.
  Proof.
    intros A mA. exact (generated_least _ (measurable_select_event f hm s n) _ (mW A mA)).
  Qed.

  Local Instance measurable_freeze_var : IsMeasurableMap (f j) := hm j.

  Definition freeze_pair (x : X) : Y * R := (W x, f j x).

  Example freeze_pair_snd (x : X) : snd (freeze_pair x) = f j x := idpath.

  Local Instance measurable_freeze_pair : IsMeasurableMap freeze_pair
    := measurable_pair W (f j).

  Lemma law_finite {Z : Type} (g : X -> Z) (V : Z -> HProp) : epushforward g mu V <> infty.
  Proof. exact (of_real_ne_infty _). Qed.

  Lemma freeze_rect (A : Y -> HProp) (B : R -> HProp) (mA : is_measurable A)
    (mB : is_measurable B)
    : epushforward freeze_pair mu (rect A B) = epushforward W mu A * epushforward (f j) mu B.
  Proof.
    unfold epushforward, pmeasure.
    rewrite (of_real_mult_nonneg _ _ (probability_nonneg P _ (measurable_freeze_map A mA))).
    apply ap.
    exact (generated_select_independent P f hm hi s n j hj B mB (preimage W A) (mW A mA)).
  Qed.

  Theorem freeze_law (E : Y * R -> HProp) (mE : measurable_prod E)
    : epushforward freeze_pair mu E
      = prod_measure (epushforward W mu) (epushforward (f j) mu) E.
  Proof.
    exact (prod_measure_unique (epushforward W mu) (fun U _ => law_finite W U)
             (epushforward (f j) mu) (fun V _ => law_finite (f j) V)
             (epushforward freeze_pair mu) freeze_rect E mE).
  Qed.

  (** * 2. Freezing *)

  Theorem freeze (phi : Y * R -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : integral mu (fun x => phi (W x, f j x))
      = integral mu (fun x => integral mu (fun w => phi (W x, f j w))).
  Proof.
    set (lw := epushforward W mu). set (lv := epushforward (f j) mu).
    pose proof (integrable_pushforward freeze_pair mu phi (IsIntegrable0 := iphi)) as i1.
    pose proof (integrable_agree _ _ freeze_law phi) as i2.
    pose proof (fubini_integrable_l lw lv (exhaustion_finite lv (law_finite (f j) ⊤)) phi) as i3.
    assert (ms : forall y, IsMeasurableMap (fun z => phi (y, z)))
      by (intros y V mV; exact (measurable_section_l _ (mphi V mV) y)).
    refine ((integral_pushforward freeze_pair mu phi)^ @ _).
    refine (integral_agree _ _ freeze_law phi @ _).
    refine ((fubini_l lw lv (exhaustion_finite lv (law_finite (f j) ⊤)) phi)^ @ _).
    refine (integral_pushforward W mu (fun y => integral lv (fun z => phi (y, z))) @ _).
    apply ap. apply path_forall. intros x.
    exact (integral_pushforward (f j) mu (fun z => phi (W x, z))).
  Qed.

  (** The same in the notation of expectations. *)
  Corollary freeze_expectation (phi : Y * R -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : expectation P (fun x => phi (W x, f j x))
      = expectation P (fun x => expectation P (fun w => phi (W x, f j w))).
  Proof. exact (freeze phi mphi iphi). Qed.

  (** * 3. Integrating the frozen term first *)

  (** The two iterated integrals agree, by Fubini on the product of the
      laws, which the law of the pair makes integrable. *)
  Theorem freeze_swap (phi : Y * R -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : integral mu (fun x => integral mu (fun w => phi (W x, f j w)))
      = integral mu (fun w => integral mu (fun x => phi (W x, f j w))).
  Proof.
    set (lw := epushforward W mu). set (lv := epushforward (f j) mu).
    pose proof (integrable_pushforward freeze_pair mu phi (IsIntegrable0 := iphi)) as i1.
    pose proof (integrable_agree _ _ freeze_law phi) as i2.
    set (ew := exhaustion_finite lw (law_finite W ⊤)).
    set (ev := exhaustion_finite lv (law_finite (f j) ⊤)).
    pose proof (fubini_integrable_l lw lv ev phi) as i3.
    pose proof (fubini_integrable_r lw ew lv ev phi) as i4.
    assert (ms : forall y, IsMeasurableMap (fun z => phi (y, z)))
      by (intros y V mV; exact (measurable_section_l _ (mphi V mV) y)).
    assert (mr : forall z, IsMeasurableMap (fun y => phi (y, z)))
      by (intros z V mV; exact (measurable_section_r _ (mphi V mV) z)).
    transitivity (integral lw (fun y => integral lv (fun z => phi (y, z)))).
    { refine (_ @ (integral_pushforward W mu (fun y => integral lv (fun z => phi (y, z))))^).
      apply ap. apply path_forall. intros x.
      exact (integral_pushforward (f j) mu (fun z => phi (W x, z)))^. }
    refine (fubini lw ew lv ev phi @ _).
    refine (integral_pushforward (f j) mu (fun z => integral lw (fun y => phi (y, z))) @ _).
    apply ap. apply path_forall. intros w.
    exact (integral_pushforward W mu (fun y => phi (y, f j w))).
  Qed.

  (** [E φ (W, f j) = E_w E_x φ (W x, f j w)]: the frozen term
      integrated over last. *)
  Corollary freeze_r (phi : Y * R -> R) (mphi : IsMeasurableMap phi)
    (iphi : IsIntegrable mu (fun x => phi (W x, f j x)))
    : integral mu (fun x => phi (W x, f j x))
      = integral mu (fun w => integral mu (fun x => phi (W x, f j w))).
  Proof. exact (freeze phi mphi iphi @ freeze_swap phi mphi iphi). Qed.

End Freezing.
