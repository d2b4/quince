(** Integrals over [R]ⁿ⁺¹ in both orders. Measure/IteratedVec writes an
    integral over [lebesgue_vec n.+1] as the integral over [R]ⁿ of the
    integral over the last coordinate. Here, through [vec_snoc] and the
    [_l] and [_r] theorems of Measure/Tonelli and Measure/Fubini: both
    partial integrals are measurable ([measurable_vec_partial_l],
    [measurable_vec_partial_r]); the integral is also the integral over
    the last coordinate of the integral over [R]ⁿ, for integrable maps
    ([integral_lebesgue_vec_S_r]; for maps [≥ 0] it is
    Measure/LinearChange's [lintegral_lebesgue_vec_S_r]); and for an integrable map almost every
    section is integrable, in either variable, with an integrable
    integral ([ae_integrable_vec_l], [integrable_vec_partial_l] and
    their [_r] forms).

    Original; Tao, *An Introduction to Measure Theory* (2011), author's
    preliminary version, Theorem 1.7.15 (i), p. 200, and Theorem 1.7.21
    (i), (ii), pp. 204–205, for the statements, at [X = R]ⁿ and [Y = R]
    with their Borel σ-algebras, [R]ⁿ⁺¹ read as [X × Y] along
    [vec_snoc]. Tao's Fubini is for complete factors and complex
    functions; here the factors are Borel and the functions real, and a
    section integrable almost everywhere is stated as [ae] of
    [IsIntegrable], its integral taken everywhere. The order with the
    last coordinate outside uses countable choice ([HasTrChoice 0 nat]),
    as Measure/Tonelli's [_r] theorems do.

    Contents:
    1. Partial integrals
    2. Sections of an integrable map, the last coordinate outside

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Projective.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import MeasurableMap Borel ProductSigma ExtendedReal
  MeasurableExtended Measure Integral Integrable AlmostEverywhere ProductMeasure
  ProductSigmaFinite Tonelli Fubini ChangeOfVariables LebesgueBorel VecSigma LebesgueVec.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section IteratedVecOrder.

  Context `{HasTrChoice 0 nat}.

  Local Instance ismeasure_prod_vec_order `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : IsMeasure (prod_measure (lebesgue_vec n) lebesgue)
    := ismeasure_prod_measure_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue.

  (** * 1. Partial integrals *)

  Section Partial.

    Context (n : nat) (f : (Fin n.+1 -> R) -> ennreal).

    Local Instance measurable_snoc_f `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f} : IsMeasurableMap (fun p => f (vec_snoc p))
      := measurable_compose vec_snoc f.

    (** Tao's Theorem 1.7.15 (i), the integral over the last coordinate. *)
    Theorem measurable_vec_partial_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f}
      : IsMeasurableMap (fun y => lintegral lebesgue (fun t => f (vec_snoc (y, t)))).
    Proof.
      exact (tonelli_measurable_l (lebesgue_vec n) lebesgue
               exhaustion_lebesgue (fun p => f (vec_snoc p))).
    Qed.

    (** Tao's Theorem 1.7.15 (i), the integral over [R]ⁿ. *)
    Theorem measurable_vec_partial_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f}
      : IsMeasurableMap (fun t => lintegral (lebesgue_vec n) (fun y => f (vec_snoc (y, t)))).
    Proof.
      pose proof (ismeasure_lebesgue_vec n). pose proof ismeasure_lebesgue.
      exact (tonelli_measurable_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
               (exhaustion_lebesgue_vec n) lebesgue exhaustion_lebesgue (fun p => f (vec_snoc p))).
    Qed.

  End Partial.

  (** * 2. Sections of an integrable map, the last coordinate outside *)

  Section Sections.

    Context (n : nat) (f : (Fin n.+1 -> R) -> R).

    Local Instance integrable_snoc_f `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec n.+1) f}
      : IsIntegrable (prod_measure (lebesgue_vec n) lebesgue) (fun p => f (vec_snoc p)).
    Proof.
      pose proof (@integrable_measurable _ _ _ _ _ _ IsIntegrable0).
      exact (integrable_of_pushforward (H := measurable_prod) vec_snoc
               (prod_measure (lebesgue_vec n) lebesgue) f).
    Qed.

    (** Tao's Theorem 1.7.21 (i): almost every section along the last coordinate. *)
    Theorem ae_integrable_vec_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec n.+1) f}
      : ae (lebesgue_vec n) (fun y => IsIntegrable lebesgue (fun t => f (vec_snoc (y, t)))).
    Proof.
      exact (fubini_ae_integrable_l (lebesgue_vec n) lebesgue
               exhaustion_lebesgue (fun p => f (vec_snoc p))).
    Qed.

    Theorem integrable_vec_partial_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec n.+1) f}
      : IsIntegrable (lebesgue_vec n) (fun y => integral lebesgue (fun t => f (vec_snoc (y, t)))).
    Proof.
      exact (fubini_integrable_l (lebesgue_vec n) lebesgue
               exhaustion_lebesgue (fun p => f (vec_snoc p))).
    Qed.

    (** Tao's Theorem 1.7.21 (ii): almost every section across [R]ⁿ. *)
    Theorem ae_integrable_vec_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec n.+1) f}
      : ae lebesgue (fun t => IsIntegrable (lebesgue_vec n) (fun y => f (vec_snoc (y, t)))).
    Proof.
      pose proof (ismeasure_lebesgue_vec n). pose proof ismeasure_lebesgue.
      exact (fubini_ae_integrable_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
               (exhaustion_lebesgue_vec n) lebesgue
               exhaustion_lebesgue (fun p => f (vec_snoc p))).
    Qed.

    Theorem integrable_vec_partial_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec n.+1) f}
      : IsIntegrable lebesgue (fun t => integral (lebesgue_vec n) (fun y => f (vec_snoc (y, t)))).
    Proof.
      pose proof (ismeasure_lebesgue_vec n). pose proof ismeasure_lebesgue.
      exact (fubini_integrable_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
               (exhaustion_lebesgue_vec n) lebesgue
               exhaustion_lebesgue (fun p => f (vec_snoc p))).
    Qed.

    Theorem integral_lebesgue_vec_S_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec n.+1) f}
      : integral (lebesgue_vec n.+1) f
        = integral lebesgue (fun t => integral (lebesgue_vec n) (fun y => f (vec_snoc (y, t)))).
    Proof.
      refine (integral_pushforward (H := measurable_prod) vec_snoc
                (prod_measure (lebesgue_vec n) lebesgue) f @ _).
      pose proof (ismeasure_lebesgue_vec n). pose proof ismeasure_lebesgue.
      exact (fubini_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n) (exhaustion_lebesgue_vec n)
               lebesgue exhaustion_lebesgue
               (fun p => f (vec_snoc p)))^.
    Qed.

  End Sections.

End IteratedVecOrder.
