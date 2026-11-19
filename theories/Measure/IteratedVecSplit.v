(** Integrals over [R]ⁿ⁺ᵐ as iterated integrals over [R]ⁿ and [R]ᵐ, in
    either order. Measure/VecAppend has [λⁿ⁺ᵐ] the image of
    [λⁿ × λᵐ] under [vec_append], so an integral over [R]ⁿ⁺ᵐ is the
    integral over the product of the map composed with [vec_append], by
    Measure/MeasureAgree and Measure/ChangeOfVariables; Measure/Tonelli,
    for maps [≥ 0], and Measure/Fubini, for integrable maps, then
    iterate it. The sections of a measurable set or map along the split
    are measurable, by Measure/ProductSigma's [measurable_section_l] and
    [_r] for the preimage under [vec_append].

    Original; Lebl, *Basic Analysis II* (version 6.3), Theorem 10.2.2,
    p. 104, and Theorem 10.2.3, p. 106, for the statements: [f]
    integrable over [R × S ⊂ R]ⁿ × [R]ᵐ is the integral over [R] of the
    integrals over [S] of its sections, and over [S] of those over [R].
    Lebl's integral is the Riemann integral over closed rectangles, its
    inner integrals the lower and upper ones, defined for every
    section; here the integral is Lebesgue's over all of [R]ⁿ⁺ᵐ, almost
    every section is integrable ([ae_integrable_vec_split_l], [_r]) and
    the integral of each section is taken everywhere. Tao, *An
    Introduction to Measure Theory* (2011), author's preliminary
    version, Exercise 1.7.18 (iii), (iv), p. 195, for the sections, at
    [X = R]ⁿ and [Y = R]ᵐ with their Borel σ-algebras; (iv) for maps into
    any measurable space, not only [[0, +∞]].

    Contents:
    1. Sections of sets and maps
    2. Maps [≥ 0]
    3. Integrable maps
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Notations Subsets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ProductSigma ExtendedReal
  MeasurableExtended Measure Integral Integrable AlmostEverywhere ProductMeasure
  ProductSigmaFinite Tonelli Fubini ChangeOfVariables MeasureAgree VecSigma
  LebesgueVec VecAppend.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Sections of sets and maps *)

Section Sections.

  Context (n m : nat).

  (** Tao's Exercise 1.7.18 (iii), along the split. *)
  Theorem measurable_vec_section_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (Fin (n + m) -> R) -> HProp) (mE : is_measurable E)
    (x : Fin n -> R)
    : is_measurable (fun y : Fin m -> R => E (vec_append (x, y))).
  Proof. exact (measurable_section_l (preimage vec_append E) (measurable_vec_append n m E mE) x).
  Qed.

  Theorem measurable_vec_section_r `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (Fin (n + m) -> R) -> HProp) (mE : is_measurable E)
    (y : Fin m -> R)
    : is_measurable (fun x : Fin n -> R => E (vec_append (x, y))).
  Proof. exact (measurable_section_r (preimage vec_append E) (measurable_vec_append n m E mE) y).
  Qed.

  (** Tao's Exercise 1.7.18 (iv), along the split. *)
  Theorem measurable_vec_map_section_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {Z : Type} `{Measurable Z}
    (f : (Fin (n + m) -> R) -> Z) `{!IsMeasurableMap f} (x : Fin n -> R)
    : IsMeasurableMap (fun y : Fin m -> R => f (vec_append (x, y))).
  Proof. intros U mU. exact (measurable_vec_section_l _ (IsMeasurableMap0 U mU) x). Qed.

  Theorem measurable_vec_map_section_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {Z : Type} `{Measurable Z}
    (f : (Fin (n + m) -> R) -> Z) `{!IsMeasurableMap f} (y : Fin m -> R)
    : IsMeasurableMap (fun x : Fin n -> R => f (vec_append (x, y))).
  Proof. intros U mU. exact (measurable_vec_section_r _ (IsMeasurableMap0 U mU) y). Qed.

End Sections.

Section IteratedVecSplit.

  Context `{HasTrChoice 0 nat} (n m : nat).

  Local Instance ismeasure_prod_vec_split `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasure (prod_measure (lebesgue_vec n) (lebesgue_vec m))
    := ismeasure_prod_measure_sf (lebesgue_vec n) (lebesgue_vec m) (exhaustion_lebesgue_vec m).

  Local Lemma agree_split `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : (Fin (n + m) -> R) -> HProp) (mU : is_measurable U)
    : lebesgue_vec (n + m) U
      = epushforward vec_append (prod_measure (lebesgue_vec n) (lebesgue_vec m)) U.
  Proof. exact (lebesgue_vec_append n m U mU)^. Qed.

  (** * 2. Maps [≥ 0] *)

  Section NonNegative.

    Context (f : (Fin (Core.nat_add n m) -> R) -> ennreal).

    Local Instance measurable_append_f `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f} : IsMeasurableMap (fun p => f (vec_append p))
      := measurable_compose vec_append f.

    Lemma lintegral_vec_split `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f}
      : lintegral (lebesgue_vec (n + m)) f
        = lintegral (prod_measure (lebesgue_vec n) (lebesgue_vec m)) (fun p => f (vec_append p)).
    Proof.
      exact (lintegral_agree _ _ agree_split f
             @ lintegral_pushforward vec_append (prod_measure (lebesgue_vec n) (lebesgue_vec m)) f).
    Qed.

    (** Tonelli over [R]ⁿ⁺ᵐ, the integral over [R]ᵐ inside. *)
    Theorem lintegral_lebesgue_vec_split_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f}
      : lintegral (lebesgue_vec (n + m)) f
        = lintegral (lebesgue_vec n)
            (fun x => lintegral (lebesgue_vec m) (fun y => f (vec_append (x, y)))).
    Proof.
      exact (lintegral_vec_split
             @ (tonelli_l (lebesgue_vec n) (lebesgue_vec m) (exhaustion_lebesgue_vec m)
                  (fun p => f (vec_append p)))^).
    Qed.

    (** Tonelli over [R]ⁿ⁺ᵐ, the integral over [R]ⁿ inside. *)
    Theorem lintegral_lebesgue_vec_split_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasurableMap0 : !IsMeasurableMap f}
      : lintegral (lebesgue_vec (n + m)) f
        = lintegral (lebesgue_vec m)
            (fun y => lintegral (lebesgue_vec n) (fun x => f (vec_append (x, y)))).
    Proof.
      exact (lintegral_vec_split
             @ (tonelli_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
                  (exhaustion_lebesgue_vec n) (lebesgue_vec m)
                  (exhaustion_lebesgue_vec m) (fun p => f (vec_append p)))^).
    Qed.

  End NonNegative.

  (** * 3. Integrable maps *)

  Section Integrable.

    Context (f : (Fin (Core.nat_add n m) -> R) -> R).

    Local Instance integrable_append_f `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : IsIntegrable (prod_measure (lebesgue_vec n) (lebesgue_vec m)) (fun p => f (vec_append p)).
    Proof.
      pose proof (integrable_agree _ _ agree_split f).
      exact (integrable_of_pushforward vec_append (prod_measure (lebesgue_vec n) (lebesgue_vec m)) f).
    Qed.

    Lemma integral_vec_split `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : integral (lebesgue_vec (n + m)) f
        = integral (prod_measure (lebesgue_vec n) (lebesgue_vec m)) (fun p => f (vec_append p)).
    Proof.
      pose proof (integrable_agree _ _ agree_split f).
      exact (integral_agree _ _ agree_split f
             @ integral_pushforward vec_append (prod_measure (lebesgue_vec n) (lebesgue_vec m)) f).
    Qed.

    (** Lebl's Theorem 10.2.2: almost every section over [R]ᵐ is
        integrable, with an integrable integral, and [∫ f] is its integral. *)
    Theorem ae_integrable_vec_split_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : ae (lebesgue_vec n)
          (fun x => IsIntegrable (lebesgue_vec m) (fun y => f (vec_append (x, y)))).
    Proof.
      exact (fubini_ae_integrable_l (lebesgue_vec n) (lebesgue_vec m) (exhaustion_lebesgue_vec m)
               (fun p => f (vec_append p))).
    Qed.

    Theorem integrable_vec_split_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : IsIntegrable (lebesgue_vec n)
          (fun x => integral (lebesgue_vec m) (fun y => f (vec_append (x, y)))).
    Proof.
      exact (fubini_integrable_l (lebesgue_vec n) (lebesgue_vec m) (exhaustion_lebesgue_vec m)
               (fun p => f (vec_append p))).
    Qed.

    Theorem integral_lebesgue_vec_split_l `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : integral (lebesgue_vec (n + m)) f
        = integral (lebesgue_vec n)
            (fun x => integral (lebesgue_vec m) (fun y => f (vec_append (x, y)))).
    Proof.
      exact (integral_vec_split
             @ (fubini_l (lebesgue_vec n) (lebesgue_vec m) (exhaustion_lebesgue_vec m)
                  (fun p => f (vec_append p)))^).
    Qed.

    (** Lebl's Theorem 10.2.3: the same with the integral over [R]ⁿ inside. *)
    Theorem ae_integrable_vec_split_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : ae (lebesgue_vec m)
          (fun y => IsIntegrable (lebesgue_vec n) (fun x => f (vec_append (x, y)))).
    Proof.
      pose proof (ismeasure_lebesgue_vec n). pose proof (ismeasure_lebesgue_vec m).
      exact (fubini_ae_integrable_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
               (exhaustion_lebesgue_vec n) (lebesgue_vec m)
               (exhaustion_lebesgue_vec m) (fun p => f (vec_append p))).
    Qed.

    Theorem integrable_vec_split_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : IsIntegrable (lebesgue_vec m)
          (fun y => integral (lebesgue_vec n) (fun x => f (vec_append (x, y)))).
    Proof.
      pose proof (ismeasure_lebesgue_vec n). pose proof (ismeasure_lebesgue_vec m).
      exact (fubini_integrable_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
               (exhaustion_lebesgue_vec n) (lebesgue_vec m)
               (exhaustion_lebesgue_vec m) (fun p => f (vec_append p))).
    Qed.

    Theorem integral_lebesgue_vec_split_r `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsIntegrable0 : !IsIntegrable (lebesgue_vec (Core.nat_add n m)) f}
      : integral (lebesgue_vec (n + m)) f
        = integral (lebesgue_vec m)
            (fun y => integral (lebesgue_vec n) (fun x => f (vec_append (x, y)))).
    Proof.
      pose proof (ismeasure_lebesgue_vec n). pose proof (ismeasure_lebesgue_vec m).
      exact (integral_vec_split
             @ (fubini_r (HasTrChoice0 := HasTrChoice0) (lebesgue_vec n)
                  (exhaustion_lebesgue_vec n) (lebesgue_vec m)
                  (exhaustion_lebesgue_vec m) (fun p => f (vec_append p)))^).
    Qed.

  End Integrable.

End IteratedVecSplit.

(** * 4. Examples *)

(** A section of a box in [R]³ split as [R]¹ × [R]², over [R]². *)
Example measurable_vec_box_section `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : Fin 3 -> R) (x : Fin 1 -> R)
  : is_measurable (fun y : Fin 2 -> R => vec_box a b (vec_append (x, y)))
  := measurable_vec_section_l 1 2 _ (measurable_vec_box 3 a b) x.

(** The integral of a non-negative map over [R]³, as [R]¹ outside and
    [R]² inside. *)
Example lintegral_vec_split_3 `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  (f : (Fin 3 -> R) -> ennreal) `{!IsMeasurableMap f}
  : lintegral (lebesgue_vec 3) f
    = lintegral (lebesgue_vec 1)
        (fun x => lintegral (lebesgue_vec 2) (fun y => f (vec_append (x, y))))
  := lintegral_lebesgue_vec_split_l 1 2 f.
