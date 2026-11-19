(** Tonelli's theorem. For σ-finite measures [μ] on [X] and [ν] on
    [Y] and a measurable [f : X × Y -> [0, ∞]], the maps
    [x ↦ ∫ f(x, y) dν(y)] and [y ↦ ∫ f(x, y) dμ(x)] are measurable and
    [∫ (∫ f(x, y) dν(y)) dμ(x) = ∫ f d(μ × ν) = ∫ (∫ f(x, y) dμ(x)) dν(y)].
    Both orders are Measure/IteratedIntegral on [X × Y]: the first with
    the product measure [E ↦ ∫ ν(E_x) dμ], which is its own hypothesis;
    the second with [E ↦ ∫ μ(E^y) dν], the same measure by the equal
    iterated integrals of an indicator (Measure/ProductSigmaUnique),
    which take countable choice.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.37 a),
    for the statement.

    Contents:
    1. Integrating over [Y] first
    2. Integrating over [X] first

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal Measure
  MeasurableExtended Integral ProductSigma ProductMeasure ProductUnique SigmaFinite
  ProductSigmaFinite ProductSigmaUnique IteratedIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section Tonelli.

  (** * 1. Integrating over [Y] first *)

  Theorem tonelli_measurable_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu} (en : Exhaustion nu)
      (f : X * Y -> ennreal) `{IsMeasurableMap0 : !IsMeasurableMap f}
      : IsMeasurableMap (fun x => lintegral nu (fun y => f (x, y))).
  Proof.
    pose proof (ismeasure_prod_measure_sf mu nu en).
    exact (measurable_slice_lintegral (fun x y => (x, y)) measurable_section_l mu nu
             (prod_measure mu nu) (measurable_section_measure_sf nu en) (fun E _ => idpath) f).
  Qed.

  Theorem tonelli_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu} (en : Exhaustion nu)
      (f : X * Y -> ennreal) `{IsMeasurableMap0 : !IsMeasurableMap f}
    : lintegral mu (fun x => lintegral nu (fun y => f (x, y))) = lintegral (prod_measure mu nu) f.
  Proof.
    pose proof (ismeasure_prod_measure_sf mu nu en).
    exact (lintegral_iterated (fun x y => (x, y)) measurable_section_l mu nu (prod_measure mu nu)
             (measurable_section_measure_sf nu en) (fun E _ => idpath) f).
  Qed.

  (** * 2. Integrating over [X] first *)

  (** [y ↦ μ(E^y)] is measurable: [E^y] is the section at [y] of the
      preimage of [E] under the swap. *)
  Lemma measurable_section_measure_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (em : Exhaustion mu) (E : X * Y -> HProp) (mE : measurable_prod E)
    : IsMeasurableMap (fun y => mu (section_r E y)).
  Proof.
    exact (measurable_section_measure_sf mu em (preimage swap_pair E)
             (measurable_preimage (f := swap_pair) E mE)).
  Qed.

  Theorem tonelli_measurable_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (em : Exhaustion mu) (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu}
      (en : Exhaustion nu) (f : X * Y -> ennreal) `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{HasTrChoice 0 nat}
    : IsMeasurableMap (fun y => lintegral mu (fun x => f (x, y))).
  Proof.
    pose proof (ismeasure_prod_measure_sf mu nu en).
    exact (measurable_slice_lintegral (fun y x => (x, y))
             (fun E mE y => measurable_section_r E mE y) nu mu (prod_measure mu nu)
             (measurable_section_measure_r mu em)
             (fun E mE => iterated_indicator_sf mu em nu en E mE) f).
  Qed.

  Theorem tonelli_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (em : Exhaustion mu) (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu}
      (en : Exhaustion nu) (f : X * Y -> ennreal) `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{HasTrChoice 0 nat}
    : lintegral nu (fun y => lintegral mu (fun x => f (x, y))) = lintegral (prod_measure mu nu) f.
  Proof.
    pose proof (ismeasure_prod_measure_sf mu nu en).
    exact (lintegral_iterated (fun y x => (x, y)) (fun E mE y => measurable_section_r E mE y)
             nu mu (prod_measure mu nu) (measurable_section_measure_r mu em)
             (fun E mE => iterated_indicator_sf mu em nu en E mE) f).
  Qed.

  Corollary tonelli `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (em : Exhaustion mu) (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu}
      (en : Exhaustion nu) (f : X * Y -> ennreal) `{IsMeasurableMap0 : !IsMeasurableMap f}
      `{HasTrChoice 0 nat}
    : lintegral mu (fun x => lintegral nu (fun y => f (x, y)))
      = lintegral nu (fun y => lintegral mu (fun x => f (x, y))).
  Proof. exact (tonelli_l mu nu en f @ (tonelli_r mu em nu en f)^). Qed.

End Tonelli.
