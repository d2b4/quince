(** Fubini's theorem. For σ-finite measures [μ] on [X] and [ν] on [Y]
    and [f : X × Y -> R] integrable against [μ × ν]: for almost every
    [x] the slice [f(x, ·)] is integrable against [ν], the map
    [x ↦ ∫ f(x, y) dν(y)] is integrable against [μ], and
    [∫ (∫ f(x, y) dν(y)) dμ(x) = ∫ f d(μ × ν)]; the same holds with the
    roles of [X] and [Y] exchanged, so the two iterated integrals are
    equal. Both orders are Measure/IteratedIntegrable on [X × Y], with
    the hypotheses Measure/Tonelli gives it; as there, no swap of the
    factors is used. The order over [X] first takes countable choice.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.37 b),
    for the statement.

    Contents:
    1. Integrating over [Y] first
    2. Integrating over [X] first
    3. Bounded integrands on finite measures

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Abs.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal Measure Integrable
  AlmostEverywhere ProductSigma ProductMeasure SigmaFinite ProductSigmaFinite ProductSigmaUnique
  Tonelli IteratedIntegrable Borel IndicatorReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section Fubini.

  Context {X Y : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal)
    (em : Exhaustion mu) (nu : (Y -> HProp) -> ennreal) (en : Exhaustion nu) (f : X * Y -> R).

  Local Instance ismeasure_prod_fubini `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} : IsMeasure (prod_measure mu nu)
    := ismeasure_prod_measure_sf mu nu en.

  (** * 1. Integrating over [Y] first *)

  Theorem fubini_ae_integrable_l `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f}
      : ae mu (fun x => IsIntegrable nu (fun y => f (x, y))).
  Proof.
    exact (ae_integrable_slice (fun x y => (x, y)) measurable_section_l mu nu (prod_measure mu nu)
             (measurable_section_measure_sf nu en) (fun E _ => idpath) f).
  Qed.

  Theorem fubini_integrable_l `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f}
      : IsIntegrable mu (fun x => integral nu (fun y => f (x, y))).
  Proof.
    exact (integrable_slice_integral (fun x y => (x, y)) measurable_section_l mu nu
             (prod_measure mu nu) (measurable_section_measure_sf nu en) (fun E _ => idpath) f).
  Qed.

  Theorem fubini_l `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f}
    : integral mu (fun x => integral nu (fun y => f (x, y))) = integral (prod_measure mu nu) f.
  Proof.
    exact (integral_slice_integral (fun x y => (x, y)) measurable_section_l mu nu
             (prod_measure mu nu) (measurable_section_measure_sf nu en) (fun E _ => idpath) f).
  Qed.

  (** * 2. Integrating over [X] first *)

  Theorem fubini_ae_integrable_r `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f} `{HasTrChoice 0 nat}
    : ae nu (fun y => IsIntegrable mu (fun x => f (x, y))).
  Proof.
    exact (ae_integrable_slice (fun y x => (x, y)) (fun E mE y => measurable_section_r E mE y)
             nu mu (prod_measure mu nu) (measurable_section_measure_r mu em)
             (fun E mE => iterated_indicator_sf mu em nu en E mE) f).
  Qed.

  Theorem fubini_integrable_r `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f} `{HasTrChoice 0 nat}
    : IsIntegrable nu (fun y => integral mu (fun x => f (x, y))).
  Proof.
    exact (integrable_slice_integral (fun y x => (x, y))
             (fun E mE y => measurable_section_r E mE y) nu mu (prod_measure mu nu)
             (measurable_section_measure_r mu em)
             (fun E mE => iterated_indicator_sf mu em nu en E mE) f).
  Qed.

  Theorem fubini_r `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f} `{HasTrChoice 0 nat}
    : integral nu (fun y => integral mu (fun x => f (x, y))) = integral (prod_measure mu nu) f.
  Proof.
    exact (integral_slice_integral (fun y x => (x, y))
             (fun E mE y => measurable_section_r E mE y) nu mu (prod_measure mu nu)
             (measurable_section_measure_r mu em)
             (fun E mE => iterated_indicator_sf mu em nu en E mE) f).
  Qed.

  Corollary fubini `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      `{IsIntegrable0 : !IsIntegrable (prod_measure mu nu) f} `{HasTrChoice 0 nat}
    : integral mu (fun x => integral nu (fun y => f (x, y)))
      = integral nu (fun y => integral mu (fun x => f (x, y))).
  Proof. exact (fubini_l @ fubini_r^). Qed.

End Fubini.

(** * 3. Bounded integrands on finite measures

    Outside the section, so that the lemma has its own universes. *)

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** A bounded measurable function on a product of finite measures has a
    measurable integral over the second factor. *)
Lemma measurable_param_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    {Y Z : Type} `{IsSigmaAlgebra Y}
  `{IsSigmaAlgebra Z}
  (lam : (Y -> HProp) -> ennreal) `{!IsMeasure lam} (hl : lam ⊤ <> infty)
  (nu : (Z -> HProp) -> ennreal) `{!IsMeasure nu} (hn : nu ⊤ <> infty)
  (F : Y * Z -> R) `{!IsMeasurableMap F} (B : R) (hB : forall p, Rabs (F p) ≤ B)
  : IsMeasurableMap (fun y => integral nu (fun z => F (y, z))).
Proof.
  set (ez := exhaustion_finite nu hn).
  pose proof (ismeasure_prod_measure_sf lam nu ez) as mp.
  assert (ht : prod_measure lam nu ⊤ <> infty).
  { assert (e : (⊤ : Y * Z -> HProp) = rect ⊤ ⊤).
    { apply path_subset; intros p a; [exact (tt, tt) | exact tt]. }
    rewrite e, (prod_measure_rect_sf lam nu ez ⊤ ⊤ measurable_top measurable_top).
    exact (mult_ne_infty _ _ hl hn). }
  pose proof (integrable_bounded_finite (prod_measure lam nu) ht F B hB) as i.
  pose proof (fubini_integrable_l lam nu ez F) as j. exact _.
Qed.
