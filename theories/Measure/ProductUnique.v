(** The product of two finite measures is unique, and
    the two iterated integrals of an indicator agree. With [μ] finite too
    the product measure of Measure/ProductMeasure is finite, bounded by
    [μ(X) ν(Y)]. Any measure on [X × Y] giving each rectangle [A × B]
    the value [μ(A) ν(B)] is then finite and agrees with it on the
    π-system of rectangles and on the whole space, so by Dynkin's
    theorem (Measure/MeasureUnique) on every measurable subset. The image
    under the swap [Y × X → X × Y] of the product of [ν] and [μ] is such
    a measure, so [∫ μ(E^y) dν = ∫ ν(E_x) dμ] for measurable [E]. Both
    results take countable choice ([HasTrChoice 0 nat]), through which
    Measure/MeasureUnique reads the generated σ-algebra at the universe
    of the measures.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.36), for
    the statements; FormalML ProbTheory/ProductSpace ([product_ps_unique],
    commit 8ee433dc) read for the shape.

    Contents:
    1. Finiteness
    2. Uniqueness
    3. The two iterated integrals of an indicator

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, MeasurableMap, Borel,
    FiniteMeasure, ExtendedReal, ExtendedSeries, Measure, Integral, IntegralScaling,
    ExtendedToReal, MeasureUnique, ChangeOfVariables, ProductSigma,
    ProductMeasure; Reals Axioms; Hierarchy Operations, Notations,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel FiniteMeasure
  ExtendedReal ExtendedSeries Measure Integral IntegralScaling ExtendedToReal MeasureUnique
  ChangeOfVariables
  ProductSigma ProductMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Definition swap_pair {X Y : Type} (p : Y * X) : X * Y := (snd p, fst p).

Example swap_pair_at {X Y : Type} (x : X) (y : Y) : swap_pair (y, x) = (x, y) := idpath.

Section ProductUnique.

  Context `{Univalence} `{ExcludedMiddle} {X Y : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hmu : forall U, is_measurable U -> mu U <> infty)
    (nu : (Y -> HProp) -> ennreal) `{!IsMeasure nu} (hnu : forall V, is_measurable V -> nu V <> infty).

  Local Instance ismeasure_prod : IsMeasure (prod_measure mu nu)
    := ismeasure_prod_measure mu nu (measurable_section_measure nu hnu).

  (** * 1. Finiteness *)

  Lemma mult_finite (a b : ennreal) (ha : a <> infty) (hb : b <> infty) : a * b <> infty.
  Proof.
    revert ha hb. destruct a as [a | []], b as [b | []]; intros ha hb;
      [| destruct (hb idpath) | destruct (ha idpath) | destruct (ha idpath)].
    intros q. exact (inl_ne_inr _ _ q).
  Qed.

  Lemma rect_top : rect (⊤ : X -> HProp) (⊤ : Y -> HProp) = ⊤.
  Proof. apply path_subset; intros p w; [exact tt | exact (tt, tt)]. Qed.

  (** A measure with the product's value on [X × Y] is finite. *)
  Lemma measure_finite_of_rect (rho : (X * Y -> HProp) -> ennreal) `{!IsMeasure rho}
    (htop : rho ⊤ = mu ⊤ * nu ⊤) (E : X * Y -> HProp) (mE : measurable_prod E)
    : rho E <> infty.
  Proof.
    refine (finite_le _ _ (emeasure_mono rho E ⊤ mE measurable_top (fun _ _ => tt)) _).
    rewrite htop. exact (mult_finite _ _ (hmu _ measurable_top) (hnu _ measurable_top)).
  Qed.

  Lemma prod_measure_finite (E : X * Y -> HProp) (mE : measurable_prod E)
    : prod_measure mu nu E <> infty.
  Proof.
    refine (measure_finite_of_rect _ _ E mE).
    rewrite <- rect_top. exact (prod_measure_rect mu nu ⊤ ⊤ measurable_top (hnu _ measurable_top)).
  Qed.

  (** * 2. Uniqueness *)

  Theorem prod_measure_unique `{HasTrChoice 0 nat} (rho : (X * Y -> HProp) -> ennreal) `{!IsMeasure rho}
    (hrho : forall A B, is_measurable A -> is_measurable B -> rho (rect A B) = mu A * nu B)
    (E : X * Y -> HProp) (mE : measurable_prod E)
    : rho E = prod_measure mu nu E.
  Proof.
    assert (htop : rho ⊤ = mu ⊤ * nu ⊤).
    { rewrite <- rect_top. exact (hrho ⊤ ⊤ measurable_top measurable_top). }
    assert (hprod : forall A B, is_measurable A -> is_measurable B
                    -> prod_measure mu nu (rect A B) = mu A * nu B).
    { intros A B mA mB. exact (prod_measure_rect mu nu A B mA (hnu B mB)). }
    pose proof (isfinitemeasure_to_real_measurable rho (measure_finite_of_rect rho htop)).
    pose proof (isfinitemeasure_to_real_measurable (prod_measure mu nu) prod_measure_finite).
    refine ((of_real_to_real _ (measure_finite_of_rect rho htop E mE))^ @ _
            @ of_real_to_real _ (prod_measure_finite E mE)).
    assert (mC : forall V : X * Y -> HProp, is_rectangle V -> is_measurable V).
    { intros V [A [B [mA [mB p]]]]. destruct p. exact (measurable_rect A B mA mB). }
    assert (hC : forall V : X * Y -> HProp,
                 is_rectangle V -> to_real (rho V) = to_real (prod_measure mu nu V)).
    { intros V [A [B [mA [mB p]]]]. destruct p. apply ap.
      exact (hrho A B mA mB @ (hprod A B mA mB)^). }
    assert (ht : to_real (rho ⊤) = to_real (prod_measure mu nu ⊤)).
    { apply ap. rewrite <- rect_top.
      exact (hrho _ _ measurable_top measurable_top @ (hprod _ _ measurable_top measurable_top)^). }
    exact (ap of_real (measure_unique_choice (fun U => to_real (rho U))
                         (fun U => to_real (prod_measure mu nu U)) is_rectangle mC hC ht E mE)).
  Qed.

  (** * 3. The two iterated integrals of an indicator *)

  Lemma rect_swap (A : X -> HProp) (B : Y -> HProp)
    : preimage swap_pair (rect A B) = rect B A.
  Proof. apply path_subset; intros [y x] [a b]; exact (b, a). Qed.

  Global Instance measurable_swap_pair
    : @IsMeasurableMap (Y * X) (X * Y) measurable_prod measurable_prod swap_pair.
  Proof.
    refine (measurable_into_generated swap_pair is_rectangle _).
    intros V [A [B [mA [mB p]]]]. destruct p. rewrite rect_swap. exact (measurable_rect B A mB mA).
  Qed.

  Theorem iterated_indicator `{HasTrChoice 0 nat} (E : X * Y -> HProp) (mE : measurable_prod E)
    : lintegral nu (fun y => mu (section_r E y)) = lintegral mu (fun x => nu (section_l E x)).
  Proof.
    pose proof (ismeasure_prod_measure nu mu (measurable_section_measure mu hmu)).
    refine (prod_measure_unique (epushforward swap_pair (prod_measure nu mu)) _ E mE).
    intros A B mA mB. unfold epushforward. rewrite rect_swap.
    exact (prod_measure_rect nu mu B A mB (hmu A mA) @ ennreal_mult_comm _ _).
  Qed.

End ProductUnique.
