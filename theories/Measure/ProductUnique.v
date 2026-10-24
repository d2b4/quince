(** The product of two finite measures is unique. With [μ] finite too
    the product measure of Measure/ProductMeasure is finite, bounded by
    [μ(X) ν(Y)]. Any measure on [X × Y] giving each rectangle [A × B]
    the value [μ(A) ν(B)] is then finite and agrees with it on the
    π-system of rectangles and on the whole space, so by Dynkin's
    theorem (Measure/MeasureUnique) on every measurable subset. This
    takes countable choice ([HasTrChoice 0 nat]), through which
    Measure/MeasureUnique reads the generated σ-algebra at the universe
    of the measures. Without choice the same holds for a measure on any
    σ-algebra between the rectangles and the product one, on the
    σ-algebra the rectangles generate read one universe up
    ([prod_measure_unique_sub]); Probability/Freezing takes it for the
    law of a pair. The swap [Y × X → X × Y] is measurable and takes
    rectangles to rectangles; Measure/ProductSigmaUnique uses it to show
    [∫ μ(E^y) dν = ∫ ν(E_x) dμ] for measurable [E] and σ-finite
    measures, finite ones among them (SigmaFinite's [exhaustion_finite]).

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.36), for
    the statements; FormalML ProbTheory/ProductSpace ([product_ps_unique],
    commit 8ee433dc) read for the shape.

    Contents:
    1. Finiteness
    2. Uniqueness
    3. The swap of the factors

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, MeasurableMap, Borel,
    FiniteMeasure, ExtendedReal, ExtendedSeries, Measure,
    IntegralScaling, ExtendedToReal, MeasureUnique, ProductSigma,
    ProductMeasure; Reals Axioms; Hierarchy Operations, Notations,
    HPropLattice, Subsets, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel FiniteMeasure
  ExtendedReal ExtendedSeries Measure IntegralScaling ExtendedToReal MeasureUnique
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

  (** Without choice, for a measure [ρ] on a σ-algebra [M] between the
      rectangles and the product σ-algebra: [ρ] agrees with the product
      on the σ-algebra the rectangles generate, read one universe above
      [M]. [M] need not be the product σ-algebra itself; for the law of
      a pair it is the σ-algebra of the product sets whose preimage is
      measurable, which keeps the universe of the product σ-algebra free
      (Probability/Freezing). *)
  Theorem prod_measure_unique_sub (M : Measurable (X * Y)) (sM : @IsSigmaAlgebra (X * Y) M)
    (Msub : forall E, M E -> measurable_prod E)
    (Mrect : forall A B, is_measurable A -> is_measurable B -> M (rect A B))
    (rho : (X * Y -> HProp) -> ennreal) (irho : @IsMeasure (X * Y) M rho)
    (hrho : forall A B, is_measurable A -> is_measurable B -> rho (rect A B) = mu A * nu B)
    (E : X * Y -> HProp) (mE : measurable_generated is_rectangle E)
    : rho E = prod_measure mu nu E.
  Proof.
    assert (htop : rho ⊤ = mu ⊤ * nu ⊤).
    { rewrite <- rect_top. exact (hrho ⊤ ⊤ measurable_top measurable_top). }
    assert (hprod : forall A B, is_measurable A -> is_measurable B
                    -> prod_measure mu nu (rect A B) = mu A * nu B).
    { intros A B mA mB. exact (prod_measure_rect mu nu A B mA (hnu B mB)). }
    pose (ip := @Build_IsMeasure (X * Y) M (prod_measure mu nu) emeasure_bot
                  (fun U mU d => emeasure_sigma_additive U (fun n => Msub _ (mU n)) d)).
    assert (frho : forall U, M U -> rho U <> infty).
    { intros U mU.
      refine (finite_le _ _ (@emeasure_mono (X * Y) M sM rho irho _ _ U ⊤ mU
                               (@measurable_top _ M sM) (fun _ _ => tt)) _).
      rewrite htop. exact (mult_finite _ _ (hmu _ measurable_top) (hnu _ measurable_top)). }
    assert (fprod : forall U, M U -> prod_measure mu nu U <> infty)
      by (intros U mU; exact (prod_measure_finite U (Msub U mU))).
    pose proof (@isfinitemeasure_to_real_measurable _ _ (X * Y) M sM rho irho frho).
    pose proof (@isfinitemeasure_to_real_measurable _ _ (X * Y) M sM _ ip fprod).
    assert (mC : forall V : X * Y -> HProp, is_rectangle V -> M V).
    { intros V [A [B [mA [mB p]]]]. destruct p. exact (Mrect A B mA mB). }
    assert (hC : forall V : X * Y -> HProp,
                 is_rectangle V -> to_real (rho V) = to_real (prod_measure mu nu V)).
    { intros V [A [B [mA [mB p]]]]. destruct p. apply ap.
      exact (hrho A B mA mB @ (hprod A B mA mB)^). }
    assert (ht : to_real (rho ⊤) = to_real (prod_measure mu nu ⊤)).
    { apply ap. rewrite <- rect_top.
      exact (hrho _ _ measurable_top measurable_top @ (hprod _ _ measurable_top measurable_top)^). }
    destruct (@measure_agree_pi _ _ (X * Y) M sM (fun U => to_real (rho U))
                (fun U => to_real (prod_measure mu nu U)) _ _ is_rectangle _ mC hC ht E mE)
      as [mEM hE].
    exact ((of_real_to_real _ (frho E mEM))^ @ ap of_real hE @ of_real_to_real _ (fprod E mEM)).
  Qed.

  (** * 3. The swap of the factors *)

  Lemma rect_swap (A : X -> HProp) (B : Y -> HProp)
    : preimage swap_pair (rect A B) = rect B A.
  Proof. apply path_subset; intros [y x] [a b]; exact (b, a). Qed.

  Global Instance measurable_swap_pair
    : @IsMeasurableMap (Y * X) (X * Y) measurable_prod measurable_prod swap_pair.
  Proof.
    refine (measurable_into_generated swap_pair is_rectangle _).
    intros V [A [B [mA [mB p]]]]. destruct p. rewrite rect_swap. exact (measurable_rect B A mB mA).
  Qed.

End ProductUnique.
