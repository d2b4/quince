(** Uniqueness of the product of two σ-finite measures, and the two
    iterated integrals of an indicator. With exhaustions [X_k] of [μ]
    and [Y_k] of [ν], the rectangles [X_k × Y_k] exhaust [X × Y]. A
    measure [ρ] giving each rectangle [A × B] the value [μ(A) ν(B)],
    restricted to [X_k × Y_k], gives it [μ_k(A) ν_k(B)] for the finite
    restrictions [μ_k], [ν_k], so by Measure/ProductUnique it is their
    product; so is the restriction of the product measure, and both
    measures are the suprema of their restrictions. As in the finite
    case the swapped product is such a measure, so
    [∫ μ(E^y) dν = ∫ ν(E_x) dμ]; both results take countable choice.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.36), for
    the statements.

    Contents:
    1. The product exhaustion
    2. Uniqueness
    3. The two iterated integrals of an indicator

    Layer: Measure.
    Dependencies: SigmaAlgebra, MeasurableMap, ExtendedReal, Measure,
    DisjointDifferences, Integral, ChangeOfVariables, ProductSigma,
    ProductMeasure, ProductUnique, SigmaFinite, ProductSigmaFinite;
    Hierarchy Operations, Notations, HPropLattice, Subsets; HoTT
  Basics, Types, Truncations, ExcludedMiddle, Hierarchy/Projective, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal Measure
  DisjointDifferences Integral ChangeOfVariables ProductSigma ProductMeasure ProductUnique
  SigmaFinite ProductSigmaFinite.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section ProductSigmaUnique.

  Context `{Univalence} `{ExcludedMiddle} {X Y : Type} `{IsSigmaAlgebra X} `{IsSigmaAlgebra Y}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (em : Exhaustion mu)
    (nu : (Y -> HProp) -> ennreal) `{!IsMeasure nu} (en : Exhaustion nu).

  (** * 1. The product exhaustion *)

  Definition exh_rect (k : nat) : X * Y -> HProp := rect (exh_set em k) (exh_set en k).

  Example exh_rect_at (k : nat) (x : X) (y : Y)
    : exh_rect k (x, y) = exh_set em k x ⊓ exh_set en k y := idpath.

  Lemma measurable_exh_rect (k : nat) : measurable_prod (exh_rect k).
  Proof. exact (measurable_rect _ _ (exh_measurable em k) (exh_measurable en k)). Qed.

  Lemma exh_rect_increasing (k : nat) : subset (exh_rect k) (exh_rect (S k)).
  Proof. intros p w. exact (exh_increasing em k _ (fst w), exh_increasing en k _ (snd w)). Qed.

  Lemma exh_rect_cover (p : X * Y) : merely {k : nat & exh_rect k p}.
  Proof.
    destruct p as [x y]. pose proof (exh_cover em x) as cx. pose proof (exh_cover en y) as cy.
    strip_truncations. destruct cx as [i hi], cy as [j hj]. apply tr. exists (nat_max i j).
    exact (increasing_le _ (exh_increasing em) i _ (leq_nat_max_l i j) x hi,
           increasing_le _ (exh_increasing en) j _ (leq_nat_max_r i j) y hj).
  Qed.

  Lemma rect_meet (A A' : X -> HProp) (B B' : Y -> HProp)
    : rect A B ⊓ rect A' B' = rect (A ⊓ A') (B ⊓ B').
  Proof.
    apply path_subset; intros p w.
    - exact ((fst (fst w), fst (snd w)), (snd (fst w), snd (snd w))).
    - exact ((fst (fst w), fst (snd w)), (snd (fst w), snd (snd w))).
  Qed.

  (** * 2. Uniqueness *)

  Lemma restrict_rect (rho : (X * Y -> HProp) -> ennreal)
    (hrho : forall A B, is_measurable A -> is_measurable B -> rho (rect A B) = mu A * nu B)
    (k : nat) (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A) (mB : is_measurable B)
    : restrict rho (exh_rect k) (rect A B)
      = restrict mu (exh_set em k) A * restrict nu (exh_set en k) B.
  Proof.
    unfold restrict, exh_rect. rewrite rect_meet.
    exact (hrho _ _ (measurable_meet _ _ mA (exh_measurable em k))
             (measurable_meet _ _ mB (exh_measurable en k))).
  Qed.

  Theorem prod_measure_unique_sf `{HasTrChoice 0 nat} (rho : (X * Y -> HProp) -> ennreal)
    `{!IsMeasure rho}
    (hrho : forall A B, is_measurable A -> is_measurable B -> rho (rect A B) = mu A * nu B)
    (E : X * Y -> HProp) (mE : measurable_prod E)
    : rho E = prod_measure mu nu E.
  Proof.
    pose proof (ismeasure_prod_measure_sf mu nu en).
    rewrite (emeasure_sup_restrict rho exh_rect measurable_exh_rect exh_rect_increasing
               exh_rect_cover E mE).
    rewrite (emeasure_sup_restrict (prod_measure mu nu) exh_rect measurable_exh_rect
               exh_rect_increasing exh_rect_cover E mE).
    apply ap. apply path_forall. intros k.
    pose proof (ismeasure_restrict rho _ (measurable_exh_rect k)).
    pose proof (ismeasure_restrict (prod_measure mu nu) _ (measurable_exh_rect k)).
    pose proof (ismeasure_restrict mu _ (exh_measurable em k)).
    pose proof (ismeasure_restrict nu _ (exh_measurable en k)).
    pose proof (restrict_finite mu _ (exh_measurable em k) (exh_finite em k)) as hm.
    pose proof (restrict_finite nu _ (exh_measurable en k) (exh_finite en k)) as hn.
    refine (prod_measure_unique _ hm _ hn _ (restrict_rect rho hrho k) E mE @ _).
    exact (prod_measure_unique _ hm _ hn _
             (restrict_rect _ (prod_measure_rect_sf mu nu en) k) E mE)^.
  Qed.

  (** * 3. The two iterated integrals of an indicator *)

  Theorem iterated_indicator_sf `{HasTrChoice 0 nat} (E : X * Y -> HProp)
    (mE : measurable_prod E)
    : lintegral nu (fun y => mu (section_r E y)) = lintegral mu (fun x => nu (section_l E x)).
  Proof.
    pose proof (ismeasure_prod_measure_sf nu mu em).
    refine (prod_measure_unique_sf (epushforward swap_pair (prod_measure nu mu)) _ E mE).
    intros A B mA mB. unfold epushforward. rewrite rect_swap.
    exact (prod_measure_rect_sf nu mu em B A mB mA @ ennreal_mult_comm _ _).
  Qed.

End ProductSigmaUnique.
