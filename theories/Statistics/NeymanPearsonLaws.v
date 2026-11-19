(** The Neyman–Pearson lemma for two arbitrary laws. Statistics/NeymanPearson
    and NeymanPearsonUnique take densities [p₀], [p₁] over a common
    measure [μ] as given. For two probability measures [P₀], [P₁] on the
    same space there always is one: [μ = P₀ + P₁] ([np_dominating]) is
    finite and dominates both, so each [Pᵢ] has a Radon–Nikodym density
    [pᵢ] over it ([law_density_exists], from Measure/RadonNikodym, which
    asks for countable choice). A law density ([IsLawDensity]) turns an
    expectation into an integral against [μ]: [E_P g = ∫ g p dμ] for
    measurable [g] ([law_density_expectation]). So the likelihood-ratio
    test [np_test p₀ p₁ c γ], read through the laws' expectations, is
    most powerful ([neyman_pearson_laws]), and a test as powerful agrees
    with it [μ]-almost everywhere off the tie set ([np_unique_laws]).

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Theorem 7.1 (ii) and (iii) (p. 518), whose
    hypothesis is densities over a common σ-finite measure; here that
    measure is built. The test is given by [c ≥ 0] and [γ ∈ [0, 1]], not
    by a level [α]: part (i) is Statistics/NeymanPearsonLevel's, over
    densities. Part (iii) holds off the tie set, as
    Statistics/NeymanPearsonUnique explains. Under [Univalence] and
    [ExcludedMiddle], and countable choice for the densities.

    Contents:
    1. The dominating measure and law densities
    2. Expectations as integrals against the dominating measure
    3. The Neyman–Pearson lemma for laws

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived .
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith Measure Integrable AlmostEverywhere SigmaFinite WithDensity MeasureAgree MeasurePlus
  RadonNikodym.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.Statistics Require Import NeymanPearson NeymanPearsonUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section NeymanPearsonLaws.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (P0 P1 : (X -> HProp) -> R).

  (** * 1. The dominating measure and law densities *)

  (** [μ = P₀ + P₁]. *)
  Definition np_dominating `{lem : ExcludedMiddle} `{ua : Univalence} : (X -> HProp) -> ennreal
    := measure_plus (pmeasure P0) (pmeasure P1).

  Example np_dominating_at `{lem : ExcludedMiddle} `{ua : Univalence} (U : X -> HProp)
    : np_dominating U = of_real (P0 U) + of_real (P1 U) := idpath.

  #[local] Instance ismeasure_np_dominating `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
      `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} : IsMeasure np_dominating.
  Proof. unfold np_dominating. exact _. Qed.

  Lemma np_dominating_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      : np_dominating top <> infty.
  Proof. apply measure_plus_finite; apply of_real_ne_infty. Qed.

  Lemma abs_cont_np_dominating_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      : abs_cont (pmeasure P0) np_dominating.
  Proof. intros U _ z. exact (ennreal_plus_eq_zero_l _ _ z). Qed.

  Lemma abs_cont_np_dominating_1 `{lem : ExcludedMiddle} `{ua : Univalence}
      : abs_cont (pmeasure P1) np_dominating.
  Proof. intros U _ z. exact (ennreal_plus_eq_zero_r _ _ z). Qed.

  (** [p] is a density of the law [P] over [μ]. *)
  Definition IsLawDensity `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : (X -> HProp) -> R) (p : X -> R) : Type
    := IsMeasurableMap p * (forall x, 0 ≤ p x)
       * (forall U, is_measurable U -> pmeasure P U = with_density np_dominating p U).

  Example islawdensity_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : (X -> HProp) -> R) (p : X -> R)
    : IsLawDensity P p
      = prod (prod (IsMeasurableMap p) (forall x, 0 ≤ p x))
          (forall U, is_measurable U -> of_real (P U) = with_density np_dominating p U)
    := idpath.

  Theorem law_density_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
      `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1}
      `{HasTrChoice 0 nat} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (ac : abs_cont (pmeasure P) np_dominating)
    : merely {p : X -> R & IsLawDensity P p}.
  Proof.
    pose proof (radon_nikodym np_dominating (pmeasure P)
                  (exhaustion_finite _ np_dominating_finite) (of_real_ne_infty _) ac) as r.
    strip_truncations. destruct r as [p [[m n] e]]. exact (tr (p; ((m, n), e))).
  Qed.

  Corollary np_densities_exist `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
      `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} `{HasTrChoice 0 nat}
    : merely {p0 : X -> R & {p1 : X -> R & prod (IsLawDensity P0 p0) (IsLawDensity P1 p1)}}.
  Proof.
    pose proof (law_density_exists P0 abs_cont_np_dominating_0) as r0.
    pose proof (law_density_exists P1 abs_cont_np_dominating_1) as r1.
    strip_truncations. destruct r0 as [p0 h0], r1 as [p1 h1].
    exact (tr (p0; (p1; (h0, h1)))).
  Qed.

  (** * 2. Expectations as integrals against the dominating measure *)

  Section Density.

    Context (P : (X -> HProp) -> R) (p : X -> R).

    Lemma law_density_expectation `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
        `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} (hp : IsLawDensity P p)
        (g : X -> R) `{!IsMeasurableMap g}
      : expectation P g = integral np_dominating (fun x => g x * p x).
    Proof.
      destruct hp as [[m n] e].
      exact (integral_agree _ _ e g @ integral_with_density np_dominating p n g).
    Qed.

    Lemma integrable_law_density `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
        `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1}
        `{IsProbabilityMeasure2 : !IsProbabilityMeasure P} (hp : IsLawDensity P p)
        : IsIntegrable np_dominating p.
    Proof.
      destruct hp as [[m n] e].
      pose proof (integrable_agree _ _ e (fun _ => 1)) as i.
      pose proof (integrable_of_with_density np_dominating p n (fun _ => 1)) as j.
      assert (q : (fun x => 1 * p x) = p) by (apply path_forall; intro x; cring_paths).
      rewrite q in j. exact j.
    Qed.

  End Density.

  (** * 3. The Neyman–Pearson lemma for laws *)

  Section Laws.

    Context (p0 p1 : X -> R) (c gam : R) (hc : 0 ≤ c) (hg : 0 ≤ gam) (hg1 : gam ≤ 1) (phi : X -> R).

    #[local] Instance integrable_p0 `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
        `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} (h0 : IsLawDensity P0 p0)
        : IsIntegrable np_dominating p0
      := integrable_law_density P0 p0 h0.
    #[local] Instance integrable_p1 `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
        `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} (h1 : IsLawDensity P1 p1)
        : IsIntegrable np_dominating p1
      := integrable_law_density P1 p1 h1.

    Local Notation delta := (np_test p0 p1 c gam).

    Theorem neyman_pearson_laws `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
        `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} (h0 : IsLawDensity P0 p0)
        (h1 : IsLawDensity P1 p1) (tphi : IsTest phi)
        (hlev : expectation P0 phi ≤ expectation P0 delta)
      : expectation P1 phi ≤ expectation P1 delta.
    Proof.
      pose proof (integrable_p0 h0). pose proof (integrable_p1 h1).
      pose proof (fst (np_test_is_test np_dominating p0 p1 c gam hg hg1)).
      pose proof (fst tphi).
      rewrite (law_density_expectation P0 p0 h0 phi),
        (law_density_expectation P0 p0 h0 delta) in hlev.
      rewrite (law_density_expectation P1 p1 h1 phi), (law_density_expectation P1 p1 h1 delta).
      exact (neyman_pearson np_dominating p0 p1 c gam hc hg hg1 phi tphi hlev).
    Qed.

    Theorem np_unique_laws `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P0}
        `{IsProbabilityMeasure1 : !IsProbabilityMeasure P1} (h0 : IsLawDensity P0 p0)
        (h1 : IsLawDensity P1 p1) (tphi : IsTest phi)
        (hlev : expectation P0 phi ≤ expectation P0 delta)
      (hpow : expectation P1 delta ≤ expectation P1 phi)
      : ae np_dominating (fun x => np_gap p0 p1 c x <> 0 -> phi x = delta x).
    Proof.
      pose proof (integrable_p0 h0). pose proof (integrable_p1 h1).
      pose proof (fst (np_test_is_test np_dominating p0 p1 c gam hg hg1)).
      pose proof (fst tphi).
      rewrite (law_density_expectation P0 p0 h0 phi),
        (law_density_expectation P0 p0 h0 delta) in hlev.
      rewrite (law_density_expectation P1 p1 h1 phi),
        (law_density_expectation P1 p1 h1 delta) in hpow.
      exact (np_unique np_dominating p0 p1 c gam hc hg hg1 phi tphi hlev hpow).
    Qed.

  End Laws.

End NeymanPearsonLaws.
