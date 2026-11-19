(** The central limit theorem for the score. Let [Y k : Ω → X] be
    independent observations with one law, the measure with density
    [p θ₀] over [μ], for a regular model [p] (FisherInformation). The
    scores [ℓ'(θ₀, Y k) = score p p' θ₀ (Y k)] are then i.i.d. real
    variables with mean [E_θ₀ score = 0] ([score_mean]) and variance the
    Fisher information [I(θ₀) = E_θ₀ score²], each computed by the
    change of variables along [Y k] and the integral against a measure
    with a density ([sample_score_expectation]). When [I(θ₀) > 0],
    LindebergLevy's [lindeberg_levy] gives
    [Σ_{k ≤ n} ℓ'(θ₀, Y k) / √(I(θ₀) (n + 1)) → N(0, 1)] in law
    ([score_clt]).

    The limit is the standard normal, with [√(I (n + 1))] in place of
    [√(n + 1)], rather than [N(0, I)]: the standardised form needs no
    equality of the laws [N(0, 1) ∘ (c ·)⁻¹] and [N(0, c²)].

    Original. Step 1 of the route in the repository's hints for section
    22, "Maximum likelihood (b)", which follows the heuristic proof of
    Balakrishnan, 36-705 Intermediate Statistics, Lecture 19 (CMU, Fall
    2019), Theorem 19.1 and its proof (pp. 19-3 and 19-4), whose
    central limit theorem for the score this is.

    Contents:
    1. The score of a sample
    2. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure Integrable
  MeasurableReal ChangeOfVariables WithDensity.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  WeakConvergence Independence IndependentSample Density NormalDensity DensityMeasure
  LindebergLevy.
From Quince.Statistics Require Import FisherInformation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The score of a sample *)

Section ScoreNormal.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (p p' : R -> X -> R) (th0 : R) {Om : Type} `{Measurable Om}
    `{!IsSigmaAlgebra Om} (P : (Om -> HProp) -> R) (Y : nat -> Om -> X)
    (hY : forall k, IsMeasurableMap (Y k)) (hind : IndependentSeq P Y) (hident : IdenticalLaws P Y).

  (** The mean of [g ∘ Y 0] is [E_θ₀ g]. *)
  Lemma sample_score_expectation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsRegularModel0 : !IsRegularModel mu p p'}
      `{IsMeasurableMap0 : !IsMeasurableMap (p th0)}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hlaw : epushforward (Y 0%nat) (pmeasure P) = with_density mu (p th0))
      (g : X -> R) `{!IsMeasurableMap g}
    : expectation P (fun w => g (Y 0%nat w)) = model_expect mu p th0 g.
  Proof.
    pose proof (hY 0%nat). unfold expectation, model_expect.
    rewrite <- (integral_pushforward (Y 0%nat) (pmeasure P) g), hlaw.
    exact (integral_with_density mu (p th0) (fun x => Rlt_le_incl _ _ (regular_pos mu th0 x)) g).
  Qed.

  (** [g ∘ Y 0] is integrable when [g p θ₀] is. *)
  Lemma sample_score_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsRegularModel0 : !IsRegularModel mu p p'}
      `{IsMeasurableMap0 : !IsMeasurableMap (p th0)}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hlaw : epushforward (Y 0%nat) (pmeasure P) = with_density mu (p th0))
      (g : X -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable mu (fun x => g x * p th0 x)}
    : IsIntegrable (pmeasure P) (fun w => g (Y 0%nat w)).
  Proof.
    pose proof (hY 0%nat).
    pose proof (integrable_with_density mu (p th0)
                  (fun x => Rlt_le_incl _ _ (regular_pos mu th0 x)) g) as k.
    rewrite <- hlaw in k. exact (integrable_of_pushforward (Y 0%nat) (pmeasure P) g).
  Qed.

  (** The normalised score sum converges in law to the standard normal. *)
  Theorem score_clt `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsRegularModel0 : !IsRegularModel mu p p'}
      `{IsMeasurableMap0 : !IsMeasurableMap (p th0)}
      `{IsMeasurableMap1 : !IsMeasurableMap (score p p' th0)}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hlaw : epushforward (Y 0%nat) (pmeasure P) = with_density mu (p th0))
      (g : X -> R) `{!IsIntegrable mu g} (delta : R) (hdelta : 0 < delta)
    (hdom : forall s x, Rabs (s - th0) < delta -> Rabs (p' s x) ≤ g x)
    `{!IsIntegrable mu (fun x => score p p' th0 x * score p p' th0 x * p th0 x)}
    (hI : 0 < fisher_info mu p p' th0)
    : weak_conv (fun n => law P (fun w => sum_range (fun k => score p p' th0 (Y k w)) (S n)
                                          / (sqrt (fisher_info mu p p' th0) * sqrt (INR (S n)))))
        (dprob (normal_density 0 1 Rlt_0_1)).
  Proof.
    pose proof (_ : IsMeasurableMap (score p p' th0)) as ms.
    pose proof (measurable_real_mult (score p p' th0) (score p p' th0)) as ms2.
    pose proof (sample_score_integrable hlaw (fun x => score p p' th0 x * score p p' th0 x)
                  (IsIntegrable0 := ltac:(cbv beta; exact _))) as i2.
    set (s := score p p' th0) in *.
    pose proof (fun k => measurable_compose (Y k) s (IsMeasurableMap0 := hY k)) as hm.
    refine (lindeberg_levy P (fun k w => s (Y k w)) hm _ _ (sqrt (fisher_info mu p p' th0))
              (sqrt_lt_pos _ hI) _ _).
    - exact (independent_seq_real P Y hind (fun _ => s) (fun _ => ms)).
    - intros k V mV. exact (hident k (preimage s V) (ms V mV)).
    - rewrite (sample_score_expectation hlaw s). exact (score_mean mu p p' th0 g delta hdelta hdom).
    - rewrite (sample_score_expectation hlaw (fun x => s x * s x)).
      exact (sqrt_sqrt _ (Rlt_le_incl _ _ hI))^.
  Qed.

End ScoreNormal.

(** * 2. Examples *)

(** The variance in [score_clt] is the Fisher information: [E_θ score²]. *)
Example score_clt_variance `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (p p' : R -> X -> R) (th : R)
  : fisher_info mu p p' th = model_expect mu p th (fun x => score p p' th x * score p p' th x)
  := idpath.
