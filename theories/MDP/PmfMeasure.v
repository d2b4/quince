(** A finitely supported mass function as a probability measure on the
    discrete σ-algebra, and its expectation as a Lebesgue integral. The
    measure is the image, under the outcome map, of the measure of the
    finite probability space on the positions of the outcome list
    (PmfFinite); it gives a decidable event the total weight of the
    outcomes in it. Every real function is integrable for it, and its
    integral is the expectation under the mass function. Under return the
    measure is the Dirac measure at the outcome.

    Re-proved from FormalML CertRL/pmf_prob ([ps_pmf],
    [pmf_SimpleExpectation_value], [pmf_value_SimpleExpectation],
    [pmf_value_Expectation], [pmf_value_FiniteExpectation]; the module
    names no author; IBM's FormalML project).
    Changes: the measure an image of the finite space's measure rather
    than built from a mass function on a countable type with decidable
    equality, so the type of outcomes is arbitrary; the integral through
    the change of variables and the finite-space agreement of
    Probability/FiniteLebesgue, rather than through simple functions on a
    restricted range. Classical through [fin_prob]: [ExcludedMiddle] and
    [Univalence] as section hypotheses.

    Contents:
    1. The measure of a mass function
    2. Events
    3. The integral is the expectation

    Layer: MDP.
    Dependencies: Pmf, PmfExpectation, PmfFinite; Probability
    ProbabilityMeasure, FiniteSpace, Expectation, LebesgueExpectation,
    FiniteLebesgue; Measure SigmaAlgebra, MeasurableMap, Borel,
    FiniteMeasure, Pushforward, Measure, Integrable, ChangeOfVariables;
    Combinatorics FiniteSum; Reals Axioms, Ring; Hierarchy Operations,
    Notations, HPropLattice; HoTT Basics, Types, ExcludedMiddle,
    Spaces.List, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.List.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations HPropLattice.
From Quince.Combinatorics Require Import FiniteSum.
From Quince.Reals Require Import Axioms Ring.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure Pushforward Measure
  Integrable ChangeOfVariables.
From Quince.Probability Require Import ProbabilityMeasure FiniteSpace Expectation
  LebesgueExpectation FiniteLebesgue.
From Quince.MDP Require Import Pmf PmfExpectation PmfFinite.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The measure of a mass function *)

Section PmfMeasure.

  Context `{Univalence} `{ExcludedMiddle} {A : Type}.

  #[local] Instance measurable_pmf_type : Measurable A := measurable_discrete A.
  #[local] Instance issigmaalgebra_pmf_type : IsSigmaAlgebra A := issigmaalgebra_discrete A.
  #[local] Instance measurable_pmf_map (f : A -> R) : IsMeasurableMap f
    := measurable_from_discrete A f.

  #[local] Instance measurable_position (p : Pmf A) : Measurable (fp_outcome (pmf_fin_space p))
    := measurable_discrete _.
  #[local] Instance issigmaalgebra_position (p : Pmf A)
    : IsSigmaAlgebra (fp_outcome (pmf_fin_space p))
    := issigmaalgebra_discrete _.
  #[local] Instance measurable_pmf_fin_outcome (p : Pmf A) : IsMeasurableMap (pmf_fin_outcome p)
    := measurable_from_discrete _ _.

  Definition pmf_measure (p : Pmf A) : (A -> HProp) -> R
    := pushforward (pmf_fin_outcome p) (fin_prob (pmf_fin_space p)).

  Example pmf_measure_at (p : Pmf A) (U : A -> HProp)
    : pmf_measure p U = fin_prob (pmf_fin_space p) (fun k => U (pmf_fin_outcome p k))
    := idpath.

  Global Instance isprobabilitymeasure_pmf_measure (p : Pmf A)
    : IsProbabilityMeasure (pmf_measure p).
  Proof.
    snapply Build_IsProbabilityMeasure.
    - exact (isfinitemeasure_pushforward (pmf_fin_outcome p) _).
    - exact (probability_top (P := fin_prob (pmf_fin_space p))).
  Qed.

  (** * 2. Events *)

  Theorem pmf_measure_event (p : Pmf A) (b : A -> Bool)
    : pmf_measure p (fun a => Build_HProp (b a = true))
      = pmf_expect p (fun a => if b a then 1 else 0).
  Proof.
    exact (fin_prob_event (pmf_fin_space p) (fun k => b (pmf_fin_outcome p k))
           @ prob_pmf_fin_space p b).
  Qed.

  Theorem pmf_measure_ret (a : A) (U : A -> HProp) : pmf_measure (pmf_ret a) U = dirac a U.
  Proof.
    unfold pmf_measure, pushforward, fin_prob. refine (fsum_fin _ _ @ _).
    change (0 + 1 * dirac a U = dirac a U). ring_paths.
  Qed.

  (** * 3. The integral is the expectation *)

  Global Instance integrable_pmf_measure (p : Pmf A) (f : A -> R)
    : IsIntegrable (pmeasure (pmf_measure p)) f.
  Proof.
    exact (integrable_pushforward (pmf_fin_outcome p) (pmeasure (fin_prob (pmf_fin_space p))) f).
  Qed.

  Theorem pmf_measure_expectation (p : Pmf A) (f : A -> R)
    : expectation (pmf_measure p) f = pmf_expect p f.
  Proof.
    refine (integral_pushforward (pmf_fin_outcome p) (pmeasure (fin_prob (pmf_fin_space p))) f
            @ _).
    exact (expectation_finite (pmf_fin_space p) _ @ expect_pmf_fin_space p f).
  Qed.

End PmfMeasure.
