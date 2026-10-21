(** Weak convergence of laws on the reals. A sequence [Q n] of
    probability measures on the Borel reals converges weakly to [Q0]
    ([weak_conv Q Q0]) when the expectation of every bounded continuous
    function [g] under [Q n] tends to its expectation under [Q0].
    Random variables [f n] converge in distribution to [f0]
    ([converges_in_distribution]) when their laws converge weakly.

    The continuous mapping theorem: a continuous [h] carries weak
    convergence of laws to weak convergence of their images under [h]
    ([continuous_mapping]), since [g ∘ h] is bounded and continuous
    whenever [g] is; for random variables, [h ∘ f n] converges in
    distribution to [h ∘ f0] ([continuous_mapping_rv]). Random
    variables that converge at every point converge in distribution
    ([converges_in_distribution_of_pointwise]), by dominated
    convergence with the bound of [g] as the dominating constant.

    Original over LebesgueExpectation, RandomVariable and Measure
    DominatedConvergence; Avigad, Hölzl and Serafin, A formally
    verified proof of the central limit theorem, arXiv 1405.7012v3,
    section 4.1 (pages 24 and 25), condition 3 of the Portmanteau
    theorem there, for the definition. Weak convergence is stated by
    test functions; WeakDistribution derives the convergence of
    distribution functions at continuity points, the paper's definition.

    Contents:
    1. Weak convergence and convergence in distribution
    2. The continuous mapping theorem
    3. Pointwise convergence gives convergence in distribution
    4. Examples

    Layer: Probability.
    Dependencies: ProbabilityMeasure, RandomVariable,
    LebesgueExpectation; Measure SigmaAlgebra, MeasurableMap, Borel,
    Measure, MeasurableReal, Integral, Integrable, DominatedConvergence;
    Analysis Sequences, FunctionLimits, Continuity; Reals Axioms, Abs;
    Hierarchy Operations, Notations, Orders, HPropLattice; HoTT Basics,
    Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integral
  Integrable DominatedConvergence.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Weak convergence and convergence in distribution *)

Definition weak_conv `{Univalence} `{ExcludedMiddle} (Q : nat -> (R -> HProp) -> R)
  (Q0 : (R -> HProp) -> R) : Type
  := forall g : R -> R, (forall x, continuity_pt g x) -> forall c : R, (forall x, Rabs (g x) ≤ c)
     -> Un_cv (fun n => expectation (Q n) g) (expectation Q0 g).

Definition converges_in_distribution `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : nat -> X -> R) (f0 : X -> R) : Type
  := weak_conv (fun n => law P (f n)) (law P f0).

Section Weak.

  Context `{Univalence} `{ExcludedMiddle}.

  (** A continuous function on the reals is Borel measurable. *)
  Definition measurable_continuous_R (g : R -> R) (cg : forall x, continuity_pt g x)
    : IsMeasurableMap g
    := @measurable_real_continuous _ _ R _ _ idmap _ g (iscontinuous_of_pt g cg).

  (** * 2. The continuous mapping theorem *)

  Theorem continuous_mapping (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (h : R -> R) (ch : forall x, continuity_pt h x) (w : weak_conv Q Q0)
    : weak_conv (fun n => law (Q n) h) (law Q0 h).
  Proof.
    intros g cg c bg.
    pose proof (measurable_continuous_R h ch). pose proof (measurable_continuous_R g cg).
    rewrite (expectation_law Q0 h g).
    refine (transport (fun s => Un_cv s _) (path_forall _ _ (fun n => (expectation_law (Q n) h g)^)) _).
    exact (w (fun x => g (h x)) (fun x => continuity_pt_comp h g x (ch x) (cg (h x))) c
             (fun x => bg (h x))).
  Qed.

  Corollary continuous_mapping_rv {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    `{!IsProbabilityMeasure P} (f : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    (f0 : X -> R) `{!IsMeasurableMap f0} (h : R -> R) (ch : forall x, continuity_pt h x)
    (w : converges_in_distribution P f f0)
    : converges_in_distribution P (fun n x => h (f n x)) (fun x => h (f0 x)).
  Proof. exact (continuous_mapping (fun n => law P (f n)) (law P f0) h ch w). Qed.

  (** * 3. Pointwise convergence gives convergence in distribution *)

  Theorem converges_in_distribution_of_pointwise {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f : nat -> X -> R)
    `{forall n, IsMeasurableMap (f n)} (f0 : X -> R) `{!IsMeasurableMap f0}
    (hf : forall x, Un_cv (fun n => f n x) (f0 x))
    : converges_in_distribution P f f0.
  Proof.
    intros g cg c bg.
    pose proof (measurable_continuous_R g cg).
    rewrite (expectation_law P f0 g).
    refine (transport (fun s => Un_cv s _) (path_forall _ _ (fun n => (expectation_law P (f n) g)^)) _).
    exact (dominated_convergence (pmeasure P) (fun n x => g (f n x))
             (fun n => @measurable_real_continuous _ _ X _ _ (f n) _ g (iscontinuous_of_pt g cg))
             (fun x => g (f0 x)) (fun x => continuity_seq g _ (f0 x) (cg (f0 x)) (hf x))
             (fun _ => c) (fun n x => bg (f n x))).
  Qed.

End Weak.

(** * 4. Examples *)

Example weak_conv_at `{Univalence} `{ExcludedMiddle} (Q : nat -> (R -> HProp) -> R)
  (Q0 : (R -> HProp) -> R)
  : weak_conv Q Q0
    = forall g : R -> R, (forall x, continuity_pt g x) -> forall c : R, (forall x, Rabs (g x) ≤ c)
      -> Un_cv (fun n => expectation (Q n) g) (expectation Q0 g)
  := idpath.

Example converges_in_distribution_self `{Univalence} `{ExcludedMiddle} {X : Type}
  `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f0 : X -> R)
  `{!IsMeasurableMap f0}
  : converges_in_distribution P (fun _ => f0) f0
  := converges_in_distribution_of_pointwise P (fun _ => f0) f0
       (fun x => Un_cv_const (f0 x)).
