(** A sample from a density, and its strong law. The observations are
    maps [Y k : Ω → X] on a probability space, measurable, pairwise
    independent in the sense that events [Y i ∈ A] and [Y j ∈ B] are
    independent for [i ≠ j] and measurable [A], [B], identically
    distributed, and with law [p θ₀ μ], the measure with density [p θ₀]
    over [μ]. For a measurable [g : X → R] with [g p θ₀] integrable the
    real variables [g ∘ Y k] then satisfy the hypotheses of Etemadi's
    strong law, and the mean of [g ∘ Y O] is [∫ g p θ₀ dμ] by the change
    of variables along [Y O] and the integral against a measure with a
    density. So [(1/(n+1)) Σ_{k ≤ n} g(Y k)] converges to
    [∫ g p θ₀ dμ] off a null event ([sample_average_cv]).

    [EventuallyAS Q] says that off a null event the property [Q w n]
    holds for all large [n]. Finitely many such properties hold
    together, off the union of their null events and from the sum of
    their thresholds on ([eventually_as_list]).

    "Identically distributed" is the equality of the image measures
    [P ∘ (Y k)⁻¹] on every subset of [X], the form Etemadi's strong law
    takes for real variables.

    Original, the setting of Wellner, Statistics 581 handout "Revision
    of Section 4.4: Consistency of Maximum Likelihood Estimates"
    (2001-11-30), Theorem 3 (p. 5): i.i.d. observations with density
    [p(x, θ₀)] with respect to [ν].

    Contents:
    1. Samples
    2. Finitely many null events
    3. The strong law for a sample
    4. Examples

    Layer: Statistics.
    Dependencies: Probability Etemadi, Independence, RandomVariable,
    LebesgueExpectation, NullEvents, ProbabilityMeasure; Measure
    WithDensity, ChangeOfVariables, Pushforward, Integrable,
    ExtendedSeries, MeasurableReal, FiniteMeasure, Measure,
    ExtendedReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    Sequences; Reals Axioms; Hierarchy List, RangeSum, Subsets,
    Operations, Notations; HoTT Basics, Types, Truncations.Core,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets List RangeSum.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  FiniteMeasure MeasurableReal ExtendedSeries Integrable Pushforward ChangeOfVariables WithDensity.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation NullEvents Etemadi.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Samples *)

(** [Y i] and [Y j] are independent for [i ≠ j]. *)
Definition PairwiseIndependentObs {Om X : Type} `{Measurable X} (P : (Om -> HProp) -> R)
  (Y : nat -> Om -> X) : Type
  := forall i j, i <> j -> forall A B : X -> HProp, is_measurable A -> is_measurable B
       -> IndependentEvents P (preimage (Y i) A) (preimage (Y j) B).

(** * 2. Finitely many null events *)

Section Eventually.

  Context `{Univalence} `{ExcludedMiddle} {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** Off a null event, a property eventually holds. *)
  Definition EventuallyAS (Q : Om -> nat -> Type) : Type
    := {N : Om -> HProp & prod (prod (is_measurable N) (P N = 0))
          (forall w, ~ N w -> merely {M : nat & forall n, (M <= n)%nat -> Q w n})}.

  Example eventually_as_at (Q : Om -> nat -> Type) (N : Om -> HProp) (mN : is_measurable N)
    (pN : P N = 0) (h : forall w, ~ N w -> merely {M : nat & forall n, (M <= n)%nat -> Q w n})
    : EventuallyAS Q
    := (N; ((mN, pN), h)).

  Lemma eventually_as_trivial (Q : Om -> nat -> Type) (hQ : forall w n, Q w n)
    : EventuallyAS Q.
  Proof.
    exists ⊥. refine ((measurable_bot, measure_bot), _).
    intros w _. exact (tr (O; fun n _ => hQ w n)).
  Qed.

  (** Finitely many properties that each hold eventually, off a null
      event, hold together eventually, off the union of the events. *)
  Lemma eventually_as_list {I : Type} (Q : I -> Om -> nat -> Type)
    (hQ : forall i, EventuallyAS (Q i)) (l : list I)
    : EventuallyAS (fun w n => forall i, InList i l -> Q i w n).
  Proof.
    induction l as [| i l IH].
    - exact (eventually_as_trivial _ (fun w n i e => Empty_rec e)).
    - destruct (hQ i) as [N1 [[m1 p1] h1]]. destruct IH as [N2 [[m2 p2] h2]].
      exists (join N1 N2). refine ((measurable_join N1 N2 m1 m2, null_join P N1 N2 m1 m2 p1 p2), _).
      intros w nw.
      pose proof (h1 w (fun u => nw (tr (inl u)))) as a1.
      pose proof (h2 w (fun u => nw (tr (inr u)))) as a2.
      strip_truncations. destruct a1 as [M1 k1]. destruct a2 as [M2 k2].
      apply tr. exists (M1 + M2)%nat. intros n hn j [e | t].
      + destruct e. apply k1. exact (leq_trans (leq_add_r M1 M2) hn).
      + apply k2; [| exact t]. exact (leq_trans (leq_add_l M2 M1) hn).
  Qed.

End Eventually.

Section Sample.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (q : X -> R) `{!IsMeasurableMap q}
    (hq : forall x, 0 ≤ q x)
    {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Y : nat -> Om -> X) `{hY : forall k, IsMeasurableMap (Y k)}
    (hind : PairwiseIndependentObs P Y)
    (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
    (hlaw : epushforward (Y O) (pmeasure P) = with_density mu q).

  (** * 3. The strong law for a sample *)

  (** The mean of [g ∘ Y O] is [∫ g q dμ]. *)
  Lemma sample_expectation (g : X -> R) `{!IsMeasurableMap g}
    : expectation P (fun w => g (Y O w)) = integral mu (fun x => g x * q x).
  Proof.
    unfold expectation. rewrite <- (integral_pushforward (Y O) (pmeasure P) g), hlaw.
    exact (integral_with_density mu q hq g).
  Qed.

  Lemma sample_integrable (g : X -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable mu (fun x => g x * q x)}
    : IsIntegrable (pmeasure P) (fun w => g (Y O w)).
  Proof.
    pose proof (integrable_with_density mu q hq g) as k. rewrite <- hlaw in k.
    exact (integrable_of_pushforward (Y O) (pmeasure P) g).
  Qed.

  (** The strong law: off a null event the sample means of [g] converge
      to [∫ g q dμ]. *)
  Theorem sample_average_cv (g : X -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable mu (fun x => g x * q x)}
    : {N : Om -> HProp & prod (prod (is_measurable N) (P N = 0))
        (forall w, ~ N w -> Un_cv (fun n => sum_range (fun k => g (Y k w)) (S n) * / INR (S n))
                                 (integral mu (fun x => g x * q x)))}.
  Proof.
    pose proof (sample_integrable g) as gi. pose proof (_ : IsMeasurableMap g) as mg.
    assert (hi : forall i j, i <> j -> IndependentRV P (fun w => g (Y i w)) (fun w => g (Y j w))).
    { intros i j ne A B mA mB. exact (hind i j ne _ _ (mg A mA) (mg B mB)). }
    assert (hl : forall k, law P (fun w => g (Y k w)) = law P (fun w => g (Y O w))).
    { intro k. exact (ap (fun Q => fun U => Q (preimage g U)) (hident k)). }
    destruct (etemadi P (fun k w => g (Y k w)) _ hi hl) as [N [[mN pN] cv]].
    exists N. refine ((mN, pN), _). intros w nw.
    rewrite <- (sample_expectation g). exact (cv w nw).
  Qed.

End Sample.

(** * 4. Examples *)

(** Pairwise independence is that of the events [Y i ∈ A], [Y j ∈ B]. *)
Example pairwise_independent_obs_at {Om X : Type} `{Measurable X} (P : (Om -> HProp) -> R)
  (Y : nat -> Om -> X)
  : PairwiseIndependentObs P Y
    = (forall i j, i <> j -> forall A B : X -> HProp, is_measurable A -> is_measurable B
         -> IndependentEvents P (preimage (Y i) A) (preimage (Y j) B))
  := idpath.
