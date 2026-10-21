(** Etemadi's strong law of large numbers. If [f₀, f₁, ...] are pairwise
    independent, have a common law, and [f₀] is integrable, then off a
    null set [(f₀ + ... + fₙ) / (n + 1) → E f₀]. Pairwise independence is
    enough, and no moment beyond the first is needed. The positive parts
    and the negative parts of the [fₖ] each satisfy the law for
    non-negative variables (EtemadiNonneg), and [fₖ] is their difference.

    Original; Etemadi, "An elementary proof of the strong law of large
    numbers" (1981), and Durrett, *Probability: Theory and Examples*,
    section 2.4 (Theorem 2.4.1), for the statement.

    Contents:
    1. Positive and negative parts
    2. The law

    Layer: Probability.
    Dependencies: EtemadiNonneg, LebesgueExpectation, IndependentSimple,
    Independence, RandomVariable, ProbabilityMeasure; Measure
    Integrable, MeasurableReal, Measure, Borel,
    MeasurableMap, SigmaAlgebra; Analysis LimitAlgebra, Sequences;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs, MinMax, Parts;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, OrderedRing,
    HPropLattice, Subsets, RangeSum; HoTT Basics, Types,
    Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing
  HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs MinMax Parts.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal
  Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  IndependentSimple LebesgueExpectation NullEvents EtemadiNonneg.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section Parts.

  Context `{Univalence} `{ExcludedMiddle}.

  (** * 1. Positive and negative parts *)

  (** [Reals/Parts]' parts are measurable maps of the reals. *)

  #[export] Instance measurable_pos_part : IsMeasurableMap pos_part
    := measurable_real_max (X := R) idmap (fun _ => 0).

  #[export] Instance measurable_neg_part : IsMeasurableMap neg_part
    := @measurable_compose _ _ _ _ _ _ (fun y => - y) pos_part
         (measurable_real_opp (X := R) idmap) measurable_pos_part.

End Parts.

Section Etemadi.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)).

  (** * 2. The law *)

  (** A part of each [fₖ] satisfies the hypotheses of the non-negative law. *)
  Lemma part_law (p : R -> R) `{!IsMeasurableMap p} (p0 : forall y, 0 ≤ p y)
    (pa : forall y, Rabs (p y) ≤ Rabs y)
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
        (forall x, ~ N x -> Un_cv (fun n => sum_range (fun k => p (f k x)) (S n) * / INR (S n))
                                  (expectation P (fun x => p (f 0%nat x))))}.
  Proof.
    set (g := fun k x => p (f k x)).
    pose proof (fun k => @measurable_compose _ _ _ _ _ _ (f k) p (hm k) _) as mg.
    pose proof (mg 0%nat).
    pose proof (integrable_dominated (pmeasure P) (g 0%nat) (f 0%nat) (fun x => pa (f 0%nat x)))
      as gi.
    refine (etemadi_nonneg P g mg (fun k x => p0 (f k x)) _ _).
    - intros i j ij. exact (@independent_compose _ P (f i) (f j) (hind i j ij) p p _ _).
    - intro k. exact (ap (fun Q => fun V => Q (fun y => V (p y))) (hlaw k)).
  Qed.

  (** Etemadi's strong law: for pairwise independent, identically
      distributed, integrable [f₀, f₁, ...], off a null set the averages
      [(f₀ + ... + fₙ) / (n + 1)] converge to [E f₀]. *)
  Theorem etemadi (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
        (forall x, ~ N x -> Un_cv (fun n => sum_range (fun k => f k x) (S n) * / INR (S n))
                                  (expectation P (f 0%nat)))}.
  Proof.
    destruct (part_law pos_part pos_part_nonneg pos_part_abs hind hlaw) as [Ng [[mNg pNg] cg]].
    destruct (part_law neg_part (fun y => pos_part_nonneg (- y)) neg_part_abs hind hlaw)
      as [Nh [[mNh pNh] ch]].
    exists (Ng ⊔ Nh). refine ((measurable_join _ _ mNg mNh, null_join P _ _ mNg mNh pNg pNh), _).
    intros x nx.
    pose proof (CV_minus _ _ _ _ (cg x (fun a => nx (tr (inl a)))) (ch x (fun a => nx (tr (inr a)))))
      as cv.
    refine (Un_cv_ext _ _ _ _ (transport (Un_cv _) _ cv)).
    - intro n. cbv beta.
      assert (e : sum_range (fun k => pos_part (f k x)) (S n)
                  = sum_range (fun k => f k x) (S n) + sum_range (fun k => neg_part (f k x)) (S n))
        by exact (fold_range_ext _ _ _ (fun k => f k x + neg_part (f k x)) _
                    (fun k _ => pos_part_neg_part (f k x)) @ fold_range_op _ _ _).
      rewrite e.
      ring_paths.
    - pose proof (fun k => @measurable_compose _ _ _ _ _ _ (f k) neg_part (hm k) _) as mh.
      pose proof (mh 0%nat).
      pose proof (integrable_dominated (pmeasure P) (fun x => neg_part (f 0%nat x)) (f 0%nat)
                    (fun x => neg_part_abs (f 0%nat x))).
      rewrite (expectation_ext P _ _ (fun x => pos_part_neg_part (f 0%nat x))).
      rewrite (expectation_plus P (f 0%nat) (fun x => neg_part (f 0%nat x))).
      ring_paths.
  Qed.

End Etemadi.
