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

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs MinMax Parts.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal
  Integrable AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  IndependentSimple LebesgueExpectation NullEvents EtemadiNonneg.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section Parts.


  (** * 1. Positive and negative parts *)

  (** [Reals/Parts]' parts are measurable maps of the reals. *)

  #[export] Instance measurable_pos_part `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap pos_part
    := measurable_real_max (X := R) idmap (fun _ => 0).

  #[export] Instance measurable_neg_part `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap neg_part
    := @measurable_compose _ _ _ _ _ _ (fun y => - y) pos_part
         (measurable_real_opp (X := R) idmap) measurable_pos_part.

End Parts.

Section Etemadi.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (f : nat -> X -> R).

  (** * 2. The law *)

  (** A part of each [fₖ] satisfies the hypotheses of the non-negative law. *)
  Lemma part_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (p : R -> R) `{!IsMeasurableMap p} (p0 : forall y, 0 ≤ p y)
    (pa : forall y, Rabs (p y) ≤ Rabs y)
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : ae (pmeasure P) (fun x => Un_cv (fun n => sum_range (fun k => p (f k x)) (S n) * / INR (S n))
                                  (expectation P (fun x => p (f 0%nat x)))).
  Proof.
    set (g := fun k x => p (f k x)).
    pose proof (fun k => @measurable_compose _ _ _ _ _ _ (f k) p (hm k) _) as mg.
    pose proof (mg 0%nat).
    pose proof (integrable_dominated (pmeasure P) (g 0%nat) (f 0%nat) (fun x => pa (f 0%nat x)))
      as gi.
    refine (etemadi_nonneg P g (fun k x => p0 (f k x)) mg _ _).
    - intros i j ij. exact (independent_compose P (f i) (f j) (hind i j ij) p p).
    - intro k. exact (ap (fun Q => fun V => Q (fun y => V (p y))) (hlaw k)).
  Qed.

  (** Etemadi's strong law: for pairwise independent, identically
      distributed, integrable [f₀, f₁, ...], off a null set the averages
      [(f₀ + ... + fₙ) / (n + 1)] converge to [E f₀]. *)
  Theorem etemadi `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : ae (pmeasure P) (fun x => Un_cv (fun n => sum_range (fun k => f k x) (S n) * / INR (S n))
                                  (expectation P (f 0%nat))).
  Proof.
    pose proof (part_law hm pos_part pos_part_nonneg pos_part_abs hind hlaw) as aNg.
    pose proof (ae_measurable aNg) as mNg. pose proof (ae_pmeasure_null P _ aNg) as pNg.
    pose proof (ae_holds aNg) as cg. set (Ng := ae_null aNg) in *.
    pose proof (part_law hm neg_part (fun y => pos_part_nonneg (- y)) neg_part_abs hind hlaw) as aNh.
    pose proof (ae_measurable aNh) as mNh. pose proof (ae_pmeasure_null P _ aNh) as pNh.
    pose proof (ae_holds aNh) as ch. set (Nh := ae_null aNh) in *.
    refine (ae_pmeasure_intro P _ (Ng ⊔ Nh) (measurable_join _ _ mNg mNh)
              (null_join P _ _ mNg mNh pNg pNh) _).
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
      cring_paths.
    - pose proof (fun k => @measurable_compose _ _ _ _ _ _ (f k) neg_part (hm k) _) as mh.
      pose proof (mh 0%nat).
      pose proof (integrable_dominated (pmeasure P) (fun x => neg_part (f 0%nat x)) (f 0%nat)
                    (fun x => neg_part_abs (f 0%nat x))).
      rewrite (expectation_ext P _ _ (fun x => pos_part_neg_part (f 0%nat x))).
      rewrite (expectation_plus P (f 0%nat) (fun x => neg_part (f 0%nat x))).
      cring_paths.
  Qed.

End Etemadi.
