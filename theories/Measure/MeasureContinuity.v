(** Continuity of finite measures along monotone sequences. Under
    Univalence and [ExcludedMiddle]: on an increasing sequence of
    measurable subsets, [mu] tends to [mu] of the union, which is the
    continuity from below of measures valued in [[0, ∞]]
    (MeasureLimits) read through [of_real]; on a decreasing sequence,
    [mu] tends to [mu] of the intersection, by the increasing sequence
    of differences from the first term, which a finite measure allows
    without a separate finiteness hypothesis.

    Original; Folland, *Real Analysis*, theorem 1.8 (c) and (d), for
    the statements.

    Contents:
    1. Continuity from below
    2. Continuity from above

    Layer: Measure.
    Dependencies: SigmaAlgebra, FiniteMeasure, MeasureMonotone,
    ExtendedSeries, ExtendedIncreasing, Measure, MeasureLimits; Reals
    Axioms, Ring; Analysis Sequences, LimitAlgebra; Hierarchy
    Operations, Notations, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Ring.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone ExtendedSeries
  ExtendedIncreasing Measure MeasureLimits.

Local Open Scope hierarchy_scope.

Section Continuity.

  Context {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}
    `{Univalence} `{ExcludedMiddle}.

  (** * 1. Continuity from below *)

  (** Read through [of_real], this is continuity from below of the
      measure valued in [[0, ∞]] that [mu] is. *)
  Theorem measure_continuous_below (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (inc : forall n, subset (U n) (U (S n)))
    : Un_cv (fun n => mu (U n)) (mu (sup U)).
  Proof.
    refine (cv_of_is_sup_of_real _ (fun n => measure_nonneg _ (mU n))
              (fun n => measure_mono mu _ _ (mU n) (mU (S n)) (inc n)) _
              (measure_nonneg _ (measurable_sup U mU)) _).
    exact (emeasure_continuous_below (fun V => of_real (mu V)) U mU inc).
  Qed.

  (** * 2. Continuity from above *)

  Theorem measure_continuous_above (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (dec : forall n, subset (U (S n)) (U n))
    : Un_cv (fun n => mu (U n)) (mu (inf_seq U)).
  Proof.
    pose (W := fun n => U 0%nat ⊓ complement (U n)).
    assert (mW : forall n, is_measurable (W n)) by (intro n; exact (measurable_diff _ _ (mU _) (mU n))).
    assert (le0 : forall n, subset (U n) (U 0%nat)).
    { intros n. induction n as [| n IH]; [exact (subset_refl _) |].
      exact (subset_trans _ _ _ (dec n) IH). }
    assert (incW : forall n, subset (W n) (W (S n))).
    { intros n x [u nu]. exact (u, fun v => nu (dec n x v)). }
    pose proof (measure_continuous_below W mW incW) as c.
    assert (e : mu (sup W) = mu (U 0%nat) - mu (inf_seq U)).
    { refine (_ @ measure_diff_sub mu (inf_seq U) (U 0%nat)
                    (measurable_inf_seq U mU) (mU 0%nat) (fun x i => i 0%nat)).
      apply (measure_ext mu).
      - intros x w. strip_truncations. destruct w as [n [u nu]].
        exact (u, fun i => nu (i n)).
      - intros x [u ni]. destruct (LEM (merely {n : nat & ~ U n x}) _) as [s | ns].
        + strip_truncations. destruct s as [n nu]. exact (tr (n; (u, nu))).
        + apply Empty_rec, ni. intro n.
          destruct (LEM (U n x) _) as [v | nv]; [exact v | destruct (ns (tr (n; nv)))]. }
    rewrite e in c.
    refine (Un_cv_ext (fun n => mu (U 0%nat) - (mu (U 0%nat) - mu (U n))) _ _ _ _).
    - intro n. ring_paths.
    - refine (transport (Un_cv _) _ (CV_minus _ _ _ _ (Un_cv_const (mu (U 0%nat)))
                (Un_cv_ext _ _ _ (fun n => measure_diff_sub mu (U n) (U 0%nat) (mU n) (mU 0%nat)
                   (le0 n)) c))).
      ring_paths.
  Qed.

End Continuity.
