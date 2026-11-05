(** The integral of an increasing limit of non-negative integrable
    functions. Let [u n ≥ 0] be integrable, increasing in [n], with
    [u n x] tending to [F x] at every [x] and [∫ u n] tending to [l].
    Then the [[0, ∞]]-valued integral of [F] is [l]
    ([lintegral_increasing_cv]). Monotone convergence (Integral's
    [lintegral_sup_seq]) applies to the [u n] read in [[0, ∞]], where
    each limit is a supremum (ExtendedIncreasing). The improper
    integrals of Probability/DensityIntegrable, DensityHalfLine,
    HalfLineCdf and DensityUnitInterval are instances, with [u n] the
    function cut to an increasing sequence of intervals.

    Original; Folland, *Real Analysis*, section 2.2 (the monotone
    convergence theorem), as Integral cites it.

    Contents:
    1. Increasing limits

    Layer: Measure.
    Dependencies: IntegralLinear, Integrable, IntegralAdditive, Integral,
    ExtendedIncreasing, ExtendedSup, ExtendedSeries, ExtendedReal,
    MeasurableExtended, MeasurableReal, Measure, MeasurableMap,
    SigmaAlgebra; Analysis Sequences; Reals Axioms, Order; Hierarchy
    Operations, Notations, Orders; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Order.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Measure ExtendedReal ExtendedSup
  ExtendedSeries ExtendedIncreasing MeasurableReal MeasurableExtended Integral IntegralAdditive
  Integrable IntegralLinear.

Local Open Scope hierarchy_scope.

(** * 1. Increasing limits *)

Section IncreasingLimit.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  Theorem lintegral_increasing_cv (u : nat -> X -> R) (F : X -> R) (l : R)
    (hu : forall n, IsIntegrable mu (u n)) (hn : forall n x, 0 ≤ u n x)
    (inc : forall n x, u n x ≤ u (S n) x) (cv : forall x, Un_cv (fun n => u n x) (F x))
    (cl : Un_cv (fun n => integral mu (u n)) l)
    : lintegral mu (fun x => of_real (F x)) = of_real l.
  Proof.
    pose (v := fun n x => of_real (u n x)).
    assert (e : forall x, of_real (F x) = sup_seq (fun n => v n x)).
    { intros x. symmetry. apply sup_seq_of_is_sup.
      exact (is_sup_of_real_cv _ (fun n => hn n x) (fun n => inc n x) _ (cv x)). }
    rewrite (lintegral_ext mu _ _ e).
    rewrite (lintegral_sup_seq mu v (fun n => _) (fun n x => of_real_le _ _ (inc n x))).
    unfold v.
    rewrite (path_forall _ _ (fun n => lintegral_integral mu _ (hn n))).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _ (fun n => integral_nonneg mu _ (hn n)) _ l cl).
    intros n. exact (integral_mono mu _ _ (inc n)).
  Qed.

End IncreasingLimit.
