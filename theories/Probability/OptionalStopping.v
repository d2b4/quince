(** Optional stopping for bounded stopping times. If [τ ≤ N] everywhere,
    the value [Y_τ] of a process at [τ] is its stopped process at [N],
    so the expectations of a stopped martingale give
    [E Y_0 = E Y_τ = E Y_N]. For a submartingale [E Y_0 ≤ E Y_τ] in the
    same way, and [E Y_τ ≤ E Y_N] since [Y_N + Y_0] is the sum of the
    transforms by the sets [{τ ≤ n}] and [{n < τ}], the second of which is
    the stopped process, and the first a submartingale starting at [Y_0].
    A supermartingale has the reverse inequalities.

    Re-proved from FormalML ProbTheory/MartingaleStopped
    ([optional_stopping_time_a_stopped_eq], [optional_stopping_time_a],
    [optional_stopping_time_sub_a], [optional_stopping_time_super_a],
    [process_stopped_at_martingale_expectation_0],
    [process_stopped_at_sub_martingale_expectation_0]; the module names
    no author; IBM's FormalML project).
    Changes: stopping times with values in [nat], bounded by [N]
    everywhere, where upstream asks the bound almost surely; the inequality
    [E Y_τ ≤ E Y_N] for submartingales, which FormalML does not state,
    from the transform by [{τ ≤ n}].

    Contents:
    1. The value at a bounded stopping time
    2. Optional stopping

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleStopped
    (`optional_stopping_time_a_stopped_eq`, `optional_stopping_time_a`,
    `optional_stopping_time_sub_a`, `optional_stopping_time_super_a`,
    `process_stopped_at_martingale_expectation_0`,
    `process_stopped_at_sub_martingale_expectation_0`, lines 470-760 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1523 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence.
From Quince.Probability Require Import Filtration Martingale StoppedProcess.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section OptionalStopping.

  (** * 1. The value at a bounded stopping time *)

  Definition stopped_value
      {X : Type} (tau : X -> nat) (Y : nat -> X -> R) (x : X) : R := Y (tau x) x.

  Example stopped_value_at
      {X : Type} (tau : X -> nat) (Y : nat -> X -> R) (x : X) : stopped_value tau Y x = Y (tau x) x
    := idpath.

  Lemma stopped_bound `{ua : Univalence}
      {X : Type} (tau : X -> nat) (N : nat) (hN : forall x, (tau x <= N)%nat)
      (Y : nat -> X -> R) : stopped tau Y N = (stopped_value tau) Y.
  Proof. apply path_forall. intros x. exact (ap (fun k => Y k x) (nat_min_l (hN x))). Qed.

  Lemma stopped_zero_fun `{ua : Univalence}
      {X : Type} (tau : X -> nat) (Y : nat -> X -> R) : stopped tau Y O = Y O.
  Proof. apply path_forall. intros x. exact (stopped_zero tau Y x). Qed.

  Global Instance integrable_stopped_value `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsProcess mu F Y}
    : IsIntegrable mu (stopped_value tau Y).
  Proof. rewrite <- (stopped_bound tau N hN). exact _. Qed.

  (** * 2. Optional stopping *)

  Theorem optional_stopping `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsMartingale mu F Y}
    : integral mu (stopped_value tau Y) = integral mu (Y O).
  Proof.
    rewrite <- (stopped_bound tau N hN), <- (stopped_zero_fun tau Y).
    exact (martingale_integral mu F (stopped tau Y) N).
  Qed.

  Corollary optional_stopping_end `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsMartingale mu F Y}
    : integral mu (stopped_value tau Y) = integral mu (Y N).
  Proof. exact (optional_stopping mu F tau N hN Y @ (martingale_integral mu F Y N)^). Qed.

  Theorem optional_stopping_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsSubMartingale mu F Y}
    : integral mu (Y O) ≤ integral mu (stopped_value tau Y).
  Proof.
    rewrite <- (stopped_bound tau N hN), <- (stopped_zero_fun tau Y).
    exact (submartingale_integral_le mu F (stopped tau Y) O N (leq_zero_l N)).
  Qed.

  Theorem optional_stopping_sub_end `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsSubMartingale mu F Y}
    : integral mu (stopped_value tau Y) ≤ integral mu (Y N).
  Proof.
    pose proof (issubmartingale_transform mu F Y (stop_le tau) (@stopping_le _ F tau _)) as sT.
    assert (q : integral mu (transform Y (stop_le tau) N) + integral mu (stopped_value tau Y)
                = integral mu (Y N) + integral mu (Y O)).
    { rewrite <- (stopped_bound tau N hN Y).
      rewrite <- (integral_plus mu (transform Y (stop_le tau) N) (stopped tau Y N)),
        <- (integral_plus mu (Y N) (Y O)).
      apply ap, path_forall. intros x. exact (transform_stop_le_stopped tau Y N x). }
    pose proof (submartingale_integral_le mu F (transform Y (stop_le tau)) O N (leq_zero_l N)) as l.
    change (integral mu (Y O) ≤ integral mu (transform Y (stop_le tau) N)) in l.
    revert q l. generalize (integral mu (transform Y (stop_le tau) N)) (integral mu (stopped_value tau Y))
      (integral mu (Y N)) (integral mu (Y O)).
    intros a b c d q l. assert (e : b = c + d - a) by (rewrite <- q; cring_paths). rewrite e. linarith.
  Qed.

  Theorem optional_stopping_super `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsSuperMartingale mu F Y}
    : integral mu (stopped_value tau Y) ≤ integral mu (Y O).
  Proof.
    pose proof (optional_stopping_sub mu F tau N hN (fun n x => - Y n x)) as l.
    change (integral mu (fun x => - Y O x) ≤ integral mu (fun x => - Y (tau x) x)) in l.
    rewrite !integral_opp in l. change (integral mu (fun x => Y (tau x) x) ≤ integral mu (Y O)).
    linarith.
  Qed.

  Theorem optional_stopping_super_end `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (F : nat -> (X -> HProp) -> Type)
      `{IsFiltration0 : !IsFiltration F} (tau : X -> nat) `{IsStoppingTime0 : !IsStoppingTime F tau}
      (N : nat) (hN : forall x, (tau x <= N)%nat) (Y : nat -> X -> R) `{!IsSuperMartingale mu F Y}
    : integral mu (Y N) ≤ integral mu (stopped_value tau Y).
  Proof.
    pose proof (optional_stopping_sub_end mu F tau N hN (fun n x => - Y n x)) as l.
    change (integral mu (fun x => - Y (tau x) x) ≤ integral mu (fun x => - Y N x)) in l.
    rewrite !integral_opp in l. change (integral mu (Y N) ≤ integral mu (fun x => Y (tau x) x)).
    linarith.
  Qed.

End OptionalStopping.
