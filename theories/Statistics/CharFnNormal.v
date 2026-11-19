(** The characteristic function of the standard normal law,
    [φ(t) = e^{-t²/2}] ([char_fn_normal]). Its two parts are computed in
    Probability/NormalTrig, from Stein's identity and the differential
    equation [y' = - t y].

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.2,
    p. 28, for the statement.

    Contents:
    1. The characteristic function
    2. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp TrigSeries Complex.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation NormalDensity
  DensityMeasure NormalTrig.
From Quince.Statistics Require Import CharacteristicFunction.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CharFnNormal.

  Context `{HasTrChoice 0 nat}.

  Local Notation N := (dprob (normal_density 0 1 Rlt_0_1)).

  (** * 1. The characteristic function *)

  (** The standard normal's characteristic function is [e^{-t²/2}]. *)
  Theorem char_fn_normal (t : R) : char_fn N t = Build_C (exp (- (t * t / 2))) 0.
  Proof.
    unfold char_fn. refine (path_C _ _ _ _); cbn.
    - exact (normal_expect_cos t).
    - exact (normal_expect_sin t).
  Qed.

  (** * 2. Examples *)

  (** [E sin (t Z) = 0]. *)
  Example normal_sin_zero (t : R) : expectation N (fun x => sin (t * x)) = 0
    := ap Im (char_fn_normal t).

End CharFnNormal.

End Classical.
