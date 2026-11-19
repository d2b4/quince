(** Random variables as measurable maps. The reals carry the Borel
    σ-algebra of their metric topology, [measurable_R] of
    Measure/Borel. A random variable on a type with a σ-algebra is a
    real-valued map measurable for it, [IsMeasurableMap f]; there is no
    separate class. The law of a random variable under a probability
    measure, its image measure, is a probability measure on the reals.
    Measure/MeasurableReal has the events [f ≤ t], constants and sums;
    Measure/MeasurableMap has composites with Borel functions.

    Original; Folland, *Real Analysis*, section 10.1, for the
    statements.

    Contents:
    1. The law of a random variable

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure Pushforward.
From Quince.Probability Require Import ProbabilityMeasure.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The law of a random variable *)

Definition law {X : Type} (P : (X -> HProp) -> R) (f : X -> R) : (R -> HProp) -> R
  := pushforward f P.

Example law_at {X : Type} (P : (X -> HProp) -> R) (f : X -> R) (V : R -> HProp)
  : law P f V = P (fun x => V (f x)) := idpath.

Global Instance isprobabilitymeasure_law {X : Type} `{Measurable X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f}
  : IsProbabilityMeasure (law P f).
Proof.
  snapply Build_IsProbabilityMeasure.
  - exact (isfinitemeasure_pushforward f P).
  - exact (probability_top (P := P)).
Qed.

Example law_idmap (P : (R -> HProp) -> R) : law P idmap = P := idpath.

End Classical.
