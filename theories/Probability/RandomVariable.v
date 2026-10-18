(** Random variables as measurable maps. The reals carry the Borel
    σ-algebra of their metric topology, [measurable_R] of
    Measure/Borel. A random variable on a type with a σ-algebra is a
    real-valued map that is measurable for it, so under
    [ExcludedMiddle] every event [f ≤ t] is measurable, the closed rays
    being Borel. The law of a random variable under a probability
    measure, its image measure, is a probability measure on the reals.
    Constant maps are random variables, and so is a Borel function of a
    random variable; continuous functions are Borel by
    Measure/Borel's [borel_continuous_R].

    Original; Folland, *Real Analysis*, sections 2.1 and 10.1, for the
    statements.

    Contents:
    1. Random variables and their events
    2. The law of a random variable
    3. Constant maps and Borel functions of random variables

    Layer: Probability.
    Dependencies: ProbabilityMeasure; Measure SigmaAlgebra,
    SigmaGenerated, MeasurableMap, Borel, FiniteMeasure, Pushforward;
    Reals Axioms; Hierarchy Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, Universes.TruncType,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel FiniteMeasure
  Pushforward.
From Quince.Probability Require Import ProbabilityMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Random variables and their events *)

Class IsRandomVariable {X : Type} `{Measurable X} (f : X -> R)
  := rv_measurable :: IsMeasurableMap f.

Section Events.

  Context `{ExcludedMiddle} `{Funext} {X : Type} `{Measurable X} (f : X -> R)
    `{!IsRandomVariable f}.

  Lemma measurable_event_le (t : R) : is_measurable (preimage f (ray_le t)).
  Proof. exact (measurable_preimage (f := f) _ (borel_ray_le t)). Qed.

End Events.

(** * 2. The law of a random variable *)

Definition law {X : Type} (P : (X -> HProp) -> R) (f : X -> R) : (R -> HProp) -> R
  := pushforward f P.

Example law_at {X : Type} (P : (X -> HProp) -> R) (f : X -> R) (V : R -> HProp)
  : law P f V = P (fun x => V (f x)) := idpath.

Global Instance isprobabilitymeasure_law {X : Type} `{Measurable X} (P : (X -> HProp) -> R)
  `{!IsProbabilityMeasure P} (f : X -> R) `{!IsRandomVariable f}
  : IsProbabilityMeasure (law P f).
Proof.
  snapply Build_IsProbabilityMeasure.
  - exact (isfinitemeasure_pushforward f P).
  - exact (probability_top (P := P)).
Defined.

(** * 3. Constant maps and Borel functions of random variables *)

Global Instance israndomvariable_const `{Univalence} `{ExcludedMiddle} {X : Type}
  `{IsSigmaAlgebra X} (c : R)
  : IsRandomVariable (fun _ : X => c).
Proof.
  intros V _. destruct (LEM (V c) _) as [v | nv].
  - exact (measurable_ext ⊤ _ (fun _ _ => v) (fun _ _ => tt) measurable_top).
  - exact (measurable_ext ⊥ _ (fun _ e => Empty_rec e) (fun _ v => nv v) measurable_bot).
Qed.

Global Instance israndomvariable_compose {X : Type} `{Measurable X} (f : X -> R)
  `{!IsRandomVariable f} (g : R -> R) `{!IsMeasurableMap g}
  : IsRandomVariable (g o f)
  := measurable_compose f g.

Example law_idmap (P : (R -> HProp) -> R) : law P idmap = P := idpath.
