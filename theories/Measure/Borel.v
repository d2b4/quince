(** The Borel σ-algebra of a topological space, the σ-algebra generated
    by its opens. Opens are Borel, and under [ExcludedMiddle] so are
    closed subsets; continuous maps are measurable for the Borel
    σ-algebras. On the reals, under [ExcludedMiddle], every closed
    interval [a, b] is Borel.

    Original; Folland, *Real Analysis*, sections 1.2 and 2.1 (the Borel
    σ-algebra, continuous maps Borel measurable, corollary 2.2), over
    Topology/Space and the generated σ-algebra of Measure/SigmaGenerated.

    Contents:
    1. The Borel σ-algebra
    2. Continuous maps are Borel measurable
    3. Closed intervals of the reals

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, MeasurableMap; Topology
    Space, Compact, RealMetric, CompactInterval; Reals Axioms;
    Hierarchy Operations, Subsets; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Space Compact RealMetric CompactInterval.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap.

(** * 1. The Borel σ-algebra *)

Definition borel (X : Type) `{Open X} : Measurable X := measurable_generated is_open.

Definition issigmaalgebra_borel `{Funext} (X : Type) `{Open X} : @IsSigmaAlgebra X (borel X)
  := issigmaalgebra_generated is_open.

Definition borel_open {X : Type} `{Open X} (U : X -> HProp) (oU : is_open U) : borel X U
  := generated_base is_open U oU.

Lemma borel_closed `{ExcludedMiddle} `{Funext} {X : Type} `{Open X} (K : X -> HProp)
  (cK : closed K)
  : borel X K.
Proof.
  refine (@measurable_complement_of X (borel X) (issigmaalgebra_borel X) _ K
            (borel_open (complement K) cK) _).
  intro x. split.
  - intros k nk. exact (nk k).
  - intro nnk. destruct (LEM (K x) _) as [k|nk]; [exact k | destruct (nnk nk)].
Qed.

Example borel_at {X : Type} `{Open X} (U : X -> HProp)
  : borel X U = measurable_generated is_open U := idpath.

Example borel_open_apply {X : Type} `{Open X} (U : X -> HProp) (oU : is_open U)
  (M : Measurable X) (s : IsSigmaAlgebra X) (hF : forall V, is_open V -> M V)
  : borel_open U oU M s hF = hF U oU := idpath.

(** * 2. Continuous maps are Borel measurable *)

Definition borel_continuous `{Funext} {X Y : Type} `{Open X, Open Y} (f : X -> Y)
  `{!IsContinuous f}
  : @IsMeasurableMap X Y (borel X) (borel Y) f
  := @measurable_into_generated X Y f (borel X) (issigmaalgebra_borel X) is_open
       (fun V oV => borel_open _ (continuous_preimage V oV)).

(** * 3. Closed intervals of the reals *)

#[local] Existing Instance open_R.

Lemma borel_closed_interval `{ExcludedMiddle} `{Funext} (a b : R)
  : borel R (closed_interval a b).
Proof. exact (borel_closed _ (closed_closed_interval a b)). Qed.
