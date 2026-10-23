(** The Borel σ-algebra of a topological space, the σ-algebra generated
    by its opens. Opens are Borel, and under [ExcludedMiddle] so are
    closed subsets; continuous maps are measurable for the Borel
    σ-algebras. The reals carry the Borel σ-algebra [measurable_R] of
    their metric topology; under [ExcludedMiddle] every closed interval
    [a, b] and every closed ray [(-∞, t]] is Borel.

    Original; Folland, *Real Analysis*, sections 1.2 and 2.1 (the Borel
    σ-algebra, continuous maps Borel measurable, corollary 2.2), over
    Topology/Space and the generated σ-algebra of Measure/SigmaGenerated.

    Contents:
    1. The Borel σ-algebra
    2. Continuous maps are Borel measurable
    3. Closed intervals and rays of the reals

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, MeasurableMap; Topology
    Space, Metric, Compact, RealMetric, CompactInterval; Reals Axioms, Derived,
    Ring, Inequalities, Dist; Hierarchy Operations, Notations, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Dist.
From Quince.Topology Require Import Space Metric Compact RealMetric CompactInterval.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap.

Local Open Scope hierarchy_scope.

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

(** * 3. Closed intervals and rays of the reals *)

#[local] Existing Instance open_R.

Definition measurable_R : Measurable R := borel R.

Definition issigmaalgebra_R `{Funext} : @IsSigmaAlgebra R measurable_R := issigmaalgebra_borel R.

Definition borel_continuous_R `{Funext} (g : R -> R) `{!IsContinuous g}
  : @IsMeasurableMap R R measurable_R measurable_R g
  := borel_continuous g.

Lemma borel_closed_interval `{ExcludedMiddle} `{Funext} (a b : R)
  : borel R (closed_interval a b).
Proof. exact (borel_closed _ (closed_closed_interval a b)). Qed.

Definition ray_le (t : R) : R -> HProp := fun x => Build_HProp (x ≤ t).

Example ray_le_at (t x : R) : ray_le t x = Build_HProp (x ≤ t) := idpath.

Lemma closed_ray_le `{Funext} (t : R) : closed (ray_le t).
Proof.
  apply (snd (open_metric_iff Rdist _)). intros x nle.
  destruct (Rle_lt_dec x t) as [le | lt]; [destruct (nle le) |].
  refine (tr (x - t; (Rlt_minus_pos _ _ lt, _))). intros y b yle.
  pose proof (fst (Rdist_lt_bounds y x (x - t) (Rlt_rewrite_l (Rdist_sym x y) b))) as c.
  refine (Rlt_not_le _ _ (Rlt_rewrite_l _ c) yle). ring_paths.
Qed.

Lemma borel_ray_le `{ExcludedMiddle} `{Funext} (t : R) : measurable_R (ray_le t).
Proof. exact (borel_closed _ (closed_ray_le t)). Qed.
