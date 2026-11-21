(** A probability measure on the Borel reals is determined by its
    distribution function. The rays [(-∞, t]] form a π-system
    ([ispisystem_ray]) that generates the Borel sets
    ([generated_ray_borel]): an open interval [(a, b)] is the union of
    the sets [(a, b − 1 / (n + 1)]], each a ray less a ray, and an open
    set is a countable union of open intervals ([RealGrid]). Two
    probability measures with the same distribution function agree on
    the rays and on the whole line, so on every Borel set
    ([measure_eq_of_distribution]), by Dynkin's π-λ theorem
    ([MeasureUnique.measure_unique_choice]).

    Original. No source was read for this file; the statement is the
    uniqueness half of the standard correspondence between probability
    measures on the reals and distribution functions, and the proof is
    written here.

    Contents:
    1. Rays, a π-system
    2. Rays generate the Borel sets
    3. Uniqueness
    4. Examples

    Layer: Probability.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import Projective.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import RealMetric.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import SigmaGenerated.
From Quince.Measure Require Import PiLambda.
From Quince.Measure Require Import MeasureUnique.
From Quince.Measure Require Import IntervalLength.
From Quince.Measure Require Import RealGrid.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Probability Require Import DistributionFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance open_R.

(** * 1. Rays, a π-system *)

(** The subsets of [R] of the form [(-∞, t]]. *)
Definition is_ray `{ua : Univalence} (U : R -> HProp) : Type := {t : R & U = ray_le t}.

(** Exported: [measure_unique_choice] finds the π-system by inference. *)
#[export] Instance ispisystem_ray `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsPiSystem is_ray.
Proof.
  intros U V [s p] [t q]. rewrite p, q.
  destruct (Rle_lt_dec s t) as [l | l]; [exists s | exists t];
    apply path_subset; intros x w.
  - exact (fst w).
  - exact (w, Rle_trans _ _ _ w l).
  - exact (snd w).
  - refine (_, w). change (x ≤ s). change (x ≤ t) in w. linarith.
Qed.

Lemma borel_is_ray `{lem : ExcludedMiddle} `{ua : Univalence}
    (U : R -> HProp) (c : is_ray U)
  : measurable_R U.
Proof. destruct c as [t p]. rewrite p. exact (borel_ray_le t). Qed.

(** * 2. Rays generate the Borel sets *)

Section Generated.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  #[local] Instance issigmaalgebra_ray : @IsSigmaAlgebra R (measurable_generated is_ray)
    := issigmaalgebra_generated is_ray.

  Let G := measurable_generated is_ray.

  Lemma generated_ray (t : R) : G (ray_le t).
  Proof. exact (generated_base is_ray _ (t; idpath)). Qed.

  (** [(a, ∞)], the complement of a ray. *)
  Lemma generated_ray_gt (a : R) : G (fun x => Build_HProp (a < x)).
  Proof.
    refine (@measurable_complement_of R G _ (ray_le a) _ (generated_ray a) _).
    intros x. split.
    - intros h k. change (a < x) in h. change (x ≤ a) in k. linarith.
    - intros h. destruct (Rle_lt_dec x a) as [l | l]; [exact (Empty_rec (h l)) | exact l].
  Qed.

  Lemma generated_open_interval (a b : R) : G (open_interval a b).
  Proof.
    pose (U := fun n : nat => ray_le (b - / INR (S n)) ⊓ (fun x => Build_HProp (a < x))).
    refine (@measurable_ext R G ua (sup U) _ _ _ _).
    - intros x w. strip_truncations. destruct w as [n [l g]]. change (x ≤ b - / INR (S n)) in l.
      pose proof (Rinv_pos _ (INR_S_pos n)). split; [exact g | change (x < b); linarith].
    - intros x [g l]. change (x < b) in l.
      pose proof (archimedes_inv (b - x) ltac:(linarith)) as e. strip_truncations.
      destruct e as [n e]. apply tr. exists n. split; [change (x ≤ b - / INR (S n)); linarith | exact g].
    - apply (@measurable_sup R G _). intros n.
      exact (@measurable_meet R G _ ua lem _ _ (generated_ray _) (generated_ray_gt a)).
  Qed.

  Lemma generated_open (U : R -> HProp) (oU : is_open U) : G U.
  Proof.
    refine (@measurable_ext R G ua (sup (grid_piece U)) U (subset_sup_grid_piece U)
              (open_sup_grid_piece U oU) _).
    apply (@measurable_sup R G _). intros i.
    destruct (LEM (subset (grid_interval i) U) _) as [s | ns].
    - refine (@measurable_ext R G ua (grid_interval i) _ _ _ (generated_open_interval _ _)).
      + intros x g. exact (g, s).
      + intros x w. exact (fst w).
    - refine (@measurable_ext R G ua ⊥ _ _ _ (@measurable_bot R G _)).
      + intros x e. exact (Empty_rec e).
      + intros x w. exact (Empty_rec (ns (snd w))).
  Qed.

  Theorem generated_ray_borel (U : R -> HProp) (mU : measurable_R U)
    : measurable_generated is_ray U.
  Proof. exact (@generated_least R is_open G _ generated_open U mU). Qed.

End Generated.

(** * 3. Uniqueness *)

(** Probability measures with the same distribution function agree on
    every Borel set. *)
Theorem measure_eq_of_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (P Q : (R -> HProp) -> R)
    `{!IsProbabilityMeasure P} `{!IsProbabilityMeasure Q}
    (h : forall t, distribution_function P t = distribution_function Q t)
    (U : R -> HProp) (mU : measurable_R U)
  : P U = Q U.
Proof.
  refine (measure_unique_choice P Q is_ray borel_is_ray _ _ U (generated_ray_borel U mU)).
  - intros V [t p]. rewrite p. exact (h t).
  - exact (probability_top @ probability_top^).
Qed.

(** * 4. Examples *)

Example is_ray_ray_le `{ua : Univalence} (t : R) : is_ray (ray_le t) := (t; idpath).

(** An open interval is a Borel set generated by the rays. *)
Example generated_ray_unit_interval `{lem : ExcludedMiddle} `{ua : Univalence}
  : measurable_generated is_ray (open_interval 0 1)
  := generated_open_interval 0 1.
