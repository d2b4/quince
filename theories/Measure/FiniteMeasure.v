(** Finite measures. A finite measure on a type with a σ-algebra is a
    function [mu] from subsets to the reals, explicit because a σ-algebra
    carries many, which is non-negative on measurable subsets, zero on
    the empty subset, and countably additive: on a disjoint sequence of
    measurable subsets the partial sums of [mu] tend to [mu] of the
    union. Under Univalence [mu] agrees on subsets with the same
    members and is finitely additive. The zero function is a finite
    measure, and finite measures are closed under sums, under
    scaling by a non-negative real and under restriction to a
    measurable subset.

    Original; Folland, *Real Analysis*, section 1.3, for the
    statements. Measures here take values in the reals, so they are
    finite; measures valued in [0, ∞] are Measure.v, which makes a
    finite measure one of them.

    Contents:
    1. Disjoint sequences and finite measures
    2. Finite additivity
    3. Examples: zero, sums, scaling, restriction

    Layer: Measure.
    Dependencies: SigmaAlgebra; Reals Axioms, Ring, Inequalities, Sum;
    Analysis Sequences, LimitAlgebra; Hierarchy Operations, Notations,
    HPropLattice, CompleteLattice, Subsets; HoTT Basics, Types,
    Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Ring Inequalities Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra.

Local Open Scope hierarchy_scope.

(** * 1. Disjoint sequences and finite measures *)

(** A sequence of subsets is disjoint when a point in two of its terms
    is in one term only. *)
Definition Disjoint {X : Type} (U : nat -> X -> HProp) : Type
  := forall (m n : nat) (x : X), U m x -> U n x -> m = n.

Class IsFiniteMeasure {X : Type} `{Measurable X} (mu : (X -> HProp) -> R) := {
  measure_nonneg : forall U, is_measurable U -> 0 ≤ mu U ;
  measure_bot : mu ⊥ = 0 ;
  measure_sigma_additive : forall U : nat -> X -> HProp,
    (forall n, is_measurable (U n)) -> Disjoint U ->
    Un_cv (sum_f_R0 (fun n => mu (U n))) (mu (sup U)) }.

Definition disjoint_seq_two {X : Type} (U V : X -> HProp)
  (d : forall x, U x -> V x -> Empty)
  : Disjoint (seq_two U V).
Proof.
  intros [|[|m]] [|[|n]] x u v; cbn in u, v;
    solve [reflexivity | destruct (d x u v) | destruct (d x v u) | destruct u | destruct v].
Defined.

Example disjoint_at {X : Type} (U : nat -> X -> HProp)
  : Disjoint U = forall (m n : nat) (x : X), U m x -> U n x -> m = n := idpath.

Section Additivity.

  Context {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}.

  (** * 2. Finite additivity *)

  Lemma measure_ext `{Univalence} (U V : X -> HProp) (p : subset U V) (q : subset V U)
    : mu U = mu V.
  Proof. exact (ap mu (path_subset U V p q)). Qed.

  Lemma sum_seq_two (U V : X -> HProp) (N : nat)
    : sum_f_R0 (fun n => mu (seq_two U V n)) (S N) = mu U + mu V.
  Proof.
    induction N as [| N IH].
    - change ((0 + mu U) + mu V = mu U + mu V). ring_paths.
    - refine (tech5 _ (S N) @ _). cbn [seq_two].
      refine (ap011 plus IH measure_bot @ _). ring_paths.
  Qed.

  Theorem measure_join `{Univalence} (U V : X -> HProp) (mU : is_measurable U)
    (mV : is_measurable V) (d : forall x, U x -> V x -> Empty)
    : mu (U ⊔ V) = mu U + mu V.
  Proof.
    pose proof (measure_sigma_additive (seq_two U V)
                  (measurable_seq_two U V mU mV) (disjoint_seq_two U V d)) as c.
    rewrite path_sup_seq_two in c.
    refine (UL_sequence _ _ _ (Un_cv_shift_S _ _ c) _).
    refine (Un_cv_ext (fun _ => mu U + mu V) _ _ (fun n => (sum_seq_two U V n)^) _).
    exact (Un_cv_const _).
  Qed.

End Additivity.

(** * 3. Examples: zero, sums, scaling, restriction *)

Section Examples.

  Context {X : Type} `{Measurable X}.

  Global Instance isfinitemeasure_zero : IsFiniteMeasure (fun _ : X -> HProp => 0).
  Proof.
    snapply Build_IsFiniteMeasure.
    - intros. exact (Rle_refl 0).
    - reflexivity.
    - intros U _ _. refine (Un_cv_ext (fun _ => 0) _ _ _ (Un_cv_const 0)).
      intro n. refine (_ @ (sum_cte 0 n)^). ring_paths.
  Qed.

  Global Instance isfinitemeasure_plus (mu nu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}
    `{!IsFiniteMeasure nu}
    : IsFiniteMeasure (fun U => mu U + nu U).
  Proof.
    snapply Build_IsFiniteMeasure.
    - intros U mU. exact (Rplus_le_0_compat _ _ (measure_nonneg U mU) (measure_nonneg U mU)).
    - refine (ap011 plus measure_bot measure_bot @ _). ring_paths.
    - intros U mU dU. refine (Un_cv_ext _ _ _ (fun n => (plus_sum _ _ n)^) _).
      exact (CV_plus _ _ _ _ (measure_sigma_additive U mU dU) (measure_sigma_additive U mU dU)).
  Qed.

  Global Instance isfinitemeasure_scal (c : R) (pc : 0 ≤ c) (mu : (X -> HProp) -> R)
    `{!IsFiniteMeasure mu}
    : IsFiniteMeasure (fun U => c * mu U).
  Proof.
    snapply Build_IsFiniteMeasure.
    - intros U mU. exact (Rmult_le_pos _ _ pc (measure_nonneg U mU)).
    - refine (ap (mult c) measure_bot @ _). ring_paths.
    - intros U mU dU. refine (Un_cv_ext _ _ _ (fun n => (sum_f_R0_scal _ n c)^) _).
      exact (CV_scal c _ _ (measure_sigma_additive U mU dU)).
  Qed.

  (** Restriction to a measurable subset [W]: [U ↦ mu (U ⊓ W)]. *)
  Global Instance isfinitemeasure_restrict `{Univalence} `{ExcludedMiddle} `{!IsSigmaAlgebra X}
    (W : X -> HProp) (mW : is_measurable W) (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}
    : IsFiniteMeasure (fun U => mu (U ⊓ W)).
  Proof.
    snapply Build_IsFiniteMeasure.
    - intros U mU. exact (measure_nonneg _ (measurable_meet U W mU mW)).
    - refine (_ @ measure_bot). apply ap. apply path_subset; intros x u; [exact (fst u) | destruct u].
    - intros U mU dU.
      assert (e : sup U ⊓ W = sup (fun n => U n ⊓ W)).
      { apply path_subset; intros x u.
        - destruct u as [s w]. strip_truncations. destruct s as [n v]. exact (tr (n; (v, w))).
        - strip_truncations. destruct u as [n [v w]]. exact (tr (n; v), w). }
      cbv beta. rewrite e.
      refine (measure_sigma_additive (fun n => U n ⊓ W) (fun n => measurable_meet _ _ (mU n) mW) _).
      intros m n x u v. exact (dU m n x (fst u) (fst v)).
  Qed.

End Examples.

Example finite_measure_zero_at {X : Type} (U : X -> HProp)
  : (fun _ : X -> HProp => 0 : R) U = 0 := idpath.
