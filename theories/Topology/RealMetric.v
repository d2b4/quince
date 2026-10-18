(** The real line as a metric space. The distance [Rdist] of
    Reals/Dist is a metric, and [open_R], the topology it generates, is
    the topology of [R] in this file. Section 5's notions agree with
    the topological ones: a sequence converges to [l] in the sense of
    [Un_cv] exactly when it tends to [l] along [eventually], and, under
    Funext, a function is continuous at [x0] in the sense of
    [continuity_pt] exactly when it is continuous there as a map of
    spaces, and it is continuous at every point exactly when the
    preimage of every open is open.

    Original over MetricLimit and Analysis Sequences and Continuity;
    textbook statements (Munkres, Topology, section 21), with Mathlib's
    [Real.dist_eq] and [Metric.continuous_iff] read for the statement
    shapes.

    Contents:
    1. [Rdist], a metric
    2. Sequences
    3. Continuity
    4. Examples

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit,
    Metric, MetricLimit; Reals Axioms, Order, Inequalities, Dist;
    Analysis Sequences, FunctionLimits, Continuity; Hierarchy
    Operations, Notations, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Order Inequalities Dist.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric MetricLimit.

Local Open Scope hierarchy_scope.

(** * 1. [Rdist], a metric *)

Global Instance ismetric_Rdist : IsMetric Rdist.
Proof.
  split.
  - exact Rdist_eq.
  - intros x y. exact (fst (Rdist_refl x y)).
  - exact Rdist_sym.
  - intros x y z. exact (Rdist_tri x z y).
Qed.

Definition open_R : Open R := open_metric Rdist.

#[local] Existing Instance open_R.

Example open_R_at (U : R -> HProp)
  : is_open U = forall x, U x -> merely {j : R * R & (Rdist (fst j) x < snd j) * subset (ball Rdist (fst j) (snd j)) U}%type
  := idpath.

(** * 2. Sequences *)

Lemma Un_cv_iff (u : nat -> R) (l : R) : Un_cv u l <-> is_lim u eventually l.
Proof.
  refine (iff_compose _ (iff_inverse (is_lim_sequence_metric_iff Rdist u l))).
  split.
  - intros h e p. pose proof (h e p) as n. strip_truncations. destruct n as [N n].
    exact (tr (N; fun k q => Rlt_rewrite_l (Rdist_sym _ _) (n k q))).
  - intros h e p. pose proof (h e p) as n. strip_truncations. destruct n as [N n].
    exact (tr (N; fun k q => Rlt_rewrite_l (Rdist_sym _ _) (n k q))).
Qed.

(** * 3. Continuity *)

Lemma continuity_pt_iff `{Funext} (f : R -> R) (x0 : R) : continuity_pt f x0 <-> continuous_at f x0.
Proof.
  refine (iff_compose _ (iff_inverse (continuous_at_metric_iff Rdist Rdist f x0))).
  split.
  - intros c e p. pose proof (continuity_pt_full f x0 c e p) as b. strip_truncations.
    destruct b as [r [q h]].
    refine (tr (r; (q, fun y w => _))).
    exact (Rlt_rewrite_l (Rdist_sym _ _) (h y (Rlt_rewrite_l (Rdist_sym _ _) w))).
  - intro h. apply continuity_pt_of_full. intros e p. pose proof (h e p) as b.
    strip_truncations. destruct b as [r [q k]].
    refine (tr (r; (q, fun y w => _))).
    exact (Rlt_rewrite_l (Rdist_sym _ _) (k y (Rlt_rewrite_l (Rdist_sym _ _) w))).
Qed.

Lemma continuity_iff `{Funext} (f : R -> R) : (forall x, continuity_pt f x) <-> IsContinuous f.
Proof.
  refine (iff_compose _ (iff_inverse (continuous_metric_iff Rdist f))).
  split.
  - intros c x. exact (fst (continuity_pt_iff f x) (c x)).
  - intros c x. exact (snd (continuity_pt_iff f x) (c x)).
Qed.

(** * 4. Examples

    The function [x ↦ 2 x + 1] is continuous as a map of spaces, by
    section 5's algebra of continuous functions. *)

Example continuous_affine `{Funext} : IsContinuous (fun x : R => 2 * x + 1).
Proof.
  apply continuity_iff. intro x.
  exact (continuity_pt_plus (fun x => 2 * x) (fun _ => 1) x
           (continuity_pt_scal 2 (fun x => x) x (continuity_pt_id x)) (continuity_pt_const 1 x)).
Qed.
