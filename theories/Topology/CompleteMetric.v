(** Complete metric spaces. The carrier of a metric is a set, since
    the distance being zero is a reflexive mere relation implying
    paths. A sequence is Cauchy for [d] ([IsCauchy d u]) when its terms
    are eventually within any positive distance of each other; a
    sequence with a limit in the metric topology is Cauchy, and its
    limit is unique, so having a limit is a proposition. A metric is
    complete ([IsComplete d]) when every Cauchy sequence merely has a
    limit; by uniqueness it then has one. [R] with [Rdist] is complete,
    by section 5's [R_complete].

    Original over Metric, MetricLimit and RealMetric; textbook
    statements (Munkres, Topology, section 43), with Mathlib's
    Topology.MetricSpace.Cauchy ([Metric.cauchySeq_iff]) and
    [CompleteSpace] read for the statement shapes.

    Contents:
    1. The carrier is a set
    2. Cauchy sequences
    3. Limits are unique
    4. Complete metrics
    5. [R] is complete

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.HSet Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Inequalities Dist.
From Quince.Analysis Require Import Sequences CauchyComplete.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit
  RealMetric.

Local Open Scope hierarchy_scope.

Section Complete.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 1. The carrier is a set *)

  Lemma ishset_metric `{ua : Univalence} : IsHSet X.
  Proof.
    refine (@ishset_hrel_subpaths X (fun x y => d x y = 0) dist_self _ dist_eq).
  Qed.

  (** * 2. Cauchy sequences *)

  Definition IsCauchy (u : nat -> X) : Type
    := forall e : R, 0 < e
       -> merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat -> d (u m) (u n) < e}.

  Example iscauchy_const (x : X) : IsCauchy (fun _ => x).
  Proof.
    intros e p. refine (tr (O; fun _ _ _ _ => _)). exact (Rlt_rewrite_l (dist_self x)^ p).
  Qed.

  Lemma cauchy_of_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X) (x : X) (l : is_lim u eventually x) : IsCauchy u.
  Proof.
    intros e p.
    pose proof (fst (is_lim_sequence_metric_iff d u x) l (e / 2) (Rhalf_pos e p)) as h.
    strip_truncations. destruct h as [N h]. refine (tr (N; fun m n hm hn => _)).
    refine (Rle_lt_trans _ _ _ (dist_tri (u m) x (u n))
              (Rlt_rewrite_r (Rhalf_sum e) (Rplus_lt_compat _ _ _ _ _ (h n hn)))).
    exact (Rlt_rewrite_l (dist_sym x (u m)) (h m hm)).
  Qed.

  (** * 3. Limits are unique *)

  Lemma dist_eq_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : X) (h : forall e : R, 0 < e -> d x y < e) : x = y.
  Proof.
    apply dist_eq. destruct (dist_nonneg d x y) as [l | q].
    - destruct (Rlt_irrefl _ (h _ l)).
    - exact q^.
  Qed.

  Lemma lim_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X) (x y : X) (lx : is_lim u eventually x)
    (ly : is_lim u eventually y)
    : x = y.
  Proof.
    apply dist_eq_small. intros e p.
    pose proof (fst (is_lim_sequence_metric_iff d u x) lx (e / 2) (Rhalf_pos e p)) as a.
    pose proof (fst (is_lim_sequence_metric_iff d u y) ly (e / 2) (Rhalf_pos e p)) as b.
    strip_truncations. destruct a as [N a], b as [M b].
    pose (n := nat_max N M).
    refine (Rle_lt_trans _ _ _ (dist_tri x (u n) y)
              (Rlt_rewrite_r (Rhalf_sum e) (Rplus_lt_compat _ _ _ _ (a n (leq_nat_max_l N M)) _))).
    exact (Rlt_rewrite_l (dist_sym y (u n)) (b n (leq_nat_max_r N M))).
  Qed.

  Global Instance ishprop_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} (u : nat -> X) : IsHProp {x : X & is_lim u eventually x}.
  Proof.
    apply hprop_allpath. intros [x lx] [y ly].
    apply path_sigma_hprop. exact (lim_unique u x y lx ly).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 4. Complete metrics *)

  Class IsComplete : Type
    := complete : forall u : nat -> X, IsCauchy u -> merely {x : X & is_lim u eventually x}.

  Definition lim_complete `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} `{!IsComplete} (u : nat -> X) (c : IsCauchy u)
    : {x : X & is_lim u eventually x}
    := Trunc_rec idmap (complete u c).

End Complete.

Example iscauchy_at {X : Type} (d : X -> X -> R) (u : nat -> X)
  : IsCauchy d u
    = forall e : R, 0 < e
      -> merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat -> d (u m) (u n) < e}
  := idpath.

(** * 5. [R] is complete

    Section 5's [Cauchy_crit] is [IsCauchy Rdist] by definition. *)

Example cauchy_crit_iscauchy `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> R) : Cauchy_crit u = IsCauchy Rdist u := idpath.

Global Instance iscomplete_R `{lem : ExcludedMiddle} `{ua : Univalence} : IsComplete Rdist.
Proof.
  intros u c. destruct (R_complete u c) as [l h]. exact (tr (l; fst (Un_cv_iff u l) h)).
Qed.
