(** Limits and continuity in metric spaces, by epsilons. A map into a
    metric space tends to [x] along a prefilter [F] exactly when, for
    each positive [e], [F] holds of the points sent within [e] of [x];
    along [eventually] this is the epsilon-[N] definition of the limit
    of a sequence. Under Funext, a map between metric spaces is
    continuous at [x] exactly when it is continuous there in the
    epsilon-delta sense. A
    map out of a metric space is continuous as soon as it is continuous
    at every point, the converse of FilterLimit's
    [continuous_at_of_continuous], which for a general topology needs
    resizing (Interior).

    Original over Metric and FilterLimit; textbook statements (Munkres,
    Topology, sections 18 and 21), with Mathlib's
    Topology.MetricSpace.Pseudo.Defs ([Metric.tendsto_nhds],
    [Metric.tendsto_atTop], [Metric.continuousAt_iff]) and
    [continuous_iff_continuousAt] read for the statement shapes.

    Contents:
    1. Limits along filters
    2. Continuity at a point
    3. Continuity from continuity at every point

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Limits along filters *)

Section Limits.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  Lemma is_lim_metric_iff {A : Type} (f : A -> X) (F : (A -> HProp) -> HProp) `{!IsPreFilter F} (x : X)
    : is_lim f F x <-> (forall e : R, 0 < e -> F (preimage f (ball d x e))).
  Proof.
    split.
    - intros l e p. exact (is_lim_open f F x l _ (open_ball d x e) (ball_center d x e p)).
    - intros h P n. pose proof (fst (locally_metric_iff d x P) n) as b. strip_truncations.
      destruct b as [e [p s]].
      exact (filter_imply _ (preimage f P) (fun a => s (f a)) (h e p)).
  Qed.

  Lemma is_lim_sequence_metric_iff (u : nat -> X) (x : X)
    : is_lim u eventually x
      <-> (forall e : R, 0 < e -> merely {N : nat & forall n, (N <= n)%nat -> d x (u n) < e}).
  Proof. exact (is_lim_metric_iff u eventually x). Qed.

End Limits.

(** * 2. Continuity at a point *)

Section ContinuousAt.

  Context `{Funext} {X Y : Type} (dX : X -> X -> R) `{!IsMetric dX} (dY : Y -> Y -> R)
    `{!IsMetric dY}.

  #[local] Instance open_X' : Open X := open_metric dX.
  #[local] Instance istopology_X' : IsTopology X := istopology_metric dX.
  #[local] Instance open_Y' : Open Y := open_metric dY.

  Lemma continuous_at_metric_iff (f : X -> Y) (x : X)
    : continuous_at f x
      <-> (forall e : R, 0 < e
           -> merely {r : R & (0 < r) * (forall y, dX x y < r -> dY (f x) (f y) < e)}%type).
  Proof.
    split.
    - intros c e p. exact (fst (locally_metric_iff dX x _)
                             (fst (is_lim_metric_iff dY f (locally x) (f x)) c e p)).
    - intro h. apply (snd (is_lim_metric_iff dY f (locally x) (f x))). intros e p.
      exact (snd (locally_metric_iff dX x _) (h e p)).
  Qed.

End ContinuousAt.

(** * 3. Continuity from continuity at every point *)

Section Continuous.

  Context {X Y : Type} (d : X -> X -> R) `{!IsMetric d} `{Open Y}.

  #[local] Instance open_X'' : Open X := open_metric d.

  Lemma continuous_of_continuous_at (f : X -> Y) (c : forall x, continuous_at f x)
    : IsContinuous f.
  Proof.
    intros V oV. apply (open_of_locally d). intros x v.
    exact (c x V (locally_open V oV (f x) v)).
  Qed.

  Definition continuous_metric_iff (f : X -> Y)
    : IsContinuous f <-> (forall x, continuous_at f x)
    := (fun c x => continuous_at_of_continuous f x, continuous_of_continuous_at f).

End Continuous.

End Classical.
