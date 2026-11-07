(** Closed balls of a normed space as metric spaces. The closed ball
    [cball nE x₀ r] is the subtype of the [x] with [‖x - x₀‖ ≤ r], with the
    distance of the norm restricted to it ([cball_dist], Topology/
    CompactSubspace's [sub_dist]). A limit of points of the ball stays in
    it ([cball_lim]), so the closed ball of a Banach space is complete
    ([iscomplete_cball]): the contraction principle applies to maps of the
    ball into itself, as the inverse function theorem needs.

    No excluded middle and no choice are used.

    Original; the hint docs/hints/23-calculus.md (step 4 of "The mean
    value inequality") for the statement, Topology/ClosedLimit's
    [dist_le_of_lim] for the proof.

    Contents:
    1. The closed ball
    2. Completeness
    3. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Algebra Require Import Module.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric
  MetricLimit CompleteMetric ClosedLimit CompactSubspace.
From Quince.Functional Require Import Normed NormedInstances.

Local Open Scope hierarchy_scope.

(** * 1. The closed ball *)

Definition cball_pred {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R) (x : E)
  : HProp
  := Build_HProp (nE (x - x0) ≤ r).

Definition cball {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R) : Type
  := {x : E & cball_pred nE x0 r x}.

Definition cball_dist {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R)
  : cball nE x0 r -> cball nE x0 r -> R
  := sub_dist (norm_dist nE) (cball_pred nE x0 r).

Section NormBall.

  Context {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (nE : E -> R) `{!IsNormed E nE}.

  Global Instance ismetric_cball (x0 : E) (r : R) : IsMetric (cball_dist nE x0 r)
    := ismetric_sub_dist (norm_dist nE) (cball_pred nE x0 r).

  (** The centre is in the ball when [0 ≤ r]. *)
  Definition cball_center (x0 : E) (r : R) (pr : 0 ≤ r) : cball nE x0 r.
  Proof.
    refine (x0; _). change (nE (x0 - x0) ≤ r).
    rewrite (group_inv_r (op := plus) x0), (normed_norm_zero Rabs nE). exact pr.
  Defined. (* data: the centre as a point of the ball, whose first component computes *)

  #[local] Instance open_E : Open E := open_metric (norm_dist nE).

  Lemma cball_lim (x0 : E) (r : R) (u : nat -> E) (hu : forall n, nE (u n - x0) ≤ r) (y : E)
    (l : is_lim u eventually y)
    : nE (y - x0) ≤ r.
  Proof.
    assert (hu' : forall n, (O <= n)%nat -> norm_dist nE x0 (u n) ≤ r).
    { intros n _. unfold norm_dist. rewrite (normed_minus_sym Rabs nE). exact (hu n). }
    pose proof (dist_le_of_lim (norm_dist nE) u y x0 l O r hu') as b.
    unfold norm_dist in b. rewrite (normed_minus_sym Rabs nE) in b. exact b.
  Qed.

  (** * 2. Completeness *)

  Context `{!IsBanach E nE}.

  Global Instance iscomplete_cball (x0 : E) (r : R) : IsComplete (cball_dist nE x0 r).
  Proof.
    intros u cu.
    refine (Trunc_functor (-1) _ (banach_complete (fun n => (u n).1) cu)). intros [y l].
    refine ((y; cball_lim x0 r (fun n => (u n).1) (fun n => (u n).2) y l); _).
    apply (snd (is_lim_sequence_metric_iff (cball_dist nE x0 r) u _)).
    exact (fst (is_lim_sequence_metric_iff (norm_dist nE) (fun n => (u n).1) y) l).
  Qed.

End NormBall.

(** * 3. Examples *)

Example cball_dist_at (x0 x y : R) (r : R) (hx : Rabs (x - x0) ≤ r) (hy : Rabs (y - x0) ≤ r)
  : cball_dist Rabs x0 r (x; hx) (y; hy) = Rabs (x - y)
  := idpath.

Example cball_center_at (x0 r : R) (pr : 0 ≤ r) : (cball_center Rabs x0 r pr).1 = x0
  := idpath.
