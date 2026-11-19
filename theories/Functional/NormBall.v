(** Closed balls of a normed space as metric spaces. The closed ball
    [cball nE x₀ r] is the subtype of Topology/Metric's [closed_ball] of
    the distance of the norm, the [x] with [‖x₀ - x‖ ≤ r], equivalently
    [‖x - x₀‖ ≤ r] ([cball_pred_iff]), with the distance restricted to
    it ([cball_dist], Topology/CompactSubspace's [sub_dist]). A limit
    of points of the ball stays in it ([cball_lim]), so the closed ball
    of a Banach space is complete ([iscomplete_cball]): the contraction
    principle applies to maps of the ball into itself, as the inverse
    function theorem needs.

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

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Algebra Require Import Module.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric
  MetricLimit CompleteMetric ClosedLimit CompactSubspace.
From Quince.Functional Require Import Normed NormedInstances.

Local Open Scope hierarchy_scope.

(** * 1. The closed ball *)

Definition cball_pred `{ua : Univalence}
    {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R) : E -> HProp
  := closed_ball (norm_dist nE) x0 r.

Definition cball `{ua : Univalence}
    {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R) : Type
  := {x : E & cball_pred nE x0 r x}.

Definition cball_dist `{ua : Univalence} {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R)
  : cball nE x0 r -> cball nE x0 r -> R
  := sub_dist (norm_dist nE) (cball_pred nE x0 r).

Section NormBall.

  Context {E : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} (nE : E -> R).

  Global Instance ismetric_cball `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (x0 : E) (r : R) : IsMetric (cball_dist nE x0 r)
    := ismetric_sub_dist (norm_dist nE) (cball_pred nE x0 r).

  (** Membership read with the difference the other way round, as
      [nE (x - x0) ≤ r]. *)
  Lemma cball_pred_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE}
      (x0 : E) (r : R) (x : E) : cball_pred nE x0 r x <-> nE (x - x0) ≤ r.
  Proof.
    change (nE (x0 - x) ≤ r <-> nE (x - x0) ≤ r).
    rewrite (normed_minus_sym Rabs nE x0 x). exact (idmap, idmap).
  Qed.

  (** The centre is in the ball when [0 ≤ r]. *)
  Definition cball_center `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (x0 : E) (r : R) (pr : 0 ≤ r) : cball nE x0 r
    := (x0; closed_ball_center (norm_dist nE) x0 r pr).

  #[local] Instance open_E : Open E := open_metric (norm_dist nE).

  Lemma cball_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE}
      (x0 : E) (r : R) (u : nat -> E) (hu : forall n, cball_pred nE x0 r (u n))
    (y : E) (l : is_lim u eventually y)
    : cball_pred nE x0 r y.
  Proof. exact (dist_le_of_lim (norm_dist nE) u y x0 l O r (fun n _ => hu n)). Qed.

  (** * 2. Completeness *)

  Global Instance iscomplete_cball `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsBanach0 : !IsBanach E nE}
      (x0 : E) (r : R) : IsComplete (cball_dist nE x0 r).
  Proof.
    intros u cu.
    refine (Trunc_functor (-1) _ (banach_complete (fun n => (u n).1) cu)). intros [y l].
    refine ((y; cball_lim x0 r (fun n => (u n).1) (fun n => (u n).2) y l); _).
    apply (snd (is_lim_sequence_metric_iff (cball_dist nE x0 r) u _)).
    exact (fst (is_lim_sequence_metric_iff (norm_dist nE) (fun n => (u n).1) y) l).
  Qed.

End NormBall.

(** * 3. Examples *)

Example cball_pred_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x0 r x : R) : cball_pred Rabs x0 r x = Build_HProp (Rabs (x0 - x) ≤ r)
  := idpath.

Example cball_dist_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x0 x y : R) (r : R) (hx : Rabs (x0 - x) ≤ r) (hy : Rabs (x0 - y) ≤ r)
  : cball_dist Rabs x0 r (x; hx) (y; hy) = Rabs (x - y)
  := idpath.

Example cball_center_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x0 r : R) (pr : 0 ≤ r) : (cball_center Rabs x0 r pr).1 = x0
  := idpath.
