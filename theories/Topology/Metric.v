(** Metric spaces. A metric on a type [X] is a real-valued distance
    [d] ([IsMetric d]) that vanishes exactly on the diagonal, is
    symmetric, and satisfies the triangle inequality; it is then
    non-negative, and positive between distinct points. The open ball
    [ball d x e] holds of the points within [e] of [x], the closed ball
    [closed_ball d x r] of those within at most [r]. The balls form
    a base ([IsBase]), and the metric topology [open_metric d] is the
    topology they generate (Base). A subset is open in it exactly when
    each of its points is the centre of a ball inside it, and every
    ball is open. The neighbourhoods of a point are the subsets
    containing a ball around it, so in a metric space a subset that is
    a neighbourhood of each of its points is open, which for a general
    topology needs resizing (Space). A metric space is Hausdorff.

    Original over Base and FilterLimit; the definitions are the
    textbook ones (Munkres, Topology, section 20), with Mathlib's
    Topology.MetricSpace.Pseudo.Defs ([dist_self], [dist_comm],
    [dist_triangle], [dist_nonneg], [Metric.isOpen_iff],
    [Metric.isOpen_ball]) read for the statement shapes.

    Contents:
    1. Metrics and balls
    2. The metric topology
    3. Neighbourhoods
    4. Metric spaces are Hausdorff

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Base FilterLimit.

Local Open Scope hierarchy_scope.

(** * 1. Metrics and balls

    A type carries many metrics, so the distance is an explicit
    argument. *)

Class IsMetric {X : Type} (d : X -> X -> R) := {
  dist_self : forall x, d x x = 0 ;
  dist_eq : forall x y, d x y = 0 -> x = y ;
  dist_sym : forall x y, d x y = d y x ;
  dist_tri : forall x y z, d x z ≤ d x y + d y z }.

Definition ball {X : Type} (d : X -> X -> R) (x : X) (e : R) : X -> HProp
  := fun y => Build_HProp (d x y < e).

Example ball_at {X : Type} (d : X -> X -> R) (x y : X) (e : R)
  : ball d x e y = Build_HProp (d x y < e) := idpath.

(** The closed ball [closed_ball d x r] holds of the points within
    distance at most [r] of [x]. *)

Definition closed_ball `{ua : Univalence} {X : Type} (d : X -> X -> R) (x : X) (r : R) : X -> HProp
  := fun y => Build_HProp (d x y ≤ r).

Example closed_ball_at `{ua : Univalence} {X : Type} (d : X -> X -> R) (x y : X) (r : R)
  : closed_ball d x r y = Build_HProp (d x y ≤ r) := idpath.

Section Metric.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  Lemma dist_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x y : X) : 0 ≤ d x y.
  Proof.
    pose proof (Rle_rewrite_l (dist_self x)
                  (Rle_rewrite_r (ap (fun t => d x y + t) (dist_sym y x)) (dist_tri x y x)))
      as h.
    destruct (Rlt_trichotomy (d x y) 0) as [[l | e] | g].
    - destruct (Rlt_irrefl 0 (Rle_lt_trans _ _ _ h
                  (Rlt_rewrite_r (Rplus_0_l 0) (Rplus_lt_compat _ _ _ _ l l)))).
    - exact (inr e^).
    - exact (inl g).
  Qed.

  Lemma dist_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x y : X) (ne : x <> y) : 0 < d x y.
  Proof.
    destruct (dist_nonneg x y) as [l | e].
    - exact l.
    - destruct (ne (dist_eq x y e^)).
  Qed.

  Definition ball_center (x : X) (e : R) (p : 0 < e) : ball d x e x
    := Rlt_rewrite_l (dist_self x)^ p.

  (** A point [y] of [ball d x e] is the centre of a ball inside it. *)

  Definition ball_inside_pos `{ua : Univalence} (x y : X) (e : R) (b : ball d x e y) : 0 < e - d x y
    := Rlt_minus_pos _ _ b.

  Lemma ball_inside `{ua : Univalence}
      (x y : X) (e : R) : subset (ball d y (e - d x y)) (ball d x e).
  Proof.
    intros z c.
    refine (Rle_lt_trans _ _ _ (dist_tri x y z)
              (Rlt_rewrite_l (Rplus_comm _ _) (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (d x y) c)))).
    cring_paths.
  Qed.

  Definition ball_sub `{ua : Univalence}
      (x : X) (e e' : R) (p : e ≤ e') : subset (ball d x e) (ball d x e')
    := fun y b => Rlt_le_trans _ _ _ b p.

  Definition closed_ball_ball `{ua : Univalence} (x : X) (r s : R) (h : r < s)
    : subset (closed_ball d x r) (ball d x s)
    := fun y b => Rle_lt_trans _ _ _ b h.

  Definition closed_ball_center `{ua : Univalence} (x : X) (r : R) (h : 0 ≤ r) : closed_ball d x r x
    := Rle_rewrite_l (dist_self x)^ h.

  (** * 2. The metric topology *)

  Definition balls (j : X * R) : X -> HProp := ball d (fst j) (snd j).

  Example balls_at (x : X) (e : R) : balls (x, e) = ball d x e := idpath.

  Global Instance isbase_balls `{lem : ExcludedMiddle} `{ua : Univalence} : IsBase balls.
  Proof.
    split.
    - intro x. exact (tr ((x, 1); ball_center x 1 Rlt_0_1)).
    - intros [a e] [b e'] x u v. cbn in u, v.
      refine (tr ((x, Rmin (e - d a x) (e' - d b x));
                  (ball_center x _ (Rmin_pos _ _ (ball_inside_pos a x e u)
                                      (ball_inside_pos b x e' v)), _))).
      intros z w. split.
      + exact (ball_inside a x e z (ball_sub x _ _ (Rmin_l _ _) z w)).
      + exact (ball_inside b x e' z (ball_sub x _ _ (Rmin_r _ _) z w)).
  Defined. (* data: an instance whose fields are computed with *)

  Definition open_metric : Open X := open_base balls.

  Example open_metric_at (U : X -> HProp)
    : @is_open X open_metric U
      = forall x, U x -> merely {j : X * R & (d (fst j) x < snd j) * subset (balls j) U}%type
    := idpath.

  Definition istopology_metric `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} : @IsTopology X open_metric
    := istopology_base balls.

  (** A subset is open exactly when each of its points is the centre
      of a ball inside it. *)

  Lemma open_metric_iff `{ua : Univalence} (U : X -> HProp)
    : @is_open X open_metric U
      <-> (forall x, U x -> merely {e : R & (0 < e) * subset (ball d x e) U})%type.
  Proof.
    split.
    - intros oU x u. pose proof (oU x u) as b. strip_truncations.
      destruct b as [[a e] [b s]]. cbn in b.
      exact (tr (e - d a x; (ball_inside_pos a x e b,
                             fun z w => s z (ball_inside a x e z w)))).
    - intros h x u. pose proof (h x u) as b. strip_truncations. destruct b as [e [p s]].
      exact (tr ((x, e); (ball_center x e p, s))).
  Qed.

  Definition open_ball (x : X) (e : R) : @is_open X open_metric (ball d x e)
    := open_base_member balls (x, e).

  (** * 3. Neighbourhoods *)

  Lemma locally_metric_iff `{ua : Univalence} (x : X) (P : X -> HProp)
    : @locally X open_metric x P <-> merely {e : R & (0 < e) * subset (ball d x e) P}%type.
  Proof.
    split.
    - intro n. strip_truncations. destruct n as [U [[oU u] sU]].
      pose proof (fst (open_metric_iff U) oU x u) as b. strip_truncations.
      destruct b as [e [p s]]. exact (tr (e; (p, subset_trans _ _ _ s sU))).
    - intro b. strip_truncations. destruct b as [e [p s]].
      exact (tr (ball d x e; (open_ball x e, ball_center x e p, s))).
  Qed.

  (** Unlike a general topology, a metric topology needs no resizing
      to see that a subset which is a neighbourhood of each of its
      points is open: the balls are indexed by [X * R]. *)

  Lemma open_of_locally `{ua : Univalence}
      (P : X -> HProp) (h : forall x, P x -> @locally X open_metric x P)
    : @is_open X open_metric P.
  Proof.
    apply (snd (open_metric_iff P)). intros x p. exact (fst (locally_metric_iff x P) (h x p)).
  Qed.

  (** * 4. Metric spaces are Hausdorff *)

  Global Instance ishausdorff_metric `{lem : ExcludedMiddle} `{ua : Univalence}
      : @IsHausdorff X open_metric.
  Proof.
    intros x y ne. pose (r := d x y / 2).
    refine (tr (ball d x r; (ball d y r; (open_ball x r, open_ball y r,
                ball_center x r (Rhalf_pos _ (dist_pos x y ne)),
                ball_center y r (Rhalf_pos _ (dist_pos x y ne)), _)))).
    intros z u v.
    refine (Rlt_irrefl (d x y) (Rle_lt_trans _ _ _ (dist_tri x z y) _)).
    refine (Rlt_rewrite_r (Rhalf_sum (d x y)) (Rplus_lt_compat _ _ _ _ u _)).
    exact (Rlt_rewrite_l (dist_sym y z) v).
  Qed.

End Metric.
