(** Closed bounded intervals are compact (Heine-Borel). Under
    [ExcludedMiddle], the closed interval [closed_interval a b] is a
    compact subset of [R] in its metric topology. The proof is the
    supremum argument of Analysis/IntervalCover: the points [x] of
    [a, b] for which [a, x] has a finite subcover have a least upper
    bound [c]; an open of the cover holds a ball around [c], so the
    finite subcover of a point of that set close to [c], with that open
    added, covers a little beyond [c] unless [c] is [b]. Consequences:
    closed bounded intervals are closed, and, with Compact and
    MetricCompact, a function continuous at every point in section 5's
    sense is bounded on [a, b].

    Original over Compact, MetricCompact and RealMetric, using
    IntervalCover's [lub_approx]; textbook statements (Munkres,
    Topology, section 27), with Mathlib's [isCompact_Icc] and
    [IsCompact.exists_bound_of_continuousOn] read for the statement
    shapes.

    Contents:
    1. Closed intervals
    2. Heine-Borel
    3. Consequences

    Layer: Topology.
    Dependencies: Space, Base, Metric, MetricLimit, RealMetric, Compact,
    MetricCompact; Reals Axioms, Ring, Order, Inequalities, MinMax, Abs,
    Dist, Completeness; Analysis Sequences, Continuity, IntervalCover;
    Hierarchy Operations, Notations, Subsets; HoTT Basics, Types,
    Truncations, Universes.TruncType, ExcludedMiddle, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Abs Dist Completeness.
From Quince.Analysis Require Import Sequences Continuity IntervalCover.
From Quince.Topology Require Import Space Base Metric MetricLimit RealMetric Compact
  MetricCompact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.

(** * 1. Closed intervals *)

Definition closed_interval (a b : R) : R -> HProp := fun x => Build_HProp ((a ≤ x) * (x ≤ b)).

Example closed_interval_at (a b x : R)
  : closed_interval a b x = Build_HProp ((a ≤ x) * (x ≤ b)) := idpath.

(** * 2. Heine-Borel *)

Section HeineBorel.

  Context `{ExcludedMiddle}.

  Theorem compact_interval (a b : R) : IsCompact (closed_interval a b).
  Proof.
    intros I U oU cov.
    destruct (Rle_lt_dec a b) as [hab | hba].
    2: { refine (tr (nil; fun x k => Empty_rec _)).
         exact (Rlt_not_le _ _ hba (Rle_trans _ _ _ (fst k) (snd k))). }
    set (S := fun x => Build_HProp ((a ≤ x) * (x ≤ b)
                                    * merely {l : list I & covers_list U l (closed_interval a x)})).
    assert (Sa : S a).
    { refine ((Rle_refl a, hab), _).
      refine (Trunc_functor (-1) _ (cov a (Rle_refl a, hab))). intros [i u].
      refine ([i]; fun y k => tr (i; (inl idpath, _))).
      exact (transport (fun w => U i w) (Rle_antisym _ _ (snd k) (fst k))^ u). }
    assert (hb : bound S) by exact (tr (b; fun x sx => snd (fst sx))).
    destruct (completeness S hb (tr (a; Sa))) as [c [ub least]].
    pose proof (ub a Sa) as ac.
    pose proof (least b (fun x sx => snd (fst sx))) as cb.
    refine (Trunc_rec _ (cov c (ac, cb))). intros [i u].
    refine (Trunc_rec _ (fst (open_metric_iff Rdist (U i)) (oU i) c u)). intros [r [pr sr]].
    pose proof (Rhalf_pos r pr) as pr2.
    refine (Trunc_rec _ (lub_approx S c r (ub, least) pr)). intros [x [[[ax xb] Sx] cx]].
    refine (Trunc_rec _ Sx). intros [l hl].
    set (t := Rmin b (c + r / 2)).
    assert (ct : c < c + r / 2) by exact (Rlt_plus_pos c _ pr2).
    assert (St : S t).
    { refine ((Rmin_glb _ _ _ hab (Rle_trans _ _ _ ac (Rlt_le_incl _ _ ct)), Rmin_l _ _), _).
      refine (tr (i :: l; fun y k => _)). destruct k as [ay yt].
      destruct (Rle_lt_dec y x) as [yx | xy].
      - refine (Trunc_functor (-1) _ (hl y (ay, yx))). intros [j [h v]].
        exact (j; (inr h, v)).
      - refine (tr (i; (inl idpath, sr y _))).
        refine (Rlt_rewrite_l (Rdist_sym y c) (Rdist_lt_of_bounds _ _ _ _ _)).
        + exact (Rlt_trans _ _ _ cx xy).
        + refine (Rle_lt_trans _ _ _ (Rle_trans _ _ _ yt (Rmin_r _ _)) _).
          refine (Rlt_rewrite_r _ (Rplus_lt_compat_l c _ _ (Rlt_rewrite_r (Rhalf_sum r)
                    (Rlt_plus_pos (r / 2) _ pr2)))). ring_paths. }
    pose proof (ub t St) as tc.
    destruct (Rle_lt_dec b (c + r / 2)) as [h | h].
    - exact (snd (transport S (Rmin_left b _ h) St)).
    - refine (Empty_rec (Rlt_not_le _ _ ct (transport (fun w => w ≤ c) _ tc))).
      exact (Rmin_right b _ (Rlt_le_incl _ _ h)).
  Qed.

  (** * 3. Consequences *)

  Corollary closed_closed_interval `{Funext} (a b : R) : closed (closed_interval a b).
  Proof. exact (compact_closed Rdist _ (compact_interval a b)). Qed.

  (** The boundedness theorem again, now from compactness: the image
      of [a, b] is compact, so it lies in a ball around [0]. *)

  Theorem continuous_bounded_interval `{Funext} (f : R -> R)
    (cf : forall x, continuity_pt f x) (a b : R)
    : merely {M : R & forall x, a ≤ x -> x ≤ b -> Rabs (f x) < M}.
  Proof.
    pose proof (fst (continuity_iff f) cf) as c.
    pose proof (compact_bounded Rdist _ (compact_image f _ (compact_interval a b)) 0) as e.
    strip_truncations. destruct e as [M s].
    refine (tr (M; fun x ax xb => _)).
    refine (Rlt_rewrite_l (Rdist_sym 0 (f x) @ Rdist_0_r (f x)) _).
    exact (s (f x) (tr (x; ((ax, xb), idpath)))).
  Qed.

End HeineBorel.
