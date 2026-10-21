(** Closed bounded intervals are compact (Heine-Borel). Under
    [ExcludedMiddle], the closed interval [closed_interval a b] is a
    compact subset of [R] in its metric topology. The proof is the
    supremum argument of Analysis/IntervalCover: the points [x] of
    [a, b] for which [a, x] has a finite subcover have a least upper
    bound [c]; an open of the cover holds a ball around [c], so the
    finite subcover of a point of that set close to [c], with that open
    added, covers a little beyond [c] unless [c] is [b]. Consequences:
    closed bounded intervals are closed, and, by RealContinuous, a
    function continuous at every point in section 5's sense is bounded
    on [a, b].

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
    MetricCompact, RealContinuous; Reals Axioms, Ring, Order, Inequalities, MinMax, Abs,
    Dist, Completeness; Analysis Sequences, Continuity, IntervalCover;
    Numbers Linarith; Hierarchy Operations, Notations, Orders, Monoid,
    Ring, Field, OrderedRing, OrderedField, HPropLattice, Subsets; HoTT Basics, Types,
    Truncations, Universes.TruncType, ExcludedMiddle, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Abs Dist Completeness.
From Quince.Analysis Require Import Sequences Continuity IntervalCover.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Base Metric MetricLimit RealMetric Compact
  MetricCompact RealContinuous.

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

  (** The start: one open holding [a] covers [[a, a]]. *)
  Lemma cover_point {I : Type} (U : I -> R -> HProp) (a : R) (i : I) (u : U i a)
    : covers_list U [i] (closed_interval a a).
  Proof.
    intros y k. refine (tr (i; (inl idpath, _))).
    exact (transport (fun w => U i w) (Rle_antisym _ _ (snd k) (fst k))^ u).
  Qed.

  (** The step: a cover of [[a, x]], with [x] within [r] below [c], and an open holding
      the ball of radius [r] around [c], cover [[a, t]] for [t] up to [c + r / 2]. *)
  Lemma cover_extend {I : Type} (U : I -> R -> HProp) (a c r x t : R) (i : I) (l : list I)
    (pr : 0 < r) (sr : subset (ball Rdist c r) (U i)) (cx : c - r < x)
    (hl : covers_list U l (closed_interval a x)) (tc : t ≤ c + r / 2)
    : covers_list U (i :: l) (closed_interval a t).
  Proof.
    intros y k. destruct k as [ay yt].
    destruct (Rle_lt_dec y x) as [yx | xy].
    - refine (Trunc_functor (-1) _ (hl y (ay, yx))). intros [j [h v]].
      exact (j; (inr h, v)).
    - refine (tr (i; (inl idpath, sr y _))).
      refine (Rlt_rewrite_l (Rdist_sym y c)
                (Rdist_lt_of_bounds _ _ _ (Rlt_trans _ _ _ cx xy) _)).
      linarith.
  Qed.

  (** The end: a point [min b (c + s)] of the set below its supremum [c] is [b]. *)
  Lemma Rmin_shift_left (b c s : R) (hs : 0 < s) (h : Rmin b (c + s) ≤ c)
    : Rmin b (c + s) = b.
  Proof.
    destruct (Rle_lt_dec b (c + s)) as [h' | h']; [exact (Rmin_left _ _ h') |].
    rewrite (Rmin_right b _ (Rlt_le_incl _ _ h')) in h.
    apply Empty_rec. refine (Rlt_irrefl c _). linarith.
  Qed.

  Theorem compact_interval (a b : R) : IsCompact (closed_interval a b).
  Proof.
    intros I U oU cov.
    destruct (Rle_lt_dec a b) as [hab | hba].
    2: { refine (tr (nil; fun x k => Empty_rec _)).
         exact (Rlt_not_le _ _ hba (Rle_trans _ _ _ (fst k) (snd k))). }
    set (S := fun x => Build_HProp ((a ≤ x) * (x ≤ b)
                                    * merely {l : list I & covers_list U l (closed_interval a x)})).
    assert (Sa : S a).
    { refine ((Rle_refl a, hab), Trunc_functor (-1) (fun iu => ([iu.1]; _))
                                   (cov a (Rle_refl a, hab))).
      exact (cover_point U a iu.1 iu.2). }
    assert (hb : bound S) by exact (tr (b; fun x sx => snd (fst sx))).
    destruct (completeness S hb (tr (a; Sa))) as [c [ub least]].
    pose proof (ub a Sa) as ac.
    refine (Trunc_rec _ (cov c (ac, least b (fun x sx => snd (fst sx))))). intros [i u].
    refine (Trunc_rec _ (fst (open_metric_iff Rdist (U i)) (oU i) c u)). intros [r [pr sr]].
    refine (Trunc_rec _ (lub_approx S c r (ub, least) pr)). intros [x [[[ax xb] Sx] cx]].
    refine (Trunc_rec _ Sx). intros [l hl].
    assert (St : S (Rmin b (c + r / 2))).
    { refine ((Rmin_glb _ _ _ hab _, Rmin_l _ _), tr (i :: l; _)).
      - linarith.
      - exact (cover_extend U a c r x _ i l pr sr cx hl (Rmin_r _ _)). }
    exact (snd (transport S (Rmin_shift_left b c (r / 2) (Rhalf_pos r pr) (ub _ St)) St)).
  Qed.

  (** * 3. Consequences *)

  Corollary closed_closed_interval `{Funext} (a b : R) : closed (closed_interval a b).
  Proof. exact (compact_closed Rdist _ (compact_interval a b)). Qed.

  (** The boundedness theorem again, now from compactness, by
      [RealContinuous.continuous_bounded_on] at [[a, b]]. *)

  Theorem continuous_bounded_interval `{Funext} (f : R -> R)
    (cf : forall x, continuity_pt f x) (a b : R)
    : merely {M : R & forall x, a ≤ x -> x ≤ b -> Rabs (f x) < M}.
  Proof.
    pose proof (continuous_bounded_on Rdist f (fst (continuity_iff f) cf) _
                  (compact_interval a b)) as e.
    strip_truncations.
    exact (tr (e.1 + 1; fun x ax xb => Rle_lt_trans _ _ _ (e.2 x (ax, xb))
                                         (Rlt_plus_pos _ _ Rlt_0_1))).
  Qed.

End HeineBorel.
