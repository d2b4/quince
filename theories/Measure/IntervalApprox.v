(** A Borel subset of [R] of finite Lebesgue measure is close to a
    finite union of open intervals. The union of the open intervals
    [I 0], ..., [I N] is [interval_union I N], open and so Borel. For a
    Borel [A] with [λ(A) = r < ∞] and [ε > 0], a cover of [A] by open
    intervals [I n] with lengths summing to at most [r + ε/2] has a union
    [G] with [λ(G) ≤ r + ε/2], so [λ(G \ A) ≤ ε/2]
    ([lebesgue_cover_diff]). The partial sums of the lengths increase to
    a limit, so past some [N] the remaining lengths sum to less than
    [ε/2]; those intervals cover [A \ E] for [E = interval_union I N]
    ([lebesgue_cover_tail]), while [E \ A] lies in [G \ A]. So
    [λ(A \ E) + λ(E \ A) ≤ ε] ([lebesgue_interval_approx]).

    Original, following the proof of Axler, *Measure, Integration & Real
    Analysis* (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    3.47 (pp. 97-98), which goes through an open superset and its
    decomposition into disjoint open intervals; here the cover behind
    the outer measure takes the place of both.

    Contents:
    1. Finite unions of open intervals
    2. Approximation by finite unions
    3. Examples

    Layer: Measure.
    Dependencies: LebesgueBorel, LebesgueOuter, LebesgueInterval,
    OuterMeasure, IntervalLength, Measure, Borel, SigmaAlgebra,
    ExtendedReal, ExtendedSeries, ExtendedSup; Analysis Sequences,
    AbsoluteSeries, RobbinsSiegmundPath; Topology Space, Metric, RealMetric;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, Dist, Sum; Hierarchy Operations, Notations, Orders, Subsets,
    Projective; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences AbsoluteSeries RobbinsSiegmundPath.
From Quince.Topology Require Import Space Metric RealMetric.
From Quince.Measure Require Import IntervalLength OuterMeasure ExtendedReal ExtendedSeries
  ExtendedSup LebesgueOuter LebesgueInterval SigmaAlgebra Borel Measure LebesgueBorel.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance open_R.

(** * 1. Finite unions of open intervals *)

(** The union of the open intervals [I 0], ..., [I N]. *)
Definition interval_union (I : nat -> R * R) (N : nat) : R -> HProp
  := sup (fun k : {n : nat & (n <= N)%nat} => open_interval (fst (I k.1)) (snd (I k.1))).

(** The union of all the open intervals [I n]. *)
Definition interval_cover_union (I : nat -> R * R) : R -> HProp
  := sup (fun n : nat => open_interval (fst (I n)) (snd (I n))).

Section Unions.

  Context `{Univalence} `{ExcludedMiddle}.

  #[local] Instance istopology_R : IsTopology R := istopology_metric Rdist.

  Lemma measurable_interval_union (I : nat -> R * R) (N : nat)
    : is_measurable (interval_union I N).
  Proof.
    apply borel_open, open_sup.
    intro k. exact (open_open_interval _ _).
  Qed.

  Lemma measurable_interval_cover_union (I : nat -> R * R)
    : is_measurable (interval_cover_union I).
  Proof.
    apply borel_open, open_sup.
    intro n. exact (open_open_interval _ _).
  Qed.

End Unions.

(** * 2. Approximation by finite unions *)

Section Approx.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** A cancellation in [[0, ∞]]. *)
  Lemma ennreal_le_cancel_fin (r e : R) (hr : 0 ≤ r) (he : 0 ≤ e) (hre : 0 ≤ r + e)
    (x : ennreal) (h : fin r hr + x ≤ fin (r + e) hre)
    : x ≤ fin e he.
  Proof. destruct x as [[y hy] | []]; cbn in *. 1: linarith. destruct h. Qed.

  (** The union [G] of a cover of [A] by open intervals of total length
      at most [r + e], for [λ(A) = r], exceeds [A] by at most [e]. *)
  Lemma lebesgue_cover_diff (A : R -> HProp) (mA : is_measurable A) (r : R) (hr : 0 ≤ r)
    (hA : lebesgue A = fin r hr) (e : R) (he : 0 ≤ e) (I : nat -> R * R)
    (cI : IsIntervalCover A I) (bI : forall N, sum_f_R0 (interval_length I) N ≤ r + e)
    : lebesgue (interval_cover_union I ⊓ complement A) ≤ fin e he.
  Proof.
    assert (hre : 0 ≤ r + e) by linarith.
    assert (sub : subset A (interval_cover_union I)) by exact (snd cI).
    assert (lG : lebesgue (interval_cover_union I) ≤ fin (r + e) hre).
    { rewrite lebesgue_at. apply lebesgue_outer_le_fin. intros d hd.
      refine (outer_bound_le _ (r + e) _ _ _). 1: linarith.
      exact (tr (I; ((fst cI, fun x u => u), bI))). }
    pose proof (emeasure_diff lebesgue A _ mA (measurable_interval_cover_union I) sub) as d.
    apply (ennreal_le_cancel_fin r e hr he hre). rewrite <- hA, <- d. exact lG.
  Qed.

  (** What a cover of [A] leaves outside [interval_union I N] the
      intervals past [N] cover. *)
  Lemma lebesgue_cover_tail (A : R -> HProp) (I : nat -> R * R) (cI : IsIntervalCover A I)
    (N : nat) (e : R) (he : 0 ≤ e)
    (bt : forall M, block_sum (interval_length I) N (S M) ≤ e)
    : lebesgue (A ⊓ complement (interval_union I N)) ≤ fin e he.
  Proof.
    rewrite lebesgue_at. apply lebesgue_outer_le_fin. intros d hd.
    refine (outer_bound_le _ e _ _ _). 1: linarith.
    refine (tr ((fun i => I (S (N + i))); ((fun i => fst cI _, _), bt))).
    intros x [a ne]. pose proof (snd cI x a) as w. strip_truncations. destruct w as [n w].
    destruct (dec (n <= N)%nat) as [l | l].
    - destruct (ne (tr ((n; l); w))).
    - pose proof (nat_add_sub_r_cancel (fst gt_iff_not_leq l)) as q.
      refine (tr ((n - S N)%nat; _)).
      exact (transport (fun k => open_interval (fst (I k)) (snd (I k)) x) q^ w).
  Qed.

  Theorem lebesgue_interval_approx (A : R -> HProp) (mA : is_measurable A)
    (hA : lebesgue A <> infty) (eps : R) (he : 0 < eps)
    : merely {I : nat -> R * R & {N : nat &
        lebesgue (A ⊓ complement (interval_union I N))
        + lebesgue (interval_union I N ⊓ complement A) ≤ of_real eps}}.
  Proof.
    assert (hfin : {r : R & {hr : 0 ≤ r & lebesgue A = fin r hr}}).
    { revert hA. destruct (lebesgue A) as [[r hr] | []]; intro hA.
      - exact (r; (hr; idpath)).
      - destruct (hA idpath). }
    destruct hfin as [r [hr ea]].
    pose (e := eps / 2). assert (pe : 0 < e) by exact (Rhalf_pos eps he).
    assert (pe' : 0 ≤ e) by exact (Rlt_le_incl _ _ pe).
    assert (io : is_outer_measure A r) by exact (snd (lebesgue_outer_iff A r hr) ea).
    pose proof (snd io e pe) as b. strip_truncations. destruct b as [I [cI bI]].
    (** The partial sums of the lengths increase to a limit [l]. *)
    pose (u := sum_f_R0 (interval_length I)).
    assert (gu : forall t, u t ≤ u (S t)).
    { intro t. unfold u. rewrite tech5. pose proof (fst cI (S t)). unfold interval_length.
      linarith. }
    destruct (growing_bounded_cv u gu (r + e) bI) as [l cv].
    pose proof (cv (e / 2) (Rhalf_pos e pe)) as c. strip_truncations. destruct c as [N c].
    refine (tr (I; (N; _))).
    assert (bt : forall M, block_sum (interval_length I) N (S M) ≤ e).
    { intro M. pose proof (sum_f_R0_block (interval_length I) N (S M)) as q.
      pose proof (Rdist_lt_bounds _ _ _ (c N _)) as c1.
      pose proof (Rdist_lt_bounds _ _ _ (c (N + S M)%nat _)) as c2.
      unfold u in c1, c2. destruct c1, c2. linarith. }
    pose proof (lebesgue_cover_tail A I cI N e pe' bt) as t1.
    assert (t2 : lebesgue (interval_union I N ⊓ complement A) ≤ fin e pe').
    { refine (transitivity _ (lebesgue_cover_diff A mA r hr ea e pe' I cI bI)).
      refine (emeasure_mono lebesgue _ _ (measurable_diff _ _ (measurable_interval_union I N) mA)
                (measurable_diff _ _ (measurable_interval_cover_union I) mA) _).
      intros x [w na]. split. 2: exact na.
      strip_truncations. destruct w as [k w]. exact (tr (k.1; w)). }
    rewrite (of_real_fin eps (Rlt_le_incl _ _ he)).
    refine (transitivity (ennreal_plus_le_compat _ _ _ _ t1 t2) _).
    cbn. unfold e. linarith.
  Qed.

End Approx.

(** * 3. Examples *)

Example interval_union_in (I : nat -> R * R) (N n : nat) (l : (n <= N)%nat) (x : R)
  (w : open_interval (fst (I n)) (snd (I n)) x)
  : interval_union I N x
  := tr ((n; l); w).

Example interval_cover_union_in (I : nat -> R * R) (n : nat) (x : R)
  (w : open_interval (fst (I n)) (snd (I n)) x)
  : interval_cover_union I x
  := tr (n; w).
