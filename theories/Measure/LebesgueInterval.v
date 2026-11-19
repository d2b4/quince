(** The outer measure of a closed interval. Under [ExcludedMiddle], for
    [a ≤ b] the Lebesgue outer measure of [[a, b]] is [b - a]. One
    interval slightly wider than [[a, b]] gives the outer bounds above
    [b - a]. For the converse, the open intervals of a cover are open in
    the metric topology, so Heine-Borel (Topology/CompactInterval)
    leaves finitely many of them covering [[a, b]]; all lie among the
    first [N + 1] terms of the cover, whose total length is at least
    [b - a] by Measure/IntervalLength and at most any outer bound.

    Original; Folland, *Real Analysis*, section 1.5, and Royden,
    *Real Analysis*, chapter 2, proposition 1, for the statement and
    the argument.

    Contents:
    1. Open intervals are open
    2. Initial segments of a cover
    3. The outer measure of [[a, b]]

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType
  ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory Operations Notations
  Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Dist Sum.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Metric RealMetric RealContinuous Compact MetricCompact
  CompactInterval.
From Quince.Measure Require Import IntervalLength OuterMeasure.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance open_R.

(** * 1. Open intervals are open *)

Lemma open_open_interval `{Funext} (c d : R) : is_open (open_interval c d).
Proof.
  pose proof (istopology_metric Rdist). exact (open_meet _ _ (open_R_gt c) (open_R_lt d)).
Qed.

(** * 2. Initial segments of a cover *)

Section Restrict.

  Context (I : nat -> R * R).

  Lemma inlist_restrict (N i : nat) (p : (i <= N)%nat) : InList (I i) (list_restrict I (S N)).
  Proof.
    induction N as [| N IH].
    - destruct (path_zero_leq_zero_r _ p)^. exact (inl idpath).
    - rewrite list_restrict_succ. apply equiv_inlist_app.
      destruct (leq_succ_dichotomy p) as [e | q].
      + right. destruct e^. exact (inl idpath).
      + left. exact (IH q).
  Qed.

  Lemma restrict_inlist (N : nat) (q : R * R) (j : InList q (list_restrict I N))
    : merely {i : nat & I i = q}.
  Proof.
    induction N as [| N IH].
    - destruct j.
    - rewrite list_restrict_succ in j.
      destruct ((equiv_inlist_app _ _ q)^-1 j) as [k | [e | []]].
      + exact (IH k).
      + exact (tr (N; e)).
  Qed.

  Lemma length_sum_restrict (N : nat)
    : length_sum (list_restrict I (S N)) = sum_f_R0 (interval_length I) N.
  Proof.
    induction N as [| N IH].
    - change ((snd (I 0%nat) - fst (I 0%nat)) + 0 = 0 + (snd (I 0%nat) - fst (I 0%nat))).
      cring_paths.
    - rewrite list_restrict_succ, length_sum_app, IH. refine (_ @ (tech5 _ N)^).
      change (sum_f_R0 (interval_length I) N + ((snd (I (S N)) - fst (I (S N))) + 0)
              = sum_f_R0 (interval_length I) N + (snd (I (S N)) - fst (I (S N)))).
      cring_paths.
  Qed.

End Restrict.

Example length_sum_restrict_zero (I : nat -> R * R)
  : list_restrict I 1 = [I 0%nat] := idpath.

(** * 3. The outer measure of [[a, b]] *)

Definition wide_cover (a b e : R) (n : nat) : R * R
  := match n with O => (a - e, b + e) | S _ => (a, a) end.

Example wide_cover_one (a b e : R) : wide_cover a b e 1 = (a, a) := idpath.

Lemma sum_wide_cover (a b e : R) (N : nat)
  : sum_f_R0 (interval_length (wide_cover a b e)) N = (b - a) + (e + e).
Proof.
  induction N as [| N IH].
  - change (0 + ((b + e) - (a - e)) = (b - a) + (e + e)). cring_paths.
  - refine (tech5 _ N @ ap (fun w => w + _) IH @ _).
    change ((b - a) + (e + e) + (a - a) = (b - a) + (e + e)). cring_paths.
Qed.

Theorem outer_measure_interval `{Funext} (a b : R) (p : a ≤ b)
  : is_outer_measure (closed_interval a b) (b - a).
Proof.
  split.
  - intros s bs. strip_truncations. destruct bs as [I [[le cv] bs]].
    pose proof (compact_interval a b nat (fun n => open_interval (fst (I n)) (snd (I n)))
                  (fun n => open_open_interval _ _) cv) as fc.
    strip_truncations. destruct fc as [l cl].
    refine (Rle_trans _ _ _ _ (Rle_rewrite_l (length_sum_restrict I (list_max l))^ (bs _))).
    refine (finite_cover_length _ _ a b _).
    + intros q j. pose proof (restrict_inlist I _ q j) as w. strip_truncations.
      destruct w as [i e]. destruct e. exact (le i).
    + intros x ax xb. pose proof (cl x (ax, xb)) as w. strip_truncations.
      destruct w as [i [j u]].
      exact (tr (I i; (inlist_restrict I _ i (inlist_le_max i l j), u))).
  - intros eps pe. pose (e := eps / 2). pose proof (Rhalf_pos eps pe) as pe2.
    assert (lo : a - e < a).
    { refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (- e)
                (Rlt_plus_pos a e pe2)))); cring_paths. }
    assert (hi : b < b + e) by exact (Rlt_plus_pos b e pe2).
    refine (tr (wide_cover a b e; ((_, _), _))).
    + intros [| n]; cbn.
      * exact (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ lo (Rle_trans _ _ _ p (Rlt_le_incl _ _ hi)))).
      * exact (Rle_refl a).
    + intros x [ax xb]. refine (tr (0%nat; _)). cbn.
      exact (Rlt_le_trans _ _ _ lo ax, Rle_lt_trans _ _ _ xb hi).
    + intro N. right. refine (sum_wide_cover a b e N @ _). exact (ap _ (Rhalf_sum eps)).
Qed.

End Classical.
