(** [H¹(0, 1)] of [PDE/SobolevH1] is a Hilbert space ([ishilbert_h1]).
    Its norm controls both coordinates of [(c, g)] and is controlled by
    them: [|c| ≤ ‖h1_class (c, g)‖ + ‖g‖] ([h1_const_le]), so
    [|c| ≤ 2 ‖(c, g)‖₁], and [‖(c, g)‖₁ ≤ |c| + 2 ‖g‖] ([h1_norm_le]). A
    Cauchy sequence in [H¹] therefore has Cauchy coordinates in [R] and
    in [L²(0, 1)], and the pair of their limits is its limit.

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), p. 58: after Definition
    3.23 the notes state, without proof, that [H^k(Ω)] is a Hilbert space
    with the inner product [⟨f, g⟩ = Σ_{|α| ≤ k} ∫ (∂^α f) (∂^α g) dx],
    for [k = 1] (4.13), p. 99. Hunter defines [H¹] by weak derivatives;
    this file proves completeness for [PDE/SobolevH1]'s carrier
    [R × L²(0, 1)].

    Contents:
    1. The norm against the coordinates
    2. Completeness

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import RealMetric.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import SobolevH1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SobolevH1Complete.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).
  Local Notation N1 := (inner_norm h1_inner).

  (** * 1. The norm against the coordinates *)

  Lemma h1_norm_parts `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : N1 p ≤ N (h1_class p) + N (h1_der p).
  Proof.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_class p)) as r0.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_der p)) as s0.
    pose proof (inner_norm_square (l2_qinner mu) (h1_class p)) as r2.
    pose proof (inner_norm_square (l2_qinner mu) (h1_der p)) as s2.
    pose proof (inner_norm_square h1_inner p) as a2.
    apply le_of_square_le; [linarith |].
    rewrite a2. unfold h1_inner. rewrite <- r2, <- s2.
    pose proof (Rmult_le_pos _ _ r0 s0) as q.
    assert (e : (N (h1_class p) + N (h1_der p)) * (N (h1_class p) + N (h1_der p))
                = N (h1_class p) * N (h1_class p) + N (h1_der p) * N (h1_der p)
                  + 2 * (N (h1_class p) * N (h1_der p))) by cring_paths.
    rewrite e. linarith.
  Qed.

  Lemma h1_class_norm_le `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : N (h1_class p) ≤ N1 p.
  Proof.
    pose proof (inner_self_nonneg (l2_qinner mu) (h1_class p)) as a.
    pose proof (inner_self_nonneg (l2_qinner mu) (h1_der p)) as b.
    unfold inner_norm, ip_norm. refine (sqrt_le_mono _ _ a _). unfold h1_inner. linarith.
  Qed.

  Lemma h1_der_norm_le `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : N (h1_der p) ≤ N1 p.
  Proof.
    pose proof (inner_self_nonneg (l2_qinner mu) (h1_class p)) as a.
    pose proof (inner_self_nonneg (l2_qinner mu) (h1_der p)) as b.
    unfold inner_norm, ip_norm. refine (sqrt_le_mono _ _ b _). unfold h1_inner. linarith.
  Qed.

  Theorem h1_const_le `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : Rabs (fst p) ≤ N (h1_class p) + N (snd p).
  Proof.
    pose proof (isleftmodule_l2 mu) as hm. pose proof (isinnerproduct_l2 mu) as hi.
    destruct p as [c g]. cbn [fst snd]. rewrite <- inner_norm_scalar_one.
    assert (e : scalar c l2i_one = h1_class (c, g) - lint_l2 g).
    { change (scalar c l2i_one = (scalar c l2i_one + lint_l2 g) - lint_l2 g).
      exact (group_op_inv_cancel_r _ _)^. }
    rewrite e.
    refine (Rle_trans _ _ _ (inner_norm_triangle (l2_qinner mu) _ _) _).
    rewrite (inner_norm_neg (l2_qinner mu)).
    pose proof (lint_l2_norm g). linarith.
  Qed.

  Corollary h1_const_le_norm `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : Rabs (fst p) ≤ 2 * N1 p.
  Proof.
    pose proof (h1_const_le p). pose proof (h1_class_norm_le p). pose proof (h1_der_norm_le p).
    change (h1_der p) with (snd p) in *. linarith.
  Qed.

  Theorem h1_norm_le `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : N1 p ≤ Rabs (fst p) + 2 * N (snd p).
  Proof.
    pose proof (isinnerproduct_l2 mu) as hi.
    destruct p as [c g].
    pose proof (h1_norm_parts (c, g)) as a.
    pose proof (inner_norm_triangle (l2_qinner mu) (scalar c l2i_one) (lint_l2 g)) as b.
    rewrite inner_norm_scalar_one in b.
    pose proof (lint_l2_norm g).
    change (h1_class (c, g)) with (scalar c l2i_one + lint_l2 g) in a.
    change (h1_der (c, g)) with g in a. cbn [fst snd]. linarith.
  Qed.

  (** * 2. Completeness *)

  Theorem ishilbert_h1 `{lem : ExcludedMiddle} `{ua : Univalence} : IsHilbert H1 h1_inner.
  Proof.
    pose proof (ishilbert_l2 mu) as hl.
    split; [exact _ |].
    intros u c.
    assert (c1 : IsCauchy Rdist (fun n => fst (u n))).
    { intros e p. pose proof (c (e / 2) (Rhalf_pos e p)) as k. strip_truncations.
      destruct k as [N0 k].
      refine (tr (N0; fun m n hm hn => _)).
      pose proof (k m n hm hn) as km. pose proof (h1_const_le_norm (u m - u n)) as b.
      change (Rabs (fst (u m) - fst (u n)) < e).
      change (inner_dist h1_inner (u m) (u n)) with (N1 (u m - u n)) in km.
      change (fst (u m - u n)) with (fst (u m) - fst (u n)) in b.
      pose proof (Rhalf_sum e). linarith. }
    assert (c2 : IsCauchy (inner_dist (l2_qinner mu)) (fun n => snd (u n))).
    { intros e p. pose proof (c e p) as k. strip_truncations. destruct k as [N0 k].
      exact (tr (N0; fun m n hm hn =>
                       Rle_lt_trans _ _ _ (h1_der_norm_le (u m - u n)) (k m n hm hn))). }
    pose proof (iscomplete_R _ c1) as l1.
    pose proof (hilbert_complete _ c2) as l2.
    strip_truncations. destruct l1 as [x l1], l2 as [y l2].
    refine (tr ((x, y); snd (is_lim_sequence_metric_iff (inner_dist h1_inner) u (x, y))
                          (fun e p => _))).
    pose proof (Rhalf_pos e p) as p2. pose proof (Rhalf_pos _ p2) as p4.
    pose proof (fst (is_lim_sequence_metric_iff Rdist _ x) l1 (e / 2) p2) as a.
    pose proof (fst (is_lim_sequence_metric_iff (inner_dist (l2_qinner mu)) _ y) l2 (e / 2 / 2) p4)
      as b.
    strip_truncations. destruct a as [N0 a], b as [M b].
    refine (tr (nat_max N0 M; fun n hn => _)).
    pose proof (a n (leq_trans (leq_nat_max_l N0 M) hn)) as an.
    pose proof (b n (leq_trans (leq_nat_max_r N0 M) hn)) as bn.
    pose proof (h1_norm_le ((x, y) - u n)) as k.
    change (inner_dist h1_inner (x, y) (u n)) with (N1 ((x, y) - u n)).
    change (fst ((x, y) - u n)) with (x - fst (u n)) in k.
    change (snd ((x, y) - u n)) with (y - snd (u n)) in k.
    change (Rdist x (fst (u n))) with (Rabs (x - fst (u n))) in an.
    change (inner_dist (l2_qinner mu) y (snd (u n))) with (N (y - snd (u n))) in bn.
    pose proof (Rhalf_sum e). pose proof (Rhalf_sum (e / 2)). linarith.
  Qed.

End SobolevH1Complete.
