(** Complex [L²] as pairs of real classes: [L2C mu] is [Lp mu 2 * Lp mu 2], with the sum of the
    two real inner products as its inner product ([l2c_inner]), the real part of the complex one.
    It is a real Hilbert space ([ishilbert_l2c]).
    Complex scalars are a pair of real ones and [(u, v) ↦
    (− v, u)]; they are not stated here.

    Original, over [Measure/L2Hilbert]. Axler, *Measure, Integration & Real Analysis* (Springer GTM
    282, 2020; author's PDF dated 12 June 2026), works in complex [L²] throughout section 11C.

    Contents:
    1. The pairs and their operations
    2. The inner product
    3. Completeness
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Colimits.Quotient.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Projective OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Sqrt Complex.
From Quince.Algebra Require Import Module Biproduct.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric MetricLimit
  CompleteMetric InnerNorm Hilbert.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  AlmostEverywhere LpIntegrable LpSpace L2Inner LpModule LpSpaceComplete L2Hilbert.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section L2Complex.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** * 1. The pairs and their operations *)

  Definition L2C : Type := prod (Lp mu 2) (Lp mu 2).

  Definition l2c_of (g : X -> C) (r : IsLp mu 2 (fun x => Re (g x)))
    (i : IsLp mu 2 (fun x => Im (g x))) : L2C
    := (lp_class mu 2 (Build_LpFun mu 2 _ r), lp_class mu 2 (Build_LpFun mu 2 _ i)).

  Global Instance plus_l2c : Plus L2C := fun u v => (fst u + fst v, snd u + snd v).
  Global Instance zero_l2c : Zero L2C := (0, 0).
  Global Instance neg_l2c : Neg L2C := fun u => (- fst u, - snd u).
  Global Instance scalar_l2c : Scalar R L2C := fun c u => (scalar c (fst u), scalar c (snd u)).

  Global Instance isleftmodule_l2c : IsLeftModule R L2C.
  Proof.
    pose proof (isleftmodule_l2 mu) as m.
    split.
    - exact (isabgroup_biprod (opA := plus) (eA := zero) (invA := neg) (opB := plus) (eB := zero)
               (invB := neg)).
    - intros r s u. exact (path_prod' (scalar_plus_l r s _) (scalar_plus_l r s _)).
    - intros r u v. exact (path_prod' (scalar_plus_r r _ _) (scalar_plus_r r _ _)).
    - intros r s u. exact (path_prod' (scalar_mult r s _) (scalar_mult r s _)).
    - intros u. exact (path_prod' (scalar_one _) (scalar_one _) @ eta_prod u).
  Qed.

  (** * 2. The inner product *)

  Definition l2c_inner (u v : L2C) : R
    := l2_qinner mu (fst u) (fst v) + l2_qinner mu (snd u) (snd v).

  Global Instance isinnerproduct_l2c : IsInnerProduct L2C l2c_inner.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    split.
    - exact _.
    - intros u v. unfold l2c_inner.
      rewrite (inner_sym (l2_qinner mu) (fst u)), (inner_sym (l2_qinner mu) (snd u)). reflexivity.
    - intros u v w. unfold l2c_inner. cbn.
      rewrite (inner_plus_l (l2_qinner mu) (fst u)), (inner_plus_l (l2_qinner mu) (snd u)).
      ring_paths.
    - intros r u v. unfold l2c_inner. cbn.
      rewrite (inner_scalar_l (l2_qinner mu) r (fst u)), (inner_scalar_l (l2_qinner mu) r (snd u)).
      ring_paths.
    - intros u.
      pose proof (inner_self_nonneg (l2_qinner mu) (fst u)) as a.
      pose proof (inner_self_nonneg (l2_qinner mu) (snd u)) as b.
      unfold l2c_inner. linarith.
    - intros u z. unfold l2c_inner in z.
      pose proof (inner_self_nonneg (l2_qinner mu) (fst u)) as a.
      pose proof (inner_self_nonneg (l2_qinner mu) (snd u)) as b.
      assert (a0 : l2_qinner mu (fst u) (fst u) = 0) by (apply Rle_antisym; linarith).
      assert (b0 : l2_qinner mu (snd u) (snd u) = 0) by (apply Rle_antisym; linarith).
      exact ((eta_prod u)^ @ path_prod' (inner_self_zero (l2_qinner mu) _ a0)
                               (inner_self_zero (l2_qinner mu) _ b0)).
  Qed.

  (** * 3. Completeness *)

  Local Notation d1 := (inner_dist (l2_qinner mu)).
  Local Notation d2 := (inner_dist l2c_inner).

  Local Lemma dist_part_le (a b r : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : r = sqrt (a + b))
    : sqrt a ≤ r.
  Proof.
    rewrite e. refine (sqrt_le_mono _ _ ha _). linarith.
  Qed.

  Lemma dist_fst_le (u v : L2C) : d1 (fst u) (fst v) ≤ d2 u v.
  Proof.
    refine (dist_part_le (l2_qinner mu (fst u - fst v) (fst u - fst v))
              (l2_qinner mu (snd u - snd v) (snd u - snd v)) _
              (inner_self_nonneg (l2_qinner mu) _) (inner_self_nonneg (l2_qinner mu) _) idpath).
  Qed.

  Lemma dist_snd_le (u v : L2C) : d1 (snd u) (snd v) ≤ d2 u v.
  Proof.
    refine (dist_part_le (l2_qinner mu (snd u - snd v) (snd u - snd v))
              (l2_qinner mu (fst u - fst v) (fst u - fst v)) _
              (inner_self_nonneg (l2_qinner mu) _) (inner_self_nonneg (l2_qinner mu) _) _).
    exact (ap sqrt (Rplus_comm _ _)).
  Qed.

  Lemma dist_le_parts (u v : L2C) : d2 u v ≤ d1 (fst u) (fst v) + d1 (snd u) (snd v).
  Proof.
    pose proof (inner_norm_nonneg (l2_qinner mu) (fst u - fst v)) as r0.
    pose proof (inner_norm_nonneg (l2_qinner mu) (snd u - snd v)) as s0.
    pose proof (inner_norm_square (l2_qinner mu) (fst u - fst v)) as r2.
    pose proof (inner_norm_square (l2_qinner mu) (snd u - snd v)) as s2.
    pose proof (inner_norm_square l2c_inner (u - v)) as a2.
    change (d1 (fst u) (fst v)) with (inner_norm (l2_qinner mu) (fst u - fst v)).
    change (d1 (snd u) (snd v)) with (inner_norm (l2_qinner mu) (snd u - snd v)).
    change (d2 u v) with (inner_norm l2c_inner (u - v)).
    apply le_of_square_le; [linarith |].
    rewrite a2. change (l2c_inner (u - v) (u - v))
      with (l2_qinner mu (fst u - fst v) (fst u - fst v)
            + l2_qinner mu (snd u - snd v) (snd u - snd v)).
    rewrite <- r2, <- s2.
    pose proof (Rmult_le_pos _ _ r0 s0) as q.
    assert (e : (inner_norm (l2_qinner mu) (fst u - fst v)
                 + inner_norm (l2_qinner mu) (snd u - snd v))
                * (inner_norm (l2_qinner mu) (fst u - fst v)
                   + inner_norm (l2_qinner mu) (snd u - snd v))
                = inner_norm (l2_qinner mu) (fst u - fst v)
                  * inner_norm (l2_qinner mu) (fst u - fst v)
                  + inner_norm (l2_qinner mu) (snd u - snd v)
                    * inner_norm (l2_qinner mu) (snd u - snd v)
                  + 2 * (inner_norm (l2_qinner mu) (fst u - fst v)
                         * inner_norm (l2_qinner mu) (snd u - snd v))) by ring_paths.
    rewrite e. linarith.
  Qed.

  Theorem ishilbert_l2c `{HasTrChoice 0 nat} : IsHilbert L2C l2c_inner.
  Proof.
    pose proof (ishilbert_l2 mu) as hl.
    split; [exact _ |].
    intros u c.
    assert (c1 : IsCauchy d1 (fun n => fst (u n))).
    { intros e p. pose proof (c e p) as k. strip_truncations. destruct k as [N k].
      exact (tr (N; fun m n hm hn => Rle_lt_trans _ _ _ (dist_fst_le _ _) (k m n hm hn))). }
    assert (c2 : IsCauchy d1 (fun n => snd (u n))).
    { intros e p. pose proof (c e p) as k. strip_truncations. destruct k as [N k].
      exact (tr (N; fun m n hm hn => Rle_lt_trans _ _ _ (dist_snd_le _ _) (k m n hm hn))). }
    pose proof (complete d1 _ c1) as l1.
    pose proof (complete d1 _ c2) as l2.
    strip_truncations. destruct l1 as [x l1], l2 as [y l2].
    refine (tr ((x, y); snd (is_lim_sequence_metric_iff d2 u (x, y)) (fun e p => _))).
    pose proof (fst (is_lim_sequence_metric_iff d1 _ x) l1 (e / 2) (Rhalf_pos e p)) as a.
    pose proof (fst (is_lim_sequence_metric_iff d1 _ y) l2 (e / 2) (Rhalf_pos e p)) as b.
    strip_truncations. destruct a as [N a], b as [M b].
    refine (tr (nat_max N M; fun n hn => _)).
    pose proof (a n (leq_trans (leq_nat_max_l N M) hn)) as an.
    pose proof (b n (leq_trans (leq_nat_max_r N M) hn)) as bn.
    refine (Rle_lt_trans _ _ _ (dist_le_parts (x, y) (u n)) _).
    rewrite <- (Rhalf_sum e). exact (Rplus_lt_compat _ _ _ _ an bn).
  Qed.

  (** * 4. Examples *)

  Example l2c_inner_at (u v : L2C)
    : l2c_inner u v = l2_qinner mu (fst u) (fst v) + l2_qinner mu (snd u) (snd v)
    := idpath.

  Example l2c_of_at (g : X -> C) (r : IsLp mu 2 (fun x => Re (g x)))
    (i : IsLp mu 2 (fun x => Im (g x)))
    : fst (l2c_of g r i) = lp_class mu 2 (Build_LpFun mu 2 _ r)
    := idpath.

End L2Complex.
