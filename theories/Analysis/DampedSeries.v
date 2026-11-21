(** Damped series tend to zero. Let [Σ m n] converge. A series [Σ c n] whose terms are
    at most [m n], and at most [m n · w n · t], has sum below any [ε > 0] once [t ≥ 0]
    is small enough, by a [δ] that depends on [m], [w] and [ε] only: past an index [N]
    the tail of [Σ m] is below [ε/2], and the first [N + 1] terms of [Σ c] add to at
    most [t Σ_{n≤N} m n w n]. The terms [a n² (1 − exp (−ν² t))²] of the [L²]
    distance between the solution of the heat equation at time [t] and its data are of
    this kind, with [m n = a n²] and [w n = ν²], since [0 ≤ 1 − exp (−s) ≤ min (1, s)]
    for [s ≥ 0]. It is the case of Tannery's theorem in which each term tends to
    [0] at a linear rate.

    Original.

    Contents:
    1. Damped series

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
Local Open Scope hierarchy_scope.

(** * 1. Damped series *)

Theorem damped_series_small `{lem : ExcludedMiddle} `{ua : Univalence}
    (m w : nat -> R) (s : R) (hm : infinite_sum m s) (eps : R) (he : 0 < eps)
  : merely {d : R & ((0 < d) * forall (t : R) (c : nat -> R) (l : R), 0 ≤ t -> t < d
      -> (forall n, c n ≤ m n) -> (forall n, c n ≤ m n * w n * t) -> infinite_sum c l
      -> l < eps)%type}.
Proof.
  pose proof Rlt_0_2 as h2.
  assert (he2 : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ h2)).
  pose proof (hm _ he2) as hN. strip_truncations. destruct hN as [N hN].
  set (K := sum_range (fun n => m n * w n) (S N)).
  assert (hK : 0 < 2 * (Rabs K + 1)) by (pose proof (Rabs_pos K); pose proof Rlt_0_1; linarith).
  pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ hK)) as hd0.
  assert (hd : Rabs K * (eps / (2 * (Rabs K + 1))) < eps / 2).
  { assert (e : eps / 2 - Rabs K * (eps / (2 * (Rabs K + 1))) = eps / (2 * (Rabs K + 1))).
    { cfield_paths. repeat split; apply Rlt_neq;
        first [assumption | pose proof (Rabs_pos K); pose proof Rlt_0_1; linarith]. }
    linarith. }
  refine (tr (eps / (2 * (Rabs K + 1)); (hd0, fun t c l ht0 htd hc1 hc2 hl => _))).
  (* the tail of [Σ c] past [N] is at most the tail of [Σ m], which is below [ε/2] *)
  pose proof (infinite_sum_le _ _ _ _ (fun k => hc1 (k + S N)%nat)
                (infinite_sum_tail c l hl (S N)) (infinite_sum_tail m s hm (S N))) as tl.
  pose proof (fst (Rdist_lt_bounds _ _ _ (hN N (leq_refl _)))) as q.
  change (s - eps / 2 < sum_range m (S N)) in q.
  (* the first [N + 1] terms add to at most [t K] *)
  assert (hc : sum_range c (S N) ≤ K * t).
  { refine (Rle_trans _ _ _ (sum_range_le c (fun n => m n * w n * t) (S N) (fun i _ => hc2 i)) _).
    unfold K. rewrite sum_range_mult_r. exact (Rle_refl _). }
  pose proof (Rmult_le_compat_r _ _ _ ht0 (Rle_abs K)).
  pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos K) (Rlt_le_incl _ _ htd)).
  linarith.
Qed.
