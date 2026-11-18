(** The partial sums of [Σ_{k ≥ 1} k^(-s)] are bounded for real
    [s > 1]: at most [1 + 1/(s - 1)] ([p_series_le]). The bound
    telescopes [(k+1)^(-s) ≤ (k^(1-s) - (k+1)^(1-s)) / (s - 1)]
    ([rpower_step_le]): with [q = s - 1] and [x = ln k],
    [y = ln (k + 1)], [k^(-q) = (k+1)^(-q) e^(q (y - x))] and
    [e^(q (y - x)) ≥ 1 + q (y - x) ≥ 1 + q/(k + 1)], the last from
    [ln (k + 1) - ln k ≥ 1/(k + 1)] (Analysis HarmonicSeries). The
    exponent is real, through [Rpower]; [InverseSquares] is the case
    [s = 2] as a limit.

    Original.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower HarmonicSeries.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** [(n+2)^(-s) ≤ ((n+1)^(1-s) - (n+2)^(1-s)) / (s - 1)]. *)
Lemma rpower_step_le (s : R) (hs : 1 < s) (n : nat)
  : Rpower (INR (S (S n))) (- s)
    ≤ / (s - 1) * (Rpower (INR (S n)) (1 - s) - Rpower (INR (S (S n))) (1 - s)).
Proof.
  pose proof (ln_succ_lower n) as hl.
  set (x := ln (INR (S n))) in *. set (y := ln (INR (S (S n)))) in *.
  unfold Rpower. fold x y.
  assert (q0 : 0 < s - 1) by linarith.
  pose proof (exp_ineq1_le ((s - 1) * (y - x))) as k.
  assert (e1 : exp ((1 - s) * x) = exp ((1 - s) * y) * exp ((s - 1) * (y - x)))
    by (rewrite <- exp_plus; apply ap; cring_paths).
  assert (e2 : exp (- s * y) = exp ((1 - s) * y) * exp (- y))
    by (rewrite <- exp_plus; apply ap; cring_paths).
  rewrite e1, e2, exp_Ropp, exp_ln; [|exact (INR_S_pos _)].
  fold y.
  set (P := exp ((1 - s) * y)). set (E := exp ((s - 1) * (y - x))).
  pose proof (exp_pos ((1 - s) * y)) as P0. change (0 < P) in P0.
  assert (k2 : / INR (S (S n)) ≤ / (s - 1) * (E - 1)).
  { change (1 + (s - 1) * (y - x) ≤ E) in k.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ q0) hl) as m1.
    assert (m2 : (s - 1) * / INR (S (S n)) ≤ E - 1) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ q0)) m2) as m.
    assert (e : / (s - 1) * ((s - 1) * / INR (S (S n))) = / INR (S (S n)))
      by (cfield_paths; split; [exact (Rlt_neq _ q0) | exact (Rlt_neq _ (INR_S_pos _))]).
    rewrite e in m. exact m. }
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ P0) k2) as m.
  assert (e : / (s - 1) * (P * E - P) = P * (/ (s - 1) * (E - 1))) by cring_paths.
  rewrite e. exact m.
Qed.

(** [Σ_{k=1}^{n+1} k^(-s) ≤ 1 + (1 - (n+1)^(1-s)) / (s - 1)]. *)
Lemma p_series_tail_le (s : R) (hs : 1 < s) (n : nat)
  : sum_range (fun k => Rpower (INR (S k)) (- s)) (S n)
    ≤ 1 + / (s - 1) * (1 - Rpower (INR (S n)) (1 - s)).
Proof.
  induction n as [|n IH].
  - change (0 + Rpower (INR 1) (- s) ≤ 1 + / (s - 1) * (1 - Rpower (INR 1) (1 - s))).
    assert (i1 : INR 1 = 1) by (change (1 + 0 = (1 : R)); cring_paths).
    rewrite i1, !Rpower_base_1. assert (e : 1 - 1 = (0 : R)) by cring_paths. rewrite e.
    assert (e' : 0 + 1 = 1 + / (s - 1) * 0) by cring_paths. rewrite e'. exact (Rle_refl _).
  - rewrite sum_range_succ.
    pose proof (rpower_step_le s hs n). linarith.
Qed.

Example p_series_two_terms (s : R)
  : sum_range (fun k => Rpower (INR (S k)) (- s)) 2
    = 0 + Rpower (INR 1) (- s) + Rpower (INR 2) (- s)
  := idpath.

(** [Σ_{k=1}^{n} k^(-s) ≤ 1 + 1/(s - 1)] for [s > 1]. *)
Theorem p_series_le (s : R) (hs : 1 < s) (n : nat)
  : sum_range (fun k => Rpower (INR (S k)) (- s)) n ≤ 1 + / (s - 1).
Proof.
  assert (q : 0 < / (s - 1)) by (apply Rinv_pos; linarith).
  destruct n as [|n].
  - change (0 ≤ 1 + / (s - 1)). pose proof Rlt_0_1. linarith.
  - pose proof (p_series_tail_le s hs n) as k.
    pose proof (Rmult_lt_0_compat _ _ q (Rpower_pos (INR (S n)) (1 - s))).
    assert (e : / (s - 1) * (1 - Rpower (INR (S n)) (1 - s))
                = / (s - 1) - / (s - 1) * Rpower (INR (S n)) (1 - s)) by cring_paths.
    rewrite e in k. linarith.
Qed.

End Classical.
