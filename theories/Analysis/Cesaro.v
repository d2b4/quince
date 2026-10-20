(** Cesàro means. If [uₙ → l] then the averages
    [(u₀ + ... + uₙ) / (n + 1)] tend to [l]: past an index [N] where
    [|uₖ - l| < ε/2], the average of [uₖ - l] is at most [A / (n + 1)]
    plus [ε/2], where [A] is the sum of the first [N] terms
    [|uₖ - l|], and [A / (n + 1) < ε/2] for large [n]. Used by the strong
    law of large numbers, whose truncated means converge.

    Original.

    Layer: Analysis.
    Dependencies: Analysis SquareSums, AbsoluteSeries, Sequences; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities, Abs, AbsTriangle, Archimedean,
    Dist; Hierarchy Operations, Notations, Orders, Monoid, Ring,
    OrderedRing, RangeSum; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Archimedean Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences SquareSums AbsoluteSeries.

Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** The average of the first [n + 1] terms. *)
Definition average (u : nat -> R) (n : nat) : R := sum_range u (S n) * / INR (S n).

Example average_const (c : R) : average (fun _ => c) 0 = (0 + c) * / INR 1 := idpath.

Lemma sum_range_minus_const (u : nat -> R) (l : R) (n : nat)
  : sum_range (fun k => u k - l) n = sum_range u n - INR n * l.
Proof.
  induction n as [| n IH].
  - change (@paths R 0 (0 - 0 * l)). ring_paths.
  - change (sum_range (fun k => u k - l) n + (u n - l) = sum_range u n + u n - (1 + INR n) * l).
    rewrite IH. ring_paths.
Qed.

Theorem cesaro (u : nat -> R) (l : R) (h : Un_cv u l) : Un_cv (average u) l.
Proof.
  intros eps pe.
  assert (two : 0 < 2) by (pose proof Rlt_0_1; linarith).
  assert (e2 : 0 < eps * / 2) by exact (Rmult_lt_0_compat _ _ pe (Rinv_pos _ two)).
  pose proof (h _ e2) as w. strip_truncations. destruct w as [N hN].
  (* [A] is the sum of the first [N] terms [|uₖ - l|] *)
  set (A := sum_range (fun k => Rabs (u k - l)) N).
  assert (pA : 0 ≤ A) by exact (sum_range_le_leq _ (fun i => Rabs_pos _) 0 N (leq_zero_l _)).
  assert (pA1 : 0 < A + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (archimedes_inv _ (Rmult_lt_0_compat _ _ e2 (Rinv_pos _ pA1))) as w.
  strip_truncations. destruct w as [M hM].
  apply tr. exists (N + M)%nat. intros n hn.
  pose proof (INR_S_pos n) as pn.
  assert (eq : average u n - l = sum_range (fun k => u k - l) (S n) * / INR (S n)).
  { unfold average. rewrite sum_range_minus_const. field_paths. exact (Rlt_Req_neq' _ pn). }
  unfold Rdist. rewrite eq, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ pn))).
  assert (hNn : (N <= S n)%nat)
    by exact (leq_trans (leq_add_r N M) (leq_trans hn (leq_succ_r (leq_refl n)))).
  set (d := (S n - N)%nat).
  assert (ed : S n = (N + d)%nat) by exact (nat_add_sub_r_cancel hNn)^.
  assert (rd : INR d ≤ INR (S n))
    by (rewrite ed, INR_add_nat; pose proof (INR_nonneg N); linarith).
  set (q := / INR (S n)). rewrite ed. rewrite sum_range_split.
  set (e' := eps * / 2) in *.
  (* the terms past [N] contribute at most [d e'] *)
  assert (b2 : Rabs (sum_range (fun i => u (N + i)%nat - l) d) ≤ INR d * e').
  { refine (Rle_trans _ _ _ (Rabs_sum_range_le _ d) (sum_range_le_const _ e' _ d)).
    intro i. exact (Rlt_le_incl _ _ (hN _ (leq_add_r N i))). }
  assert (b1 : Rabs (sum_range (fun k => u k - l) N) ≤ A) by exact (Rabs_sum_range_le _ N).
  pose proof (Rabs_triang (sum_range (fun k => u k - l) N)
                (sum_range (fun i => u (N + i)%nat - l) d)) as tr3.
  set (X := Rabs (sum_range (fun k => u k - l) N + sum_range (fun i => u (N + i)%nat - l) d))
    in *.
  assert (pq : 0 < q) by exact (Rinv_pos _ pn).
  assert (f1 : X * q ≤ (A + INR d * e') * q)
    by (refine (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pq) _); linarith).
  assert (eqn : (A + INR d * e') * q = A * q + e' * (INR d * q)) by ring_paths.
  assert (f2 : INR d * q ≤ 1).
  { assert (one : INR (S n) * q = 1) by (unfold q; field_paths; exact (Rlt_Req_neq' _ pn)).
    rewrite <- one. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pq) rd). }
  assert (f3 : e' * (INR d * q) ≤ e' * 1)
    by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ e2) f2).
  (* [A q ≤ A e' / (A + 1) < e'] *)
  assert (qM : q ≤ / INR (S M)).
  { refine (Rinv_le_contravar _ _ (INR_S_pos M) (INR_le _ _ _)).
    exact (leq_succ (leq_trans (leq_add_r M N)
                       (transport (fun w => (w <= n)%nat) (nat_add_comm N M) hn))). }
  assert (f4 : A * q ≤ A * (e' * / (A + 1))).
  { refine (Rmult_le_compat_l _ _ _ pA _). exact (Rle_trans _ _ _ qM (Rlt_le_incl _ _ hM)). }
  assert (f5 : A * (e' * / (A + 1)) = e' - e' * / (A + 1))
    by (field_paths; exact (Rlt_Req_neq' _ pA1)).
  assert (f6 : 0 < e' * / (A + 1)) by exact (Rmult_lt_0_compat _ _ e2 (Rinv_pos _ pA1)).
  assert (ee : eps = e' + e') by (unfold e'; field_paths; exact (Rlt_Req_neq' _ two)).
  rewrite eqn in f1. rewrite f5 in f4.
  assert (z : e' * 1 = e') by ring_paths. rewrite z in f3.
  rewrite ee. linarith.
Qed.
