(** Range of the variance of the Bernoulli distribution.
    StatProofBook P303 (bern-varrange).
    Shows that the variance p(1-p) ([BernVar]) lies between 0 and 1/4 for p in [0,1].

    Source: StatProofBook P303 (bern-varrange), "Range of the variance of
    the Bernoulli distribution", Joram Soch, 2022-01-27,
    https://statproofbook.github.io/P/bern-varrange.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations, OrderedRing,
        OrderedSquares; Reals Axioms, Ring, Order, Inequalities;
        StatsBook StatsLibBern, BernVar; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedRing OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibBern BernVar.
Local Open Scope hierarchy_scope.

Theorem bern_var_range : forall p : R,
  (0 ≤ p) * (p ≤ 1) -> (0 ≤ Var_bern p) * (Var_bern p ≤ 1/4).
Proof.
  intros p [Hge0 Hle1].
  rewrite (bern_var p).
  split.
  - (* 0 ≤ p * (1 - p) *)
    apply (ordered_ring_mult_nonneg p (1 - p) Hge0 (sub_nonneg_of_le p 1 Hle1)).
  - (* p * (1 - p) ≤ 1/4 *)
    assert (H : p * (1 - p) = 1/4 - (p - 1/2) * (p - 1/2)).
    { field_paths.
      split.
      - apply (Rlt_Req_neq' 2 Rlt_0_2).
      - apply (Rlt_Req_neq' (2 * 2) (Rmult_lt_0_compat 2 2 Rlt_0_2 Rlt_0_2)). }
    refine (transport (fun w => w ≤ 1/4) H^ _).
    apply (Rminus_le_self (1/4) ((p - 1/2) * (p - 1/2)) (Rle_0_sqr (p - 1/2))).
Qed.
