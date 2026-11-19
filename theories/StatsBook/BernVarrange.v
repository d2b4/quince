(** Range of the variance of the Bernoulli distribution.
    StatProofBook P303 (bern-varrange).
    Shows that the variance p(1-p) ([BernVar]) lies between 0 and 1/4 for p in [0,1].

    Source: StatProofBook P303 (bern-varrange), "Range of the variance of
    the Bernoulli distribution", Joram Soch, 2022-01-27,
    https://statproofbook.github.io/P/bern-varrange.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedRing OrderedSquares CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.StatsBook Require Import StatsLibBern BernVar.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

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
    { cfield_paths.
      repeat split; apply Rlt_neq;
        first [exact Rlt_0_2
              | exact (Rplus_lt_0_compat _ _ Rlt_0_1
                         (Rplus_lt_0_compat _ _ Rlt_0_1 Rlt_0_2))]. }
    refine (transport (fun w => w ≤ 1/4) H^ _).
    apply (Rminus_le_self (1/4) ((p - 1/2) * (p - 1/2)) (Rle_0_sqr (p - 1/2))).
Qed.

End Classical.
