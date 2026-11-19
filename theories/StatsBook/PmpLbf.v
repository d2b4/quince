(** Posterior model probability in terms of log Bayes factor.
    With equal priors, p(m1|y) = exp(LBF) / (exp(LBF) + 1) where
    LBF = ln BF and BF = p(y|m1) / p(y|m2).
    StatProofBook P73 (pmp-lbf).

    Source: StatProofBook P73 (pmp-lbf), "Posterior model probability in terms of log Bayes factor", Joram Soch, 2020-03-03,
    https://statproofbook.github.io/P/pmp-lbf.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** With equal priors and p(m1|y) + p(m2|y) = 1, the posterior odds
    p(m1|y) / p(m2|y) = BF give p(m1|y) = BF / (BF + 1). The two-model
    case of `PmpBf.pmp_bf`, stated through the odds. *)
Theorem pmp_bf_equal_priors : forall P_m1 P_m2 BF : R,
  P_m1 + P_m2 = 1 ->
  P_m1 = BF * P_m2 ->
  0 < BF ->
  P_m1 = BF / (BF + 1).
Proof.
  intros P_m1 P_m2 BF Hsum Hodds Hbf.
  assert (Hpos : 0 < BF + 1) by exact (Rplus_lt_0_compat _ _ Hbf Rlt_0_1).
  assert (Hmul : P_m1 * (BF + 1) = BF).
  { refine (ap (fun w => w * (BF + one)) Hodds
            @ _
            @ ap (fun w => BF * (w + P_m2)) Hodds^
            @ ap (fun w => BF * w) Hsum
            @ _); cring_paths. }
  refine (_ @ ap (fun w => w / (BF + one)) Hmul). cfield_lra.
Qed.

(** In terms of the log Bayes factor: BF = exp LBF. *)
Theorem pmp_lbf : forall P_m1 P_m2 LBF : R,
  P_m1 + P_m2 = 1 ->
  P_m1 = exp LBF * P_m2 ->
  P_m1 = exp LBF / (exp LBF + 1).
Proof.
  intros P_m1 P_m2 LBF Hsum Hodds.
  exact (pmp_bf_equal_priors P_m1 P_m2 (exp LBF) Hsum Hodds (exp_pos LBF)).
Qed.

End Classical.
