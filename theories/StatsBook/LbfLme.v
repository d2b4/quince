(** Log Bayes factor in terms of log model evidences.
    LBF_12 = LME(m1) - LME(m2), where LBF_12 = ln(m1 / m2) and
    LME(m) = ln m.
    StatProofBook P64 (lbf-lme).

    Source: StatProofBook P64 (lbf-lme), "Log Bayes factor in terms of log model evidences", Joram Soch, 2020-02-27,
    https://statproofbook.github.io/P/lbf-lme.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Definition lme (m : R) : R := ln m.

Definition lbf (m1 m2 : R) : R := ln (m1 / m2).

Example lme_unfold (m : R) : lme m = ln m := idpath.
Example lbf_unfold (m1 m2 : R) : lbf m1 m2 = ln (m1 / m2) := idpath.

Theorem lbf_lme : forall m1 m2 : R,
  0 < m1 -> 0 < m2 ->
  lbf m1 m2 = lme m1 - lme m2.
Proof.
  intros m1 m2 H1 H2. exact (ln_div m1 m2 H1 H2).
Qed.

End Classical.
