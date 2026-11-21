(** Log Bayes factor in terms of log model evidences.
    LBF_12 = LME(m1) - LME(m2), where LBF_12 = ln(m1 / m2) and
    LME(m) = ln m.
    StatProofBook P64 (lbf-lme).

    Source: StatProofBook P64 (lbf-lme), "Log Bayes factor in terms of log model evidences", Joram Soch, 2020-02-27,
    https://statproofbook.github.io/P/lbf-lme.
    Layer: StatsBook.
    Provenance: StatProofBook; module P64 (lbf-lme); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 22 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

Definition lme `{lem : ExcludedMiddle} `{ua : Univalence} (m : R) : R := ln m.

Definition lbf `{lem : ExcludedMiddle} `{ua : Univalence} (m1 m2 : R) : R := ln (m1 / m2).

Example lme_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (m : R) : lme m = ln m := idpath.
Example lbf_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (m1 m2 : R) : lbf m1 m2 = ln (m1 / m2) := idpath.

Theorem lbf_lme `{lem : ExcludedMiddle} `{ua : Univalence} : forall m1 m2 : R,
  0 < m1 -> 0 < m2 ->
  lbf m1 m2 = lme m1 - lme m2.
Proof.
  intros m1 m2 H1 H2. exact (ln_div m1 m2 H1 H2).
Qed.
