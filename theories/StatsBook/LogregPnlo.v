(** The two forms of the logistic function.
    The sigmoid 1 / (1 + exp(-l)) equals exp l / (1 + exp l).
    This is the last step of the proof of StatProofBook P72
    (logreg-lonp), p = b^l / (1 + b^l) = 1 / (1 + b^(-l)), at base e.
    The file was first cited to P105 (logreg-pnlo), "Probability and
    log-odds in logistic regression", whose name it keeps; P105's
    theorem, the log-odds as the logarithm of a ratio of likelihood
    times prior, is not proved here.

    Source: StatProofBook P72 (logreg-lonp), "Log-odds and probability in logistic regression", Joram Soch, 2020-03-03,
    https://statproofbook.github.io/P/logreg-lonp.
    Layer: StatsBook.
    Provenance: StatProofBook; module P72 (logreg-lonp), its last step; commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 19 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the cited theorem's proof);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** The two common forms of the logistic function agree. *)
Theorem logreg_pnlo `{lem : ExcludedMiddle} `{ua : Univalence} : forall l : R,
  1 / (1 + exp (- l)) = exp l / (1 + exp l).
Proof.
  intros l.
  pose proof (exp_pos l) as Hel.
  pose proof (Rinv_pos _ Hel) as Hinv.
  pose proof (Rplus_lt_0_compat _ _ Rlt_0_1 Hinv) as Hd1.
  pose proof (Rplus_lt_0_compat _ _ Rlt_0_1 Hel) as Hd2.
  rewrite (exp_Ropp l). cfield_lra.
Qed.
