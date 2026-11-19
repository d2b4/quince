(** Log-odds and probability in logistic regression.
    If l = ln(p / (1 - p)) then p = exp l / (1 + exp l).
    StatProofBook P72 (logreg-lonp), whose theorem is
    Pr(y_i = 1) = 1 / (1 + b^(-(x_i beta + eps_i))) for a logistic
    regression model with log-odds in base b. This file proves that
    proof's step p = b^l / (1 + b^l), at base e, for one number p with
    l = ln(p / (1 - p)) in place of the model.

    Source: StatProofBook P72 (logreg-lonp), "Log-odds and probability in logistic regression", Joram Soch, 2020-03-03,
    https://statproofbook.github.io/P/logreg-lonp.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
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

(** The log-odds (logit) of a probability. *)
Definition log_odds (p : R) : R := ln (p / (1 - p)).

Example log_odds_unfold (p : R) : log_odds p = ln (p / (1 - p)) := idpath.

(** For 0 < p < 1 the probability is recovered from its log-odds. *)
Theorem logreg_lonp : forall p : R,
  0 < p -> p < 1 ->
  p = exp (log_odds p) / (1 + exp (log_odds p)).
Proof.
  intros p Hp0 Hp1.
  pose proof (Rlt_minus_pos p 1 Hp1) as H1p.
  pose proof (Rdiv_pos p (1 - p) Hp0 H1p) as Hq.
  pose proof (Rplus_lt_0_compat _ _ Rlt_0_1 Hq) as Hden.
  assert (Hone : 0 < 1 - p + p). { refine (Rlt_rewrite_r _ Rlt_0_1). cring_paths. }
  unfold log_odds. rewrite (exp_ln _ Hq). cfield_lra.
Qed.

End Classical.
