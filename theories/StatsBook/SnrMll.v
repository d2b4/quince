(** Relationship between the signal-to-noise ratio and the maximum
    log-likelihood. SNR = exp(ΔMLL)^(2/n) - 1, from SNR = R^2 / (1 - R^2)
    and R^2 = 1 - exp(ΔMLL)^(-2/n) (StatsBook/RsqMll), where ΔMLL =
    MLL(m₁) - MLL(m₀) for the regression [m₁], with residual sum of
    squares [RSS], and the model [m₀] with only a constant regressor,
    whose residual sum of squares is [TSS], each taken through its
    residual sum of squares ([mll_rss] of RsqMll, StatProofBook
    P/mlr-mll, whose derivation from the likelihood is not proved here).
    R^2 / (1 - R^2) is written ESS / RSS, with TSS = ESS + RSS, so that
    R^2 = 1 - RSS / TSS = ESS / TSS. The theorem's condition, that the
    predicted signal mean is the actual one, is what gives SNR =
    R^2 / (1 - R^2) (StatProofBook P/snr-rsq); it is not stated here. The
    step exp(ΔMLL)^(2/n) = TSS / RSS is RsqMll's
    [rpower_exp_dmll].
    StatProofBook P444 (snr-mll).

    Source: StatProofBook P444 (snr-mll), "Relationship between signal-to-noise ratio and maximum log-likelihood", Joram Soch, 2024-03-28,
    https://statproofbook.github.io/P/snr-mll.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Rpower.
From Quince.StatsBook Require Import RsqMll.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem snr_mll (n ESS RSS TSS : R) :
  TSS = ESS + RSS -> 0 < n -> 0 < RSS -> 0 < TSS ->
  ESS / RSS = Rpower (exp (mll_rss n RSS - mll_rss n TSS)) (2 / n) - 1.
Proof.
  intros HT hn hR hT. rewrite (rpower_exp_dmll n RSS TSS hn hR hT). destruct HT^. cfield_lra.
Qed.

End Classical.
