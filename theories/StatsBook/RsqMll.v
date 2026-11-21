(** Relationship between R^2 and the maximum log-likelihood.
    R^2 = 1 - exp(ΔMLL)^(-2/n), where ΔMLL = MLL(m₁) - MLL(m₀) is the
    difference of the maximum log-likelihoods of a linear regression
    [m₁] and of the model [m₀] with only a constant regressor, whose
    residual sum of squares is the total sum of squares [TSS].
    The maximum log-likelihood of a linear regression is taken in its
    form through the residual sum of squares,
    [MLL = -(n/2) log(RSS/n) - (n/2) (1 + log 2π)] ([mll_rss],
    StatProofBook P/mlr-mll, (v1), which rsq-mll's proof derives in the
    form [-(n/2) log RSS - (n/2) log(2π/n) - n/2]); that derivation, the
    maximum of the likelihood, is not proved here. From it the proof's
    step [exp(ΔMLL)^(-2/n) = RSS/TSS] is proved ([rpower_exp_dmll_neg]),
    with the real power [Rpower] of Analysis/Rpower, and with [2/n] in
    place of [-2/n] ([rpower_exp_dmll]) for StatsBook/FstatMll and
    SnrMll. [R^2] is [1 - RSS/TSS], written out.
    StatProofBook P14 (rsq-mll).

    Source: StatProofBook P14 (rsq-mll), "Relationship between R² and maximum log-likelihood", Joram Soch, 2020-01-08,
    https://statproofbook.github.io/P/rsq-mll; and P/mlr-mll for the
    maximum log-likelihood through RSS.
    Layer: StatsBook.
    Provenance: StatProofBook; module P14 (rsq-mll); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 16 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln Rpower Pi.
Local Open Scope hierarchy_scope.

(** The maximum log-likelihood of a linear regression with [n]
    observations and residual sum of squares [RSS]. *)
Definition mll_rss `{lem : ExcludedMiddle} `{ua : Univalence} (n RSS : R) : R
  := - (n / 2) * ln (RSS / n) - (n / 2) * (1 + ln (2 * pi)).

Example mll_rss_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (n RSS : R)
  : mll_rss n RSS = - (n / 2) * ln (RSS / n) - (n / 2) * (1 + ln (2 * pi))
  := idpath.

(** [2/n] times a difference of maximum log-likelihoods. *)
Lemma dmll_scaled `{lem : ExcludedMiddle} `{ua : Univalence}
  (n a b : R) : 0 < n -> 0 < a -> 0 < b ->
  (2 / n) * (mll_rss n a - mll_rss n b) = ln b - ln a.
Proof.
  intros hn ha hb. unfold mll_rss.
  rewrite (ln_div a n ha hn), (ln_div b n hb hn).
  pose proof Rlt_0_2 as h2. cfield_lra.
Qed.

(** [exp(ΔMLL)^(2/n) = RSS₀/RSS₁], for [ΔMLL = MLL(m₁) - MLL(m₀)]. *)
Lemma rpower_exp_dmll `{lem : ExcludedMiddle} `{ua : Univalence}
  (n a b : R) : 0 < n -> 0 < a -> 0 < b ->
  Rpower (exp (mll_rss n a - mll_rss n b)) (2 / n) = b / a.
Proof.
  intros hn ha hb. unfold Rpower. rewrite ln_exp, (dmll_scaled n a b hn ha hb).
  rewrite <- (ln_div b a hb ha). exact (exp_ln _ (Rdiv_pos b a hb ha)).
Qed.

(** [exp(ΔMLL)^(-2/n) = RSS₁/RSS₀]: the proof's step. *)
Lemma rpower_exp_dmll_neg `{lem : ExcludedMiddle} `{ua : Univalence}
  (n a b : R) : 0 < n -> 0 < a -> 0 < b ->
  Rpower (exp (mll_rss n a - mll_rss n b)) (- (2 / n)) = a / b.
Proof.
  intros hn ha hb. unfold Rpower. rewrite ln_exp.
  assert (e : - (2 / n) * (mll_rss n a - mll_rss n b)
              = 2 / n * (mll_rss n b - mll_rss n a)) by cring_paths.
  rewrite e, (dmll_scaled n b a hn hb ha), <- (ln_div a b ha hb).
  exact (exp_ln _ (Rdiv_pos a b ha hb)).
Qed.

Theorem rsq_mll `{lem : ExcludedMiddle} `{ua : Univalence}
  (n RSS TSS : R) : 0 < n -> 0 < RSS -> 0 < TSS ->
  1 - Rpower (exp (mll_rss n RSS - mll_rss n TSS)) (- (2 / n)) = 1 - RSS / TSS.
Proof.
  intros hn hR hT. rewrite (rpower_exp_dmll_neg n RSS TSS hn hR hT). reflexivity.
Qed.
