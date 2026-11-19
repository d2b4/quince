(** Relationship between the F-statistic and the maximum log-likelihood.
    F = (exp(ΔMLL)^(2/n) - 1) * (n - p) / (p - p0), where ΔMLL =
    MLL(m₁) - MLL(m₀) is the difference of the maximum log-likelihoods
    of the full model [m₁], with residual sum of squares [RSS], and the
    reduced model [m₀], with [RSS0], each taken through its residual sum
    of squares ([mll_rss] of StatsBook/RsqMll, StatProofBook P/mlr-mll,
    whose derivation from the likelihood is not proved here). The
    proof's step exp(ΔMLL)^(2/n) = RSS0 / RSS is RsqMll's
    [rpower_exp_dmll]; F is written out as
    ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p)).
    StatProofBook P443 (fstat-mll).

    Source: StatProofBook P443 (fstat-mll), "Relationship between F-statistic and maximum log-likelihood", Joram Soch, 2024-03-28,
    https://statproofbook.github.io/P/fstat-mll.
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

Theorem fstat_mll (RSS RSS0 n p p0 : R) :
  0 < n -> 0 < RSS -> 0 < RSS0 -> 0 < n - p -> 0 < p - p0 ->
  (Rpower (exp (mll_rss n RSS - mll_rss n RSS0)) (2 / n) - 1) * ((n - p) / (p - p0)) =
    ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p)).
Proof.
  intros hn hR hR0 H1 H2. rewrite (rpower_exp_dmll n RSS RSS0 hn hR hR0). cfield_lra.
Qed.

End Classical.
