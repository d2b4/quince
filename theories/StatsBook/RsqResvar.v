(** Expression of R² in terms of residual variances.
    StatProofBook P440 (rsq-resvar), whose theorem is
    R² = 1 - (n-p)·σ̂² / ((n-1)·s²) for a linear regression model. This
    file models no regression: RSS and TSS are real numbers, the page's
    definitions σ̂² = RSS/(n-p) and s² = TSS/(n-1) are hypotheses, and
    R² is [rsq], 1 - RSS/TSS.

    Source: StatProofBook P440 (rsq-resvar), "Expression of R² in terms
    of residual variances", Joram Soch, 2024-03-08,
    https://statproofbook.github.io/P/rsq-resvar.
    Layer: StatsBook.
    Provenance: StatProofBook; module P440 (rsq-resvar); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 25 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's algebra); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibRatios.
Local Open Scope hierarchy_scope.

(** R² from unbiased variance estimates *)
Definition rsq_resvar `{lem : ExcludedMiddle} `{ua : Univalence} (n p sigma2_hat s2 : R) : R :=
  1 - (n - p) * sigma2_hat / ((n - 1) * s2).

Theorem rsq_resvar_eq `{lem : ExcludedMiddle} `{ua : Univalence}
  : forall TSS RSS n p sigma2_hat s2 : R,
  0 < TSS -> 0 < n - p -> 0 < n - 1 -> 0 < s2 ->
  sigma2_hat = RSS / (n - p) ->
  s2 = TSS / (n - 1) ->
  rsq_resvar n p sigma2_hat s2 = rsq TSS RSS.
Proof.
  intros. unfold rsq_resvar, rsq. rewrite X3, X4. cfield_lra.
Qed.
