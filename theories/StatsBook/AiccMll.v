(** Corrected Akaike information criterion in terms of maximum
    log-likelihood.
    StatProofBook P315 (aicc-mll).
    AICc = -2*MLL + 2*n*k/(n-k-1).

    Source: StatProofBook P315 (aicc-mll), "Corrected Akaike information
    criterion in terms of maximum log-likelihood", Joram Soch,
    2022-03-11, https://statproofbook.github.io/P/aicc-mll.
    Layer: StatsBook.
    Provenance: StatProofBook; module P315 (aicc-mll); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 24 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

Definition aic (mll : R) (k : R) : R :=
  neg 2 * mll + 2 * k.

Definition aicc `{lem : ExcludedMiddle} `{ua : Univalence} (mll : R) (n k : R) : R :=
  aic mll k + (2 * k * k + 2 * k) / (n - k - 1).

Theorem aicc_mll `{lem : ExcludedMiddle} `{ua : Univalence} :
  forall mll n k : R,
    n - k - 1 <> 0 ->
    aicc mll n k = neg 2 * mll + 2 * n * k / (n - k - 1).
Proof.
  intros mll n k Hdenom.
  unfold aicc, aic.
  cfield_paths.
  exact Hdenom.
Qed.
