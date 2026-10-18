(** Entropy of the Bernoulli distribution:
    H(X) = - (p ln p + (1 - p) ln (1 - p)).
    StatProofBook P334 (bern-ent).

    Source: StatProofBook P334 (bern-ent), "Entropy of the Bernoulli distribution", Joram Soch, 2022-09-02,
    https://statproofbook.github.io/P/bern-ent.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring; Analysis/Ln; StatsBook/StatsLibBern.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
From Quince.Analysis Require Import Exp Ln.
From Quince.StatsBook Require Import StatsLibBern.
Local Open Scope hierarchy_scope.

Theorem bern_ent (p : R) : H_bern p = - (p * ln p + (1 - p) * ln (1 - p)).
Proof. unfold H_bern. rewrite bern_pmf_0, bern_pmf_1. ring_paths. Qed.
