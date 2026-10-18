(** Mean of the Bernoulli distribution: E[X] = 0 (1 - p) + 1 p = p.
    StatProofBook P22 (bern-mean).

    Source: StatProofBook P22 (bern-mean), "Mean of the Bernoulli distribution", Joram Soch, 2020-01-16,
    https://statproofbook.github.io/P/bern-mean.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring, Order; StatsBook/StatsLibBern.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibBern.
Local Open Scope hierarchy_scope.

Theorem bern_mean (p : R) : E_bern p = p.
Proof. unfold E_bern. ring_paths. Qed.
