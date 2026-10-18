(** Probability mass function of the Bernoulli distribution:
    f(x | p) = p^x (1 - p)^(1 - x) on {0, 1}, which sums to one.
    StatProofBook P96 (bern-pmf).

    Source: StatProofBook P96 (bern-pmf), "Probability mass function of the Bernoulli distribution", Joram Soch, 2020-05-11,
    https://statproofbook.github.io/P/bern-pmf.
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

Theorem bern_pmf_sum (p : R) : bern_pmf p 0%nat + bern_pmf p 1%nat = 1.
Proof. rewrite bern_pmf_0, bern_pmf_1. ring_paths. Qed.
