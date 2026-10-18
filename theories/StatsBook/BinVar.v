(** Variance of the binomial distribution: Var(X) = n p (1 - p), from
    E[X (X - 1)] = n (n - 1) p^2 and E[X] = n p.
    StatProofBook P302 (bin-var).

    Source: StatProofBook P302 (bin-var), "Variance of the binomial distribution", Joram Soch, 2022-01-20,
    https://statproofbook.github.io/P/bin-var.
    Layer: StatsBook.
    Dependencies: Reals/Axioms; StatsBook/StatsLibPMF, StatsLibBin.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.StatsBook Require Import StatsLibPMF StatsLibBin.
Local Open Scope hierarchy_scope.

Theorem bin_var_np1p (n : nat) (p : R) : Var_disc (bin_pmf n p) n = INR n * p * (1 - p).
Proof. exact (bin_var n p). Qed.
