(** Variance of the binomial distribution: Var(X) = n p (1 - p), from
    E[X (X - 1)] = n (n - 1) p^2 and E[X] = n p, with Var(X) the
    E[X^2] - E[X]^2 of the binomial mass function on {0, ..., n}
    ([StatsLibPMF]'s [Var_disc]). No random variable: P302 instead sums
    the variances of n Bernoulli trials.
    StatProofBook P302 (bin-var).

    Source: StatProofBook P302 (bin-var), "Variance of the binomial distribution", Joram Soch, 2022-01-20,
    https://statproofbook.github.io/P/bin-var.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.StatsBook Require Import StatsLibPMF StatsLibBin.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bin_var_np1p (n : nat) (p : R) : Var_disc (bin_pmf n p) n = INR n * p * (1 - p).
Proof. exact (bin_var n p). Qed.

End Classical.
