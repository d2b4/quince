(** Mean of the binomial distribution: E[X] = n p, with E[X] the sum
    sum_k k f(k) over the binomial mass function on {0, ..., n}
    ([StatsLibPMF]'s [E_disc]), by the absorption identity and the sum
    of the mass function. No random variable: P23 instead sums n
    Bernoulli trials.
    StatProofBook P23 (bin-mean).

    Source: StatProofBook P23 (bin-mean), "Mean of the binomial distribution", Joram Soch, 2020-01-16,
    https://statproofbook.github.io/P/bin-mean.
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

Theorem bin_mean_np (n : nat) (p : R) : E_disc (bin_pmf n p) n (fun i => INR i) = INR n * p.
Proof. exact (bin_mean n p). Qed.

End Classical.
