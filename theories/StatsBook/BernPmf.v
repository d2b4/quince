(** Probability mass function of the Bernoulli distribution:
    f(x | p) = p^x (1 - p)^(1 - x) on {0, 1}, which sums to one.
    StatProofBook P96 (bern-pmf), whose theorem is the two values
    f(1) = p and f(0) = 1 - p for X ~ Bern(p); those are [StatsLibBern]'s
    [bern_pmf_1] and [bern_pmf_0]. This file proves only that the two
    values sum to one, which P96 does not state.

    Source: StatProofBook P96 (bern-pmf), "Probability mass function of the Bernoulli distribution", Joram Soch, 2020-05-11,
    https://statproofbook.github.io/P/bern-pmf.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a fact about the stated theorem's mass function); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibBern.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bern_pmf_sum (p : R) : bern_pmf p 0%nat + bern_pmf p 1%nat = 1.
Proof. rewrite bern_pmf_0, bern_pmf_1. cring_paths. Qed.

End Classical.
