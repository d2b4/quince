(** Mean of the Bernoulli distribution: E[X] = 0 (1 - p) + 1 p = p,
    with E[X] the two-term sum over the mass function of Bern(p)
    ([StatsLibBern]'s [E_bern]), the page's first step, not the
    expectation of a random variable.
    StatProofBook P22 (bern-mean).

    Source: StatProofBook P22 (bern-mean), "Mean of the Bernoulli distribution", Joram Soch, 2020-01-16,
    https://statproofbook.github.io/P/bern-mean.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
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

Theorem bern_mean (p : R) : E_bern p = p.
Proof. unfold E_bern. cring_paths. Qed.

End Classical.
