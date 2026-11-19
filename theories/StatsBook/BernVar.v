(** Variance of the Bernoulli distribution:
    Var(X) = E[X^2] - E[X]^2 = p - p^2 = p (1 - p), with Var(X) defined
    as E[X^2] - E[X]^2 and the moments the two-term sums over the mass
    function of Bern(p) ([StatsLibBern]'s [Var_bern]), not the variance
    of a random variable.
    StatProofBook P301 (bern-var).

    Source: StatProofBook P301 (bern-var), "Variance of the Bernoulli distribution", Joram Soch, 2022-01-20,
    https://statproofbook.github.io/P/bern-var.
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

Theorem bern_var (p : R) : Var_bern p = p * (1 - p).
Proof. unfold Var_bern, E_bern_sq, E_bern. cring_paths. Qed.

End Classical.
