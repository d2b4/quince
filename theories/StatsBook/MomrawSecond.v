(** The second raw moment equals squared mean plus squared standard
    deviation.
    mu'_2 = E[X^2] = Var(X) + (E[X])^2.
    StatProofBook P172 (momraw-2nd), for a random variable. This file
    models no variable: E[X^2] and E[X] are real numbers and the
    variance is [StatsLibCov]'s [variance], E[X^2] - E[X]^2, so what
    is proved is the rearrangement E[X^2] = Var(X) + E[X]^2 in P172's
    proof; the standard deviation sigma(X)^2 is not stated.

    Source: StatProofBook P172 (momraw-2nd), "The second raw moment
    equals squared mean plus squared standard deviation", Joram Soch,
    2020-10-08, https://statproofbook.github.io/P/momraw-2nd.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof, in terms of moments);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem momraw_2nd : forall E_X2 E_X : R,
  E_X2 = variance E_X2 E_X + E_X * E_X.
Proof.
  intros. unfold variance. cring_paths.
Qed.

End Classical.
