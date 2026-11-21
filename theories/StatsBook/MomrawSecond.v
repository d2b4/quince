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
    Provenance: StatProofBook; module P172 (momraw-2nd); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 14 upstream lines; mechanical.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof, in terms of moments);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

Theorem momraw_2nd `{ua : Univalence} : forall E_X2 E_X : R,
  E_X2 = variance E_X2 E_X + E_X * E_X.
Proof.
  intros. unfold variance. cring_paths.
Qed.
