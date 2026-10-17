(** The second central moment equals the variance.
    StatProofBook P173 (momcent-2nd).
    mu_2 = E[(X - E[X])^2] = Var(X).
    The second central moment equals the variance by definition.

    Source: StatProofBook P173 (momcent-2nd), "The second central moment
    equals the variance", Joram Soch, 2020-10-08,
    https://statproofbook.github.io/P/momcent-2nd.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** Second central moment after expanding (X-mu)^2 and applying linearity:
    E[X^2 - 2*mu*X + mu^2] = E[X^2] - 2*E[X]*E[X] + E[X]*E[X]. *)
Definition momcent2 (E_X2 E_X : R) : R :=
  E_X2 - 2 * E_X * E_X + E_X * E_X.

Theorem momcent_2nd : forall E_X2 E_X : R,
  momcent2 E_X2 E_X = variance E_X2 E_X.
Proof.
  intros. unfold momcent2, variance. ring_paths.
Defined.
