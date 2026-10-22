(** Scaling of the variance upon multiplication with a constant.
    StatProofBook P127 (var-scal).
    Var(aX) = a^2 * Var(X).

    Source: StatProofBook P127 (var-scal), "Scaling of the variance upon
    multiplication with a constant", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-scal.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring;
        StatsBook StatsLibCov; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

Theorem var_scal : forall E_X2 E_X a : R,
  variance (a * a * E_X2) (a * E_X) = a * a * variance E_X2 E_X.
Proof.
  intros. unfold variance. ring_paths.
Qed.
