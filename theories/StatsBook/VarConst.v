(** Variance of constant is zero.
    StatProofBook P124 (var-const), whose theorem is that Var(a) = 0 for
    a constant a and that Var(X) = 0 implies X is constant. This file
    proves the first part only, with the moments as real numbers:
    E[a] = a and E[a^2] = a^2 are written into the statement, so
    Var(a) = a^2 - a^2 = 0. The second part is not proved.

    Source: StatProofBook P124 (var-const), "Variance of constant is
    zero", Joram Soch, 2020-06-27,
    https://statproofbook.github.io/P/var-const.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's first part, in terms of moments); see the LICENSE file in this directory and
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

Theorem var_const : forall a : R,
  variance (a * a) a = 0.
Proof.
  intros ?. unfold variance. cring_paths.
Qed.

End Classical.
