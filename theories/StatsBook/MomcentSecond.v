(** The second central moment equals the variance.
    mu_2 = E[(X - E[X])^2] = Var(X).
    StatProofBook P173 (momcent-2nd), for a random variable, where it
    holds by the definition of the variance as E[(X - E[X])^2]. This
    file models no variable: E[X^2] and E[X] are real numbers, the
    variance is [StatsLibCov]'s [variance], E[X^2] - E[X]^2, and what
    is proved is that the centred form after expanding (X - mu)^2 by
    linearity (not proved here), E[X^2] - 2 E[X] E[X] + E[X]^2,
    equals it.

    Source: StatProofBook P173 (momcent-2nd), "The second central moment
    equals the variance", Joram Soch, 2020-10-08,
    https://statproofbook.github.io/P/momcent-2nd.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments);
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

(** The second central moment, after expanding (X-mu)^2 and applying
    linearity, is [StatsLibCov]'s [var_centered]. *)
Theorem momcent_2nd : forall E_X2 E_X : R,
  var_centered E_X2 E_X = variance E_X2 E_X.
Proof.
  intros. unfold var_centered, variance. cring_paths.
Qed.

End Classical.
