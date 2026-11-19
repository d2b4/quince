(** Non-negativity of the variance.
    StatProofBook P123 (var-nonneg), whose theorem is Var(X) >= 0 for a
    random variable X. This file models no variable: the moments are
    real numbers, and E[X]^2 <= E[X^2], the conclusion rearranged, is a
    hypothesis, from which 0 <= E[X^2] - E[X]^2 follows. P123's argument,
    a sum or integral of non-negative terms, is not formalised here;
    StatsLibPMF's [Var_disc_nonneg] makes it for a mass function on
    {0, ..., n}.

    Source: StatProofBook P123 (var-nonneg), "Non-negativity of the variance", Joram Soch, 2020-06-06, https://statproofbook.github.io/P/var-nonneg.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a rearrangement of the stated theorem in terms of moments); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem var_nonneg : forall E_X2 E_X : R,
  E_X * E_X ≤ E_X2 ->
  0 ≤ variance E_X2 E_X.
Proof.
  intros E_X2 E_X H.
  unfold variance.
  exact (sub_nonneg_of_le (E_X * E_X) E_X2 H).
Qed.

End Classical.
