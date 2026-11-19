(** Bayes' theorem for two events.
    StatProofBook P4 (bayes-th).
    P(A|B) = P(B|A) * P(A) / P(B), derived from the definition
    of conditional probability P(X|Y) = P(X ∩ Y) / P(Y), with the
    probabilities P(A ∩ B), P(A) and P(B) as real numbers. The file
    cited P12 (bayes-rule) until the citation sweep of 2026-11-12; P12
    is the odds form, posterior odds = Bayes factor * prior odds.

    Source: StatProofBook P4 (bayes-th), "Bayes' theorem", Joram Soch,
    2019-09-27, https://statproofbook.github.io/P/bayes-th.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibRatios.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** Bayes' theorem: P(A|B) = P(B|A) * P(A) / P(B). *)
Theorem bayes_rule : forall (P_AB P_A P_B : R),
  0 < P_A -> 0 < P_B ->
  cond_prob P_AB P_B = cond_prob P_AB P_A * P_A / P_B.
Proof.
  intros P_AB P_A P_B HA HB.
  unfold cond_prob. cfield_lra.
Qed.

End Classical.
