(** Transitivity of Bayes Factors.
    StatProofBook P163 (bf-trans).
    BF_12 * BF_23 = BF_13, where BF_ij = p(y|m_i) / p(y|m_j).

    Source: StatProofBook P163 (bf-trans), "Transitivity of Bayes
    Factors", Thomas J. Faulkenberry, 2020-09-07,
    https://statproofbook.github.io/P/bf-trans.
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

Theorem bf_trans : forall (py_m1 py_m2 py_m3 : R),
  0 < py_m2 -> 0 < py_m3 ->
  bayes_factor py_m1 py_m2 * bayes_factor py_m2 py_m3 =
  bayes_factor py_m1 py_m3.
Proof.
  intros py_m1 py_m2 py_m3 H2 H3.
  unfold bayes_factor. cfield_lra.
Qed.

End Classical.
