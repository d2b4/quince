(** Derivation of Bayesian model averaging, two models.
    StatProofBook P143 (bma-der), whose theorem is
    p(theta|y) = sum_i p(theta|y,m_i) * p(m_i|y) for M models, by
    marginalization over the model. This file assumes that sum for two
    models as a hypothesis, with the densities and probabilities as
    real numbers, and proves only the substitution
    p(m_2|y) = 1 - p(m_1|y).

    Source: StatProofBook P143 (bma-der), "Derivation of Bayesian model
    averaging", Joram Soch, 2020-08-03,
    https://statproofbook.github.io/P/bma-der.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a substitution in the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bma_der : forall p_theta_ym1 p_theta_ym2 P_m1 P_m2 p_theta_y : R,
  p_theta_y = p_theta_ym1 * P_m1 + p_theta_ym2 * P_m2 ->
  P_m1 + P_m2 = 1 ->
  p_theta_y = p_theta_ym1 * P_m1 + p_theta_ym2 * (1 - P_m1).
Proof.
  intros p_theta_ym1 p_theta_ym2 P_m1 P_m2 p_theta_y H1 H2.
  (* From H2: P_m2 = 1 - P_m1 *)
  assert (Hm2 : P_m2 = 1 - P_m1).
  { transitivity (- P_m1 + (P_m1 + P_m2)).
    - cring_paths.
    - transitivity (- P_m1 + 1).
      + exact (ap (fun w => - P_m1 + w) H2).
      + cring_paths. }
  exact (H1 @ ap (fun w => p_theta_ym1 * P_m1 + p_theta_ym2 * w) Hm2).
Qed.

End Classical.
