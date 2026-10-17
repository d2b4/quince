(** Non-negativity of the variance.
    StatProofBook P123 (var-nonneg).
    Var(X) >= 0.

    Source: StatProofBook P123 (var-nonneg), "Non-negativity of the variance", Joram Soch, 2020-06-06, https://statproofbook.github.io/P/var-nonneg.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** * Helper lemma *)

Lemma Rle_minus_nonneg (x y : R) : x ≤ y -> 0 ≤ y - x.
Proof.
  intro Hxy.
  pose proof (Rplus_le_compat_r x y (-x) Hxy) as H.
  exact (transport (fun w => w ≤ (y - x)) (Rplus_opp_r x) H).
Defined.

Theorem var_nonneg : forall E_X2 E_X : R,
  E_X * E_X ≤ E_X2 ->
  0 ≤ variance E_X2 E_X.
Proof.
  intros E_X2 E_X H.
  unfold variance.
  exact (Rle_minus_nonneg (E_X * E_X) E_X2 H).
Defined.
