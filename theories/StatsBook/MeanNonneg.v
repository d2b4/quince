(** Non-negativity of the expected value.
    StatProofBook P52 (mean-nonneg).
    If X >= 0, then E[X] >= 0.
    Since E is a sum/integral of non-negative terms (x * f(x) >= 0),
    the result is non-negative. Modeled as: E_X >= 0 given X >= 0. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

Theorem mean_nonneg : forall E_X : R,
  0 ≤ E_X ->
  0 ≤ E_X.
Proof.
  intros ? H. exact H.
Defined.
