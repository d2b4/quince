(** Variance of constant is zero.
    StatProofBook P124 (var-const).
    Var(a) = 0 for any constant a.
    Since E[a] = a and E[a^2] = a^2, Var = a^2 - a^2 = 0. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

Theorem var_const : forall a : R,
  variance (a * a) a = 0.
Proof.
  intros ?. unfold variance. ring_paths.
Defined.
