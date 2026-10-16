(** Invariance of the variance under addition of a constant.
    StatProofBook P126 (var-inv).
    Var(X + a) = Var(X).
    Using E[X+a] = E[X]+a and E[(X+a)^2] = E[X^2]+2a*E[X]+a^2. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

Theorem var_inv : forall E_X2 E_X a : R,
  variance (E_X2 + 2 * a * E_X + a * a) (E_X + a) = variance E_X2 E_X.
Proof.
  intros ? ? ?. unfold variance. ring_paths.
Defined.
