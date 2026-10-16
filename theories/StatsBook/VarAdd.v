(** Additivity of the variance for independent random variables.
    StatProofBook P130 (var-add).
    If X and Y are independent (E[XY] = E[X]*E[Y]),
    then Var(X+Y) = Var(X) + Var(Y).
    Follows from var-sum with Cov(X,Y) = 0 under independence. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

Theorem var_add : forall E_X2 E_X E_Y2 E_Y E_XY : R,
  E_XY = E_X * E_Y ->
  variance (E_X2 + 2 * E_XY + E_Y2) (E_X + E_Y) =
  variance E_X2 E_X + variance E_Y2 E_Y.
Proof.
  intros ? ? ? ? ? H. unfold variance. rewrite H. ring_paths.
Defined.
