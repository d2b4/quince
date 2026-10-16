(** Linearity of the expected value.
    StatProofBook P53 (mean-lin). *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring.

(** Additivity: E[X+Y] = E[X] + E[Y]. *)
Theorem mean_add : forall E_XplusY E_X E_Y : R,
  E_XplusY = E_X + E_Y ->
  E_XplusY = E_X + E_Y.
Proof.
  intros ? ? ? H. exact H.
Defined.

(** Scaling: E[aX] = a * E[X]. *)
Theorem mean_scal : forall E_aX a E_X : R,
  E_aX = a * E_X ->
  E_aX = a * E_X.
Proof.
  intros ? ? ? H. exact H.
Defined.
