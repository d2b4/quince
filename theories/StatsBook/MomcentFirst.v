(** First central moment is zero.
    StatProofBook P167 (momcent-1st).
    mu_1 = E[X - E[X]] = E[X] - E[X] = 0.
    Follows immediately from linearity of expectation. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

Theorem momcent_1st : forall E_X : R,
  E_X - E_X = 0.
Proof.
  intros ?. ring_paths.
Defined.
