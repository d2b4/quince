(** First raw moment is mean.
    StatProofBook P171 (momraw-1st).
    mu'_1 = E[(X-0)^1] = E[X] = mu.
    The first raw moment is the expected value by definition. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

(** The first raw moment E[(X-0)^1] simplifies to E[X].
    Model: momraw1 E_X := E_X - 0, the trivial centering at 0. *)
Definition momraw1 (E_X : R) : R := E_X - 0.

Theorem momraw_1st : forall E_X : R,
  momraw1 E_X = E_X.
Proof.
  intros ?. unfold momraw1. ring_paths.
Defined.
