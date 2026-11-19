(** First raw moment is mean.
    mu'_1 = E[(X-0)^1] = E[X] = mu.
    StatProofBook P171 (momraw-1st), for a random variable. This file
    models no variable: E[X] is a real number, the raw moment is
    modelled as [momraw1 E_X = E_X - 0], the centring at 0 taken
    outside the expectation, and what is proved is E_X - 0 = E_X.

    Source: StatProofBook P171 (momraw-1st), "The first raw moment
    equals the mean", Joram Soch, 2020-10-08,
    https://statproofbook.github.io/P/momraw-1st.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments);
    see the LICENSE file in this directory and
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

(** The first raw moment E[(X-0)^1] simplifies to E[X].
    Model: momraw1 E_X := E_X - 0, the trivial centering at 0. *)
Definition momraw1 (E_X : R) : R := E_X - 0.

Theorem momraw_1st : forall E_X : R,
  momraw1 E_X = E_X.
Proof.
  intros ?. unfold momraw1. cring_paths.
Qed.

End Classical.
