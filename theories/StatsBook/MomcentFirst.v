(** First central moment is zero.
    mu_1 = E[X - E[X]] = E[X] - E[X] = 0.
    StatProofBook P167 (momcent-1st), for a random variable. This file
    models no variable: E[X] is a real number, and it proves the last
    step, E[X] - E[X] = 0; the step by linearity,
    E[X - mu] = E[X] - mu, is not proved here.

    Source: StatProofBook P167 (momcent-1st), "The first central moment
    equals zero", Joram Soch, 2020-09-09,
    https://statproofbook.github.io/P/momcent-1st.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last step of the stated theorem's proof);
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

Theorem momcent_1st : forall E_X : R,
  E_X - E_X = 0.
Proof.
  intros ?. cring_paths.
Qed.

End Classical.
