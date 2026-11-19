(** Relation of continuous mutual information to marginal and joint
    differential entropy.
    StatProofBook P59 (cmi-mjde).
    I(X,Y) = h(X) + h(Y) - h(X,Y).
    For real numbers, from I(X,Y) = h(X) - h(X|Y) (P58, which [CmiMcde]
    derives from this relation) and the chain rule
    h(X,Y) = h(Y) + h(X|Y) as hypotheses. The page proves it from the
    integral definitions; this file does not.

    Source: StatProofBook P59 (cmi-mjde), "Relation of continuous mutual
    information to marginal and joint differential entropy", Joram Soch,
    2020-02-21, https://statproofbook.github.io/P/cmi-mjde.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem from hypotheses, over real numbers); see the LICENSE file in this directory and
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

Theorem cmi_mjde : forall MI h_X h_Y h_XgY h_XY : R,
  MI = h_X - h_XgY ->
  h_XY = h_Y + h_XgY ->
  MI = h_X + h_Y - h_XY.
Proof.
  intros MI h_X h_Y h_XgY h_XY H1 H2.
  rewrite H1, H2. cring_paths.
Qed.

End Classical.
