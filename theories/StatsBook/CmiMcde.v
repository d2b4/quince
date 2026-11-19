(** Relation of continuous mutual information to marginal and conditional
    differential entropy.
    StatProofBook P58 (cmi-mcde).
    I(X,Y) = h(X) - h(X|Y) = h(Y) - h(Y|X).
    For real numbers, from I(X,Y) = h(X) + h(Y) - h(X,Y) (P59, which
    [CmiMjde] derives from this relation) and the chain rules
    h(X,Y) = h(Y) + h(X|Y) = h(X) + h(Y|X) as hypotheses. The page
    proves it from the integral definitions; this file does not.

    Source: StatProofBook P58 (cmi-mcde), "Relation of continuous mutual
    information to marginal and conditional differential entropy", Joram
    Soch, 2020-02-21, https://statproofbook.github.io/P/cmi-mcde.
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

Theorem cmi_mcde : forall MI h_X h_Y h_XgY h_YgX h_XY : R,
  MI = h_X + h_Y - h_XY ->
  h_XY = h_Y + h_XgY ->
  h_XY = h_X + h_YgX ->
  (MI = h_X - h_XgY) * (MI = h_Y - h_YgX).
Proof.
  intros MI h_X h_Y h_XgY h_YgX h_XY H1 H2 H3.
  split.
  - rewrite H1, H2. cring_paths.
  - rewrite H1, H3. cring_paths.
Qed.

End Classical.
