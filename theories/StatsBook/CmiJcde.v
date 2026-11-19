(** Relation of continuous mutual information to joint and conditional
    differential entropy.
    StatProofBook P60 (cmi-jcde).
    I(X,Y) = h(X,Y) - h(X|Y) - h(Y|X).
    The last step of the page's proof, for real numbers: from
    I(X,Y) = h(X) + h(Y) - h(X,Y) (P59) and the chain rules
    h(X,Y) = h(X) + h(Y|X) = h(Y) + h(X|Y) as hypotheses; no densities
    and no integrals.

    Source: StatProofBook P60 (cmi-jcde), "Relation of continuous mutual
    information to joint and conditional differential entropy", Joram
    Soch, 2020-02-21, https://statproofbook.github.io/P/cmi-jcde.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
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

Theorem cmi_jcde : forall MI h_X h_Y h_XgY h_YgX h_XY : R,
  MI = h_X + h_Y - h_XY ->
  h_XY = h_X + h_YgX ->
  h_XY = h_Y + h_XgY ->
  MI = h_XY - h_XgY - h_YgX.
Proof.
  intros MI h_X h_Y h_XgY h_YgX h_XY H1 H2 H3.
  rewrite H1.
  assert (HX : h_X = h_XY - h_YgX).
  { rewrite H2. cring_paths. }
  assert (HY : h_Y = h_XY - h_XgY).
  { rewrite H3. cring_paths. }
  rewrite HX, HY.
  cring_paths.
Qed.

End Classical.
