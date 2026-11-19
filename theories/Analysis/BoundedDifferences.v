(** Splices of sequences and functions of bounded differences. The
    sequence [splice y y' k] agrees with [y] below [k] and with [y'] from
    [k] on, and [splice y y' (S k)] differs from [splice y y' k] only at
    [k] ([splice_succ_ne]). A real function [g] of sequences in any type
    [A] that reads
    only the coordinates below [n] and changes by at most [c i] when
    coordinate [i] alone changes then changes by at most
    [c 0 + ... + c (n - 1)] between any two sequences ([bounded_diff]),
    by telescoping along the splices ([bounded_splice]), and so is
    bounded by its value at a constant sequence ([bounded_abs]). Probability/DoobProcess builds the Doob
    martingale of such a [g] from splices, and Probability/McDiarmid
    and McDiarmidSharp bound its increments.

    Original. Probability/DoobProcess follows van Handel, Probability
    in High Dimension (APC 550 notes, Princeton, version of 2016-12-21),
    section 3.2, the proof of Theorem 3.11 (p. 52): the hypothesis [gc]
    is his [‖Dᵢ f‖∞ ≤ c i], and the splices carry his conditioning on
    the first coordinates. The telescoping bounds of section 2 are not
    in that proof, which takes [E f] to exist. Moved from
    Probability/DoobProcess on 2026-10-30.

    Contents:
    1. Splices
    2. Bounded differences

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Splices *)

(** [y] below [k], [y'] from [k] on. *)
Definition splice {A : Type} (y y' : nat -> A) (k : nat) : nat -> A
  := fun j => if dec (j < k)%nat then y j else y' j.

Example splice_example : splice (fun _ => 1%nat) (fun _ => 0%nat) 2 1 = 1%nat := idpath.

Section Splices.

  Lemma splice_below
      {A : Type} (y y' : nat -> A) (k j : nat) (l : (j < k)%nat) : splice y y' k j = y j.
  Proof. unfold splice. destruct (dec (j < k)%nat) as [_ | q]; [reflexivity | destruct (q l)]. Qed.

  Lemma splice_above
      {A : Type} (y y' : nat -> A) (k j : nat) (l : (k <= j)%nat) : splice y y' k j = y' j.
  Proof.
    unfold splice. destruct (dec (j < k)%nat) as [q | _]; [| reflexivity].
    destruct (lt_irrefl j (leq_trans q l)).
  Qed.

  Lemma splice_zero {A : Type} (y y' : nat -> A) `{Funext} : splice y y' 0 = y'.
  Proof. apply path_forall. intros j. exact (splice_above y y' 0 j (leq_zero_l j)). Qed.

  (** [splice y y' (S k)] and [splice y y' k] differ only at [k]. *)
  Lemma splice_succ_ne
      {A : Type} (y y' : nat -> A) (k j : nat) (q : j <> k) : splice y y' (S k) j = splice y y' k j.
  Proof.
    destruct (dec (j < k)%nat) as [l | l].
    - rewrite (splice_below y y' k j l). exact (splice_below y y' (S k) j (leq_succ_r l)).
    - assert (le : (k <= j)%nat) by exact (fst geq_iff_not_lt l).
      rewrite (splice_above y y' k j le). apply (splice_above y y').
      destruct (equiv_leq_lt_or_eq le) as [lt | e]; [exact lt | destruct (q e^)].
  Qed.

End Splices.

(** * 2. Bounded differences *)

Section BoundedDifferences.

  Lemma bounded_splice `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (c : nat -> R) (g : (nat -> A) -> R)
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      `{Funext} (m : nat) (y y' : nat -> A)
    : Rabs (g (splice y y' m) - g y') ≤ sum_range c m.
  Proof.
    induction m as [| m IH].
    - rewrite (splice_zero y y'). assert (e : g y' - g y' = 0) by cring_paths.
      rewrite e, Rabs_R0. exact (Rle_refl _).
    - pose proof (gc m _ _ (splice_succ_ne y y' m)) as h.
      pose proof (Rabs_triang (g (splice y y' (S m)) - g (splice y y' m))
                    (g (splice y y' m) - g y')) as t.
      assert (e : g (splice y y' (S m)) - g (splice y y' m) + (g (splice y y' m) - g y')
                  = g (splice y y' (S m)) - g y') by cring_paths.
      rewrite e in t. change (sum_range c (S m)) with (sum_range c m + c m). linarith.
  Qed.

  Lemma bounded_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (n : nat) (c : nat -> R) (g : (nat -> A) -> R)
      (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      `{Funext} (y y' : nat -> A) : Rabs (g y - g y') ≤ sum_range c n.
  Proof.
    rewrite (gn y (splice y y' n) (fun j l => (splice_below y y' n j l)^)).
    exact (bounded_splice c g gc n y y').
  Qed.

  Lemma bounded_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (n : nat) (c : nat -> R) (g : (nat -> A) -> R)
      (gn : forall y y', (forall j, (j < n)%nat -> y j = y' j) -> g y = g y')
      (gc : forall i y y', (forall j, j <> i -> y j = y' j) -> Rabs (g y - g y') ≤ c i)
      `{Funext} (z0 : A) (y : nat -> A)
    : Rabs (g y) ≤ Rabs (g (fun _ => z0)) + sum_range c n.
  Proof.
    pose proof (bounded_diff n c g gn gc y (fun _ => z0)) as d.
    pose proof (Rabs_triang (g y - g (fun _ => z0)) (g (fun _ => z0))) as t.
    assert (e : g y - g (fun _ => z0) + g (fun _ => z0) = g y) by cring_paths.
    rewrite e in t. linarith.
  Qed.

End BoundedDifferences.
