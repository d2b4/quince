(** The differences of consecutive terms of a sequence of subsets: the
    first term, then each term less the one before. On an increasing
    sequence they are disjoint, each lies in its term, and under
    [ExcludedMiddle] every point of a term lies in one of them, so they
    have the sequence's union; on measurable terms they are measurable.
    Continuity from below, of finite measures and of measures valued in
    [[0, ∞]], reads countable additivity through them.

    Original; Folland, *Real Analysis*, theorem 1.8 (c), for the
    construction.

    Contents:
    1. The differences of consecutive terms
    2. Increasing sequences
    3. Measurability

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure.

Local Open Scope hierarchy_scope.

(** * 1. The differences of consecutive terms *)

Definition seq_diff `{Funext} {X : Type} (U : nat -> X -> HProp) (n : nat) : X -> HProp
  := match n with O => U O | S k => U (S k) ⊓ complement (U k) end.

Example seq_diff_succ `{Funext} {X : Type} (U : nat -> X -> HProp) (k : nat)
  : seq_diff U (S k) = U (S k) ⊓ complement (U k) := idpath.

(** * 2. Increasing sequences *)

Section Increasing.

  Lemma increasing_le
      {X : Type} (U : nat -> X -> HProp) (inc : forall n, subset (U n) (U (S n)))
      (m n : nat) (p : (m <= n)%nat) : subset (U m) (U n).
  Proof.
    induction p as [| n p IH].
    - exact (subset_refl _).
    - exact (subset_trans _ _ _ IH (inc n)).
  Qed.

  Lemma subset_seq_diff
      `{H : Funext} {X : Type} (U : nat -> X -> HProp) (n : nat) : subset (seq_diff U n) (U n).
  Proof. destruct n as [| k]; [exact (subset_refl _) | exact (fun x w => fst w)]. Qed.

  Lemma disjoint_seq_diff
      `{H : Funext} {X : Type} (U : nat -> X -> HProp) (inc : forall n, subset (U n) (U (S n)))
      : Disjoint (seq_diff U).
  Proof.
    assert (h : forall m k x, (m <= k)%nat -> seq_diff U m x -> seq_diff U (S k) x -> Empty).
    { intros m k x p dm [_ nk]. exact (nk (increasing_le U inc m k p x (subset_seq_diff U m x dm))). }
    intros m n x dm dn.
    destruct (nat_trichotomy m n) as [[mn | e] | nm].
    - destruct n as [| k]; [destruct (not_lt_zero_r _ mn) |].
      destruct (h m k x (leq_pred' mn) dm dn).
    - exact e.
    - destruct m as [| k]; [destruct (not_lt_zero_r _ nm) |].
      destruct (h n k x (leq_pred' nm) dn dm).
  Qed.


  Lemma seq_diff_cover `{lem : ExcludedMiddle}
      `{H : Funext} {X : Type} (U : nat -> X -> HProp)
      (n : nat) (x : X) (u : U n x) : merely {k : nat & seq_diff U k x}.
  Proof.
    induction n as [| n IH].
    - exact (tr (0%nat; u)).
    - destruct (LEM (U n x) _) as [v | nv].
      + exact (IH v).
      + exact (tr (S n; (u, nv))).
  Qed.

End Increasing.

(** * 3. Measurability *)

Lemma measurable_seq_diff `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n)) (n : nat)
  : is_measurable (seq_diff U n).
Proof. destruct n as [| k]; [exact (mU 0%nat) | exact (measurable_diff _ _ (mU _) (mU _))]. Qed.
