(** Continuity of finite measures along monotone sequences. Under
    Univalence and [ExcludedMiddle]: on an increasing sequence of
    measurable subsets, [mu] tends to [mu] of the union, since the
    differences of consecutive terms are disjoint with the same union
    and partial sums the terms' measures; on a decreasing sequence,
    [mu] tends to [mu] of the intersection, by the increasing sequence
    of differences from the first term, which a finite measure allows
    without a separate finiteness hypothesis.

    Original; Folland, *Real Analysis*, theorem 1.8 (c) and (d), for
    the statements.

    Contents:
    1. Increasing sequences and their differences
    2. Continuity from below
    3. Continuity from above

    Layer: Measure.
    Dependencies: SigmaAlgebra, FiniteMeasure, MeasureMonotone; Reals
    Axioms, Ring, Sum; Analysis Sequences, LimitAlgebra; Hierarchy
    Operations, Notations, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Ring Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone.

Local Open Scope hierarchy_scope.

(** * 1. Increasing sequences and their differences *)

(** The differences of consecutive terms: the first term, then each
    term less the one before. *)
Definition seq_diff `{Funext} {X : Type} (U : nat -> X -> HProp) (n : nat) : X -> HProp
  := match n with O => U O | S k => U (S k) ⊓ complement (U k) end.

Example seq_diff_succ `{Funext} {X : Type} (U : nat -> X -> HProp) (k : nat)
  : seq_diff U (S k) = U (S k) ⊓ complement (U k) := idpath.

Section Increasing.

  Context `{Funext} {X : Type} (U : nat -> X -> HProp) (inc : forall n, subset (U n) (U (S n))).

  Lemma increasing_le (m n : nat) (p : (m <= n)%nat) : subset (U m) (U n).
  Proof.
    induction p as [| n p IH].
    - exact (subset_refl _).
    - exact (subset_trans _ _ _ IH (inc n)).
  Qed.

  Lemma subset_seq_diff (n : nat) : subset (seq_diff U n) (U n).
  Proof. destruct n as [| k]; [exact (subset_refl _) | exact (fun x w => fst w)]. Qed.

  Lemma disjoint_seq_diff : Disjoint (seq_diff U).
  Proof.
    assert (h : forall m k x, (m <= k)%nat -> seq_diff U m x -> seq_diff U (S k) x -> Empty).
    { intros m k x p dm [_ nk]. exact (nk (increasing_le m k p x (subset_seq_diff m x dm))). }
    intros m n x dm dn.
    destruct (nat_trichotomy m n) as [[mn | e] | nm].
    - destruct n as [| k]; [destruct (not_lt_zero_r _ mn) |].
      destruct (h m k x (leq_pred' mn) dm dn).
    - exact e.
    - destruct m as [| k]; [destruct (not_lt_zero_r _ nm) |].
      destruct (h n k x (leq_pred' nm) dn dm).
  Qed.

  Context `{ExcludedMiddle}.

  Lemma seq_diff_cover (n : nat) (x : X) (u : U n x) : merely {k : nat & seq_diff U k x}.
  Proof.
    induction n as [| n IH].
    - exact (tr (0%nat; u)).
    - destruct (LEM (U n x) _) as [v | nv].
      + exact (IH v).
      + exact (tr (S n; (u, nv))).
  Qed.

End Increasing.

Section Continuity.

  Context {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}
    `{Univalence} `{ExcludedMiddle}.

  Lemma measurable_seq_diff (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n))
    (n : nat)
    : is_measurable (seq_diff U n).
  Proof. destruct n as [| k]; [exact (mU 0%nat) | exact (measurable_diff _ _ (mU _) (mU _))]. Qed.

  (** * 2. Continuity from below *)

  Theorem measure_continuous_below (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (inc : forall n, subset (U n) (U (S n)))
    : Un_cv (fun n => mu (U n)) (mu (sup U)).
  Proof.
    pose proof (measure_sigma_additive (seq_diff U) (measurable_seq_diff U mU)
                  (disjoint_seq_diff U inc)) as c.
    refine (transport (Un_cv _) (measure_ext mu _ _ _ _) (Un_cv_ext _ _ _ _ c)).
    - intros x w. strip_truncations. destruct w as [k d].
      exact (tr (k; subset_seq_diff U k x d)).
    - intros x w. strip_truncations. destruct w as [k u]. exact (seq_diff_cover U k x u).
    - intro n. induction n as [| n IH].
      + exact (Rplus_0_l _).
      + refine (tech5 _ n @ ap (fun w => w + _) IH @ _).
        exact (measure_diff mu (U n) (U (S n)) (mU n) (mU (S n)) (inc n))^.
  Qed.

  (** * 3. Continuity from above *)

  Theorem measure_continuous_above (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (dec : forall n, subset (U (S n)) (U n))
    : Un_cv (fun n => mu (U n)) (mu (inf_seq U)).
  Proof.
    pose (W := fun n => U 0%nat ⊓ complement (U n)).
    assert (mW : forall n, is_measurable (W n)) by (intro n; exact (measurable_diff _ _ (mU _) (mU n))).
    assert (le0 : forall n, subset (U n) (U 0%nat)).
    { intros n. induction n as [| n IH]; [exact (subset_refl _) |].
      exact (subset_trans _ _ _ (dec n) IH). }
    assert (incW : forall n, subset (W n) (W (S n))).
    { intros n x [u nu]. exact (u, fun v => nu (dec n x v)). }
    pose proof (measure_continuous_below W mW incW) as c.
    assert (e : mu (sup W) = mu (U 0%nat) - mu (inf_seq U)).
    { refine (_ @ measure_diff_sub mu (inf_seq U) (U 0%nat)
                    (measurable_inf_seq U mU) (mU 0%nat) (fun x i => i 0%nat)).
      apply (measure_ext mu).
      - intros x w. strip_truncations. destruct w as [n [u nu]].
        exact (u, fun i => nu (i n)).
      - intros x [u ni]. destruct (LEM (merely {n : nat & ~ U n x}) _) as [s | ns].
        + strip_truncations. destruct s as [n nu]. exact (tr (n; (u, nu))).
        + apply Empty_rec, ni. intro n.
          destruct (LEM (U n x) _) as [v | nv]; [exact v | destruct (ns (tr (n; nv)))]. }
    rewrite e in c.
    refine (Un_cv_ext (fun n => mu (U 0%nat) - (mu (U 0%nat) - mu (U n))) _ _ _ _).
    - intro n. ring_paths.
    - refine (transport (Un_cv _) _ (CV_minus _ _ _ _ (Un_cv_const (mu (U 0%nat)))
                (Un_cv_ext _ _ _ (fun n => measure_diff_sub mu (U n) (U 0%nat) (mU n) (mU 0%nat)
                   (le0 n)) c))).
      ring_paths.
  Qed.

End Continuity.
