(** The union bound. The finite union [U 0 ⊔ ... ⊔ U n] has
    probability at most [Σ P (U k)]; the finite unions increase to the
    countable union, so by continuity from below (Measure/
    MeasureContinuity) a series [Σ P (U n)] with sum [l] bounds
    [P (⋃ U n)] by [l]. With it, two identities of partial sums the
    Borel-Cantelli lemmas use: the sum of [f (m + k)] for [k ≤ n] is
    [Σ_{j < m + n + 1} f j - Σ_{j < m} f j], and partial sums of
    non-negative terms increase.

    Original; Durrett, *Probability: Theory and Examples*, section 1.1,
    for the statement.

    Contents:
    1. Partial sums
    2. Finite unions
    3. Countable unions

    Layer: Probability.
    Dependencies: ProbabilityMeasure; Measure SigmaAlgebra,
    FiniteMeasure, MeasureMonotone, MeasureContinuity; Analysis
    Sequences, Series, LimitOrder; Reals Axioms, Ring, Order,
    Inequalities, Sum; Hierarchy Operations, Notations, HPropLattice,
    Subsets, RangeSum; HoTT Basics, Types, Truncations,
    Universes.TruncType, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Sum.
From Quince.Analysis Require Import Sequences Series LimitOrder.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone MeasureContinuity.
From Quince.Probability Require Import ProbabilityMeasure.

Local Open Scope hierarchy_scope.

(** * 1. Partial sums *)

Lemma sum_tail (f : nat -> R) (m n : nat)
  : sum_f_R0 (fun k => f (m + k)%nat) n + sum_range f m = sum_range f (m + S n).
Proof.
  induction n as [| n IH].
  - rewrite nat_add_succ_r, nat_add_zero_r.
    change (0 + f (m + 0)%nat + sum_range f m = sum_range f m + f m).
    rewrite nat_add_zero_r. ring_paths.
  - rewrite (nat_add_succ_r m n.+1).
    change (sum_f_R0 (fun k => f (m + k)%nat) n + f (m + n.+1)%nat + sum_range f m
            = sum_range f (m + n.+1) + f (m + n.+1)%nat).
    rewrite <- IH. ring_paths.
Qed.

Lemma sum_range_le_add (f : nat -> R) (hf : forall k, 0 ≤ f k) (a d : nat)
  : sum_range f a ≤ sum_range f (d + a).
Proof.
  induction d as [| d IH].
  - exact (Rle_refl _).
  - change (sum_range f a ≤ sum_range f (d + a) + f (d + a)%nat).
    exact (Rle_trans _ _ _ IH
             (Rle_rewrite_l (Rplus_0_r _) (Rplus_le_compat _ _ _ _ (Rle_refl _) (hf _)))).
Qed.

(** * 2. Finite unions *)

(** The events [U 0, ..., U n], joined. *)
Fixpoint join_upto {X : Type} (U : nat -> X -> HProp) (n : nat) : X -> HProp
  := match n with O => U 0%nat | S n' => join_upto U n' ⊔ U (S n') end.

Example join_upto_one {X : Type} (U : nat -> X -> HProp)
  : join_upto U 1 = U 0%nat ⊔ U 1%nat := idpath.

Section Unions.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (U : nat -> X -> HProp) (mU : forall k, is_measurable (U k)).

  Lemma measurable_join_upto (n : nat) : is_measurable (join_upto U n).
  Proof.
    induction n as [| n IH]; [exact (mU 0%nat) | exact (measurable_join _ _ IH (mU _))].
  Qed.

  Lemma prob_join_upto_le (n : nat) : P (join_upto U n) ≤ sum_f_R0 (fun k => P (U k)) n.
  Proof.
    induction n as [| n IH].
    - exact (Rle_rewrite_r (Rplus_0_l _)^ (Rle_refl _)).
    - refine (Rle_trans _ _ _ (prob_join_le P _ _ (measurable_join_upto n) (mU _)) _).
      exact (Rplus_le_compat _ _ _ _ IH (Rle_refl _)).
  Qed.

  (** * 3. Countable unions *)

  Lemma sup_join_upto : sup (join_upto U) = sup U.
  Proof.
    assert (into : forall n x, join_upto U n x -> sup U x).
    { intro n. induction n as [| n IH]; intros x j.
      - exact (tr (0%nat; j)).
      - strip_truncations. destruct j as [j | u]; [exact (IH x j) | exact (tr (S n; u))]. }
    assert (from : forall k x, U k x -> join_upto U k x).
    { intro k. destruct k as [| k]; intros x u; [exact u | exact (tr (inr u))]. }
    apply path_subset; intros x w; strip_truncations; destruct w as [n w].
    - exact (into n x w).
    - exact (tr (n; from n x w)).
  Qed.

  Theorem prob_sup_le (l : R) (hs : infinite_sum (fun k => P (U k)) l) : P (sup U) ≤ l.
  Proof.
    pose proof (measure_continuous_below P (join_upto U) measurable_join_upto
                  (fun n x j => tr (inl j))) as c.
    rewrite sup_join_upto in c.
    exact (Un_cv_le _ _ _ _ c hs prob_join_upto_le).
  Qed.

End Unions.
