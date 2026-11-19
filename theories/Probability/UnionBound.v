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

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Analysis Require Import Sequences Series LimitOrder.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone MeasureContinuity.
From Quince.Probability Require Import ProbabilityMeasure.

Local Open Scope hierarchy_scope.

(** * 1. Partial sums *)

Lemma sum_tail `{ua : Univalence} (f : nat -> R) (m n : nat)
  : sum_f_R0 (fun k => f (m + k)%nat) n + sum_range f m = sum_range f (m + S n).
Proof.
  induction n as [| n IH].
  - rewrite nat_add_succ_r, nat_add_zero_r.
    change (0 + f (m + 0)%nat + sum_range f m = sum_range f m + f m).
    rewrite nat_add_zero_r. cring_paths.
  - rewrite (nat_add_succ_r m n.+1).
    change (sum_f_R0 (fun k => f (m + k)%nat) n + f (m + n.+1)%nat + sum_range f m
            = sum_range f (m + n.+1) + f (m + n.+1)%nat).
    rewrite <- IH. cring_paths.
Qed.

(** * 2. Finite unions *)

Section Unions.

  Lemma prob_union_upto_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k))
      (n : nat) : P (union_upto U n) ≤ sum_f_R0 (fun k => P (U k)) n.
  Proof.
    induction n as [| n IH].
    - exact (Rle_rewrite_r (Rplus_0_l _)^ (Rle_refl _)).
    - refine (Rle_trans _ _ _ (prob_join_le P _ _ (measurable_union_upto U mU n) (mU _)) _).
      exact (Rplus_le_compat _ _ _ _ IH (Rle_refl _)).
  Qed.

  (** * 3. Countable unions *)

  Theorem prob_sup_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k))
      (l : R) (hs : infinite_sum (fun k => P (U k)) l) : P (sup U) ≤ l.
  Proof.
    pose proof (measure_continuous_below P (union_upto U) (measurable_union_upto U mU)
                  (fun n x j => tr (inl j))) as c.
    rewrite path_sup_union_upto in c.
    exact (Un_cv_le _ _ _ _ c hs (prob_union_upto_le P U mU)).
  Qed.

End Unions.
