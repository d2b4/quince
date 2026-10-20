(** Limits of measures valued in [[0, ∞]]. Under Univalence and
    [ExcludedMiddle], a measure is continuous from below: on an
    increasing sequence of measurable subsets, [mu] of the union is the
    supremum of the [mu (U n)], by the disjoint differences of
    consecutive terms. It is countably subadditive: [mu] of the union of
    any sequence of measurable subsets is at most the sum of the
    [mu (U n)], by continuity along the finite unions. Unlike section
    13's finite measures, neither needs a limit of reals, and the sums
    may be [∞].

    Original; Folland, *Real Analysis*, theorem 1.8, for the
    statements.

    Contents:
    1. Continuity from below
    2. Finite unions
    3. Countable subadditivity

    Layer: Measure.
    Dependencies: Measure, DisjointDifferences, SigmaAlgebra,
    FiniteMeasure, ExtendedReal, ExtendedSup, ExtendedSeries; Hierarchy
    Operations, Notations, Orders, RangeSum, HPropLattice,
    CompleteLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum HPropLattice
  CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure DisjointDifferences ExtendedReal
  ExtendedSup ExtendedSeries Measure.

Local Open Scope hierarchy_scope.

Section Limits.

  Context {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    `{Univalence} `{ExcludedMiddle}.

  (** * 1. Continuity from below *)

  Theorem emeasure_continuous_below (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (inc : forall n, subset (U n) (U (S n)))
    : is_sup (fun n => mu (U n)) (mu (sup U)).
  Proof.
    pose proof (emeasure_sigma_additive (seq_diff U) (measurable_seq_diff U mU)
                  (disjoint_seq_diff U inc)) as c.
    rewrite (emeasure_ext mu (sup (seq_diff U)) (sup U)) in c.
    - refine (is_sup_shift _ _ _ idpath _ c). intro n. induction n as [| n IH].
      + exact (ennreal_plus_zero_l _).
      + refine (ap (fun w => w + _) IH @ _).
        exact (emeasure_diff mu (U n) (U (S n)) (mU n) (mU (S n)) (inc n))^.
    - intros x w. strip_truncations. destruct w as [k d].
      exact (tr (k; subset_seq_diff U k x d)).
    - intros x w. strip_truncations. destruct w as [k u]. exact (seq_diff_cover U k x u).
  Qed.

  Corollary emeasure_continuous_below_sup (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (inc : forall n, subset (U n) (U (S n)))
    : mu (sup U) = sup_seq (fun n => mu (U n)).
  Proof. exact (sup_seq_of_is_sup _ _ (emeasure_continuous_below U mU inc))^. Qed.

  (** * 2. Finite unions *)

  (** [U 0 ⊔ ... ⊔ U n]. *)
  Fixpoint union_upto (U : nat -> X -> HProp) (n : nat) : X -> HProp
    := match n with O => U O | S k => union_upto U k ⊔ U (S k) end.

  Example union_upto_succ (U : nat -> X -> HProp) (k : nat)
    : union_upto U (S k) = union_upto U k ⊔ U (S k) := idpath.

  Lemma measurable_union_upto (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n))
    (n : nat)
    : is_measurable (union_upto U n).
  Proof.
    induction n as [| n IH]; [exact (mU 0%nat) | exact (measurable_join _ _ IH (mU _))].
  Qed.

  Lemma union_upto_le (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n)) (n : nat)
    : mu (union_upto U n) ≤ sum_range (fun k => mu (U k)) (S n).
  Proof.
    induction n as [| n IH].
    - exact (transport (fun w => mu (U 0%nat) ≤ w) (ennreal_plus_zero_l _)^ (reflexivity _)).
    - refine (transitivity (emeasure_join_le mu _ _ (measurable_union_upto U mU n) (mU _)) _).
      exact (ennreal_plus_le_compat _ _ _ _ IH (reflexivity _)).
  Qed.

  Lemma path_sup_union_upto (U : nat -> X -> HProp) : sup (union_upto U) = sup U.
  Proof.
    apply path_subset.
    - intros x w. strip_truncations. destruct w as [n w]. revert w. induction n as [| n IH].
      + intro u. exact (tr (0%nat; u)).
      + intro w. strip_truncations. destruct w as [w | u]; [exact (IH w) | exact (tr (S n; u))].
    - intros x w. strip_truncations. destruct w as [n u]. refine (tr (n; _)).
      destruct n as [| n]; [exact u | exact (tr (inr u))].
  Qed.

  (** * 3. Countable subadditivity *)

  Theorem emeasure_countable_subadditive (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n))
    : mu (sup U) ≤ esum (fun n => mu (U n)).
  Proof.
    rewrite <- path_sup_union_upto.
    refine (snd (emeasure_continuous_below (union_upto U) (measurable_union_upto U mU)
                   (fun n x w => tr (inl w))) _ _).
    intro n. exact (transitivity (union_upto_le U mU n) (le_esum _ (S n))).
  Qed.

End Limits.
