(** The size of a subset of [Fin k], a map to [Bool], is the kernel's
    cardinality of its members: [SimpleGraph]'s [bool_nat] of
    membership is [Counting]'s [indicator] of the proposition
    [X y = true], so [FinSubsets]' [subset_size] is the [sum_fin] of
    that indicator, which [fcard_subset_fin] makes the [fcard] of
    [{y : Fin k & X y = true}].

    Original; the statement is the shape of Mathlib's
    [Finset.card_eq_sum_ones] read for a Boolean subset; nothing is
    copied.

    Contents:
    1. Sizes as cardinalities

    Layer: Combinatorics.
    Dependencies: Counting, FinSubsets, SimpleGraph, GraphDelete,
    ListSum, FiniteSum, Hierarchy Operations, Notations; HoTT Basics,
    Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph
  GraphDelete FinSubsets Counting.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_fin_subsets_card : Plus nat := nat_add.
#[local] Instance zero_nat_fin_subsets_card : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Sizes as cardinalities *)

(** A Boolean subset counts as the decidable one it names: [bool_nat]
    is [Counting]'s [indicator] at [X y = true], and the size of [X] is
    the kernel's cardinality of its members. *)
Lemma bool_nat_indicator {Y : Type} (X : Y -> Bool) (y : Y)
  : bool_nat (X y) = indicator (fun z => X z = true) y.
Proof.
  unfold indicator. destruct (dec (X y = true)) as [p | n].
  - exact (ap bool_nat p).
  - destruct (X y); [elim (n idpath) | reflexivity].
Qed.

Lemma subset_size_indicator {k : nat} (X : Fin k -> Bool)
  : subset_size X = sum_fin k (indicator (fun y => X y = true)).
Proof. exact (sum_fin_ext k _ _ (bool_nat_indicator X)). Qed.

Lemma subset_size_fcard {k : nat} (X : Fin k -> Bool)
  : subset_size X = fcard {y : Fin k & X y = true}.
Proof.
  exact (subset_size_indicator X @ (fcard_subset_fin k (fun y => X y = true))^).
Qed.

Example subset_size_fcard_value
  : fcard {y : Fin 3 & fin_eqb y fin_zero = true} = 1
  := idpath.
