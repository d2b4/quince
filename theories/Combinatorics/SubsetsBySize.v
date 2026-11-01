(** Subsets of [Fin m] by size, counted as sets of patterns: those of
    size [i] number [nat_choose m i], and those of size at most [d]
    number [sum_{i <= d} C(m, i)].

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the count of the
    subsets of size at most [d] in the proof of Lemma 6.10 (p. 74).

    Contents:
    1. Subsets by size

    Layer: Combinatorics.
    Dependencies: PatternCount, FinSubsets, BinomialCoefficient,
    Hierarchy FinSets, FinSnoc, Operations, Notations, RangeSum; HoTT
    Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations RangeSum.
From Quince.Combinatorics Require Import SimpleGraph FinSubsets
  BinomialCoefficient PatternCount.

(** The natural numbers as the carrier of the sums, as in
    [FinSubsets]. *)
#[local] Instance plus_nat_subsets_by_size : Plus nat := nat_add.
#[local] Instance zero_nat_subsets_by_size : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Subsets by size *)

Definition size_is {m : nat} (i : nat) (B : Fin m -> Bool) : Bool
  := if dec (subset_size B = i) then true else false.

Definition size_le {m : nat} (d : nat) (B : Fin m -> Bool) : Bool
  := if dec (subset_size B <= d) then true else false.

Example size_is_le_values
  : (npatterns 4 (size_is 2), npatterns 4 (size_le 1)) = (6, 5)
  := idpath.

Lemma subset_size_snoc {k : nat} (B : Fin k -> Bool) (b : Bool)
  : subset_size (fin_snoc B b) = subset_size B + bool_nat b.
Proof.
  reflexivity.
Qed.

Lemma size_is_snoc_false {m : nat} (i : nat) (B : Fin m -> Bool)
  : size_is i (fin_snoc B false) = size_is i B.
Proof.
  unfold size_is. rewrite subset_size_snoc. cbn. rewrite nat_add_zero_r.
  reflexivity.
Qed.

Lemma subset_size_snoc_true {m : nat} (B : Fin m -> Bool)
  : subset_size (fin_snoc B true) = S (subset_size B).
Proof.
  rewrite subset_size_snoc. exact (nat_add_succ_r _ 0 @ ap S (nat_add_zero_r _)).
Qed.

Lemma size_is_snoc_true {m : nat} (i : nat) (B : Fin m -> Bool)
  : size_is (S i) (fin_snoc B true) = size_is i B.
Proof.
  unfold size_is. rewrite subset_size_snoc_true.
  destruct (dec (S (subset_size B) = S i)) as [p | n],
    (dec (subset_size B = i)) as [q | r]; try reflexivity.
  - elim (r (path_nat_succ _ _ p)).
  - elim (n (ap S q)).
Qed.

Lemma size_is_snoc_true_zero {m : nat} (B : Fin m -> Bool)
  : size_is 0 (fin_snoc B true) = false.
Proof.
  unfold size_is. rewrite subset_size_snoc_true.
  destruct (dec (S (subset_size B) = 0)) as [p | n]; [| reflexivity].
  elim (neq_nat_zero_succ _ p^).
Qed.

(** The subsets of size [i] of [m] points number [C(m, i)]. *)
Theorem count_size (m i : nat) : npatterns m (size_is i) = nat_choose m i.
Proof.
  induction m as [| m IH] in i |- *.
  - destruct i; reflexivity.
  - change (npatterns m (fun B => size_is i (fin_snoc B false))
            + npatterns m (fun B => size_is i (fin_snoc B true))
            = nat_choose (S m) i).
    rewrite (npatterns_ext m _ _ (size_is_snoc_false i)), IH.
    destruct i as [| i].
    + rewrite (npatterns_ext m _ _ size_is_snoc_true_zero), npatterns_false.
      rewrite nat_add_zero_r, !nat_choose_zero_r. reflexivity.
    + rewrite (npatterns_ext m _ _ (size_is_snoc_true i)), IH.
      rewrite nat_choose_succ. apply nat_add_comm.
Qed.

Lemma size_le_zero {m : nat} (B : Fin m -> Bool) : size_le 0 B = size_is 0 B.
Proof.
  unfold size_le, size_is.
  destruct (dec (subset_size B <= 0)) as [p | n],
    (dec (subset_size B = 0)) as [q | r]; try reflexivity.
  - elim (r (path_zero_leq_zero_r _ p)).
  - rewrite q in n. elim (n (leq_refl 0)).
Qed.

Lemma size_le_succ {m : nat} (d : nat) (B : Fin m -> Bool)
  : size_le (S d) B = orb (size_le d B) (size_is (S d) B).
Proof.
  unfold size_le, size_is.
  destruct (dec (subset_size B <= S d)) as [p | n],
    (dec (subset_size B <= d)) as [q | r],
    (dec (subset_size B = S d)) as [s | t]; try reflexivity.
  - destruct (leq_succ_dichotomy p) as [s | q]; [elim (t s) | elim (r q)].
  - elim (n (leq_succ_r q)).
  - elim (n (leq_succ_r q)).
  - rewrite s in n. elim (n (leq_refl _)).
Qed.

Lemma size_le_is_disjoint {m : nat} (d : nat) (B : Fin m -> Bool)
  : andb (size_le d B) (size_is (S d) B) = false.
Proof.
  unfold size_le, size_is.
  destruct (dec (subset_size B <= d)) as [q | r],
    (dec (subset_size B = S d)) as [s | t]; try reflexivity.
  rewrite s in q. elim (lt_irrefl d q).
Qed.

(** The subsets of at most [d] of [m] points number
    [sum_{i <= d} C(m, i)]. *)
Theorem count_size_le (m d : nat)
  : npatterns m (size_le d) = sum_range (nat_choose m) (S d).
Proof.
  induction d as [| d IH].
  - rewrite (npatterns_ext m _ _ size_le_zero). exact (count_size m 0).
  - change (npatterns m (size_le (S d))
            = sum_range (nat_choose m) (S d) + nat_choose m (S d)).
    rewrite <- IH, <- (count_size m (S d)), npatterns_or_and.
    rewrite (npatterns_ext m _ _ (size_le_is_disjoint d)), npatterns_false.
    rewrite nat_add_zero_r. exact (npatterns_ext m _ _ (size_le_succ d)).
Qed.
