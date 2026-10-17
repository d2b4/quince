(** F-test for the main effect in one-way analysis of variance: the
    sum-of-squares identity behind it. For non-empty groups the total
    sum of squares about the overall mean is the within-group plus the
    between-group sum of squares.
    StatProofBook P370 (anova1-f).

    Source: StatProofBook P370 (anova1-f), "F-test for main effect in one-way analysis of variance", Joram Soch, 2022-11-06,
    https://statproofbook.github.io/P/anova1-f.
    Layer: StatsBook.
    Dependencies: Combinatorics/ListSum, ListSumMap, ListConcat; Reals/Axioms,
    Ring, Order, Inequalities; StatsBook/StatsLibList.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing.
From Quince.Combinatorics Require Import ListSum ListSumMap ListConcat.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibList.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** Each group's sum of squares about a constant decomposes about its
    mean. *)
Lemma list_sum_sse_shift (groups : list (list R)) (c : R)
  : (forall g, InList g groups -> (0 < length g)%nat)
    -> list_sum (list_map (fun g => sse c g) groups)
       = list_sum (list_map (fun g => sse (mean g) g
                                      + INR (length g) * (c - mean g) * (c - mean g)) groups).
Proof.
  intro Hpos. exact (list_sum_map_ext _ _ groups (fun g i => sse_decomp_mean g c (Hpos g i))).
Qed.

Theorem anova1_sum_of_squares (groups : list (list R))
  : (forall g, InList g groups -> (0 < length g)%nat)
    -> total_ss groups = within_ss groups + between_ss groups.
Proof.
  intro Hpos. unfold total_ss.
  refine (sse_concat _ _ @ list_sum_sse_shift groups _ Hpos @ _).
  exact (list_sum_map_plus (fun g => sse (mean g) g)
           (fun g => INR (length g) * (overall_mean groups - mean g)
                     * (overall_mean groups - mean g)) groups).
Qed.
