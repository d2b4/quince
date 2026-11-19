(** F-test for the main effect in one-way analysis of variance: the
    sum-of-squares identity behind it. For non-empty groups the total
    sum of squares about the overall mean is the within-group plus the
    between-group sum of squares.
    StatProofBook P370 (anova1-f), whose theorem is that the F statistic
    follows F(k-1, n-k) under the null hypothesis of the one-way normal
    model, and whose proof splits the standardised total about the common
    mean in three terms. This file proves only the two-term partition
    about the overall mean, over lists of reals: no normal model, no F
    statistic and no distribution.

    Source: StatProofBook P370 (anova1-f), "F-test for main effect in one-way analysis of variance", Joram Soch, 2022-11-06,
    https://statproofbook.github.io/P/anova1-f.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    an identity behind the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory Operations Notations.
From Quince.Combinatorics Require Import ListSum ListSumMap ListConcat.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.StatsBook Require Import StatsLibList.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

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

End Classical.
