(** Ordinary least squares for one-way analysis of variance: the
    parameters minimising the residual sum of squares are the group
    means.
    StatProofBook P369 (anova1-ols).

    Source: StatProofBook P369 (anova1-ols), "Ordinary least squares for one-way analysis of variance", Joram Soch, 2022-11-06,
    https://statproofbook.github.io/P/anova1-ols.
    Layer: StatsBook.
    Dependencies: Combinatorics/ListSum; Reals/Axioms, Ring, Order,
    Inequalities; StatsBook/StatsLibList, MeanMinimizesSse.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibList MeanMinimizesSse.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The residual sum of squares of the groups about their parameters,
    paired by the kernel's [list_map2]; unequal lengths truncate. *)
Definition rss (groups : list (list R)) (mus : list R) : R
  := list_sum (list_map2 (fun g mu => sse mu g) (fun _ => nil) (fun _ => nil) groups mus).

(** The OLS estimates: the list of group means. *)
Definition optimal_mus (groups : list (list R)) : list R := list_map mean groups.

Example rss_nil : rss nil nil = 0 := idpath.
Example optimal_mus_nil : optimal_mus nil = nil := idpath.

Theorem anova1_ols_minimizes_rss (groups : list (list R)) (mus : list R)
  : length groups = length mus
    -> (forall g, InList g groups -> (0 < length g)%nat)
    -> rss groups (optimal_mus groups) ≤ rss groups mus.
Proof.
  revert mus; induction groups as [| g gs IH]; intros [| mu mus] Hlen Hpos.
  - exact (Rle_refl _).
  - inversion Hlen.
  - inversion Hlen.
  - change (sse (mean g) g + rss gs (optimal_mus gs) ≤ sse mu g + rss gs mus).
    exact (Rplus_le_compat _ _ _ _ (mean_minimizes_sse g mu (Hpos g (inl idpath)))
             (IH mus (path_nat_succ _ _ Hlen) (fun g' i => Hpos g' (inr i)))).
Qed.
