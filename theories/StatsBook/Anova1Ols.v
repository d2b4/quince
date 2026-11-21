(** Ordinary least squares for one-way analysis of variance: the
    group means minimise the residual sum of squares when every group
    is non-empty.
    StatProofBook P369 (anova1-ols), which finds the estimates by setting
    the derivatives to zero. This file shows, over lists of reals, that
    the group means are a minimiser; that they are the only one is
    `StatsBook/Anova1OlsUnique`.

    Source: StatProofBook P369 (anova1-ols), "Ordinary least squares for one-way analysis of variance", Joram Soch, 2022-11-06,
    https://statproofbook.github.io/P/anova1-ols.
    Layer: StatsBook.
    Provenance: StatProofBook; module P369 (anova1-ols); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 56 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's minimising property, not uniqueness); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory Operations Notations.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.StatsBook Require Import StatsLibList MeanMinimizesSse.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The residual sum of squares of the groups about their parameters,
    paired by Hierarchy/List's [list_map2]; unequal lengths truncate. *)
Definition rss (groups : list (list R)) (mus : list R) : R
  := list_sum (list_map2 (fun g mu => sse mu g) (fun _ => nil) (fun _ => nil) groups mus).

(** The OLS estimates: the list of group means. *)
Definition optimal_mus `{lem : ExcludedMiddle} `{ua : Univalence}
  (groups : list (list R)) : list R := list_map mean groups.

Example rss_nil : rss nil nil = 0 := idpath.
Example optimal_mus_nil `{lem : ExcludedMiddle} `{ua : Univalence}
  : optimal_mus nil = nil := idpath.

Theorem anova1_ols_minimizes_rss `{lem : ExcludedMiddle} `{ua : Univalence}
  (groups : list (list R)) (mus : list R)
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
