(** The F-statistic in terms of the OLS estimates in one-way analysis
    of variance: the sums-of-squares form of F equals the form written
    with the group means and the OLS residual sum of squares, over
    lists of reals.
    StatProofBook P377 (anova1-fols), part 1 only: its part 2, F in the
    OLS estimates of the reparametrized model, is
    `StatsBook/Anova1FolsRepara`.

    Source: StatProofBook P377 (anova1-fols), "F-statistic in terms of ordinary least squares estimates in one-way analysis of variance", Joram Soch, 2022-11-15,
    https://statproofbook.github.io/P/anova1-fols.
    Layer: StatsBook.
    Provenance: StatProofBook; module P377 (anova1-fols); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 79 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    part 1 of the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory Operations Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap ListConcat.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibList Anova1Ols.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The residual sum of squares at the OLS estimates is the within-group
    sum of squares. *)
Lemma rss_optimal_eq_within_ss `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R))
  : rss groups (optimal_mus groups) = within_ss groups.
Proof.
  induction groups as [| g gs IH]; [reflexivity |].
  exact (ap (plus (sse (mean g) g)) IH).
Qed.

(** F from the ANOVA table: the between and within mean squares. *)
Definition F_stat_ss `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R)) : R
  := (between_ss groups / (INR (length groups) - 1))
     / (within_ss groups / (INR (length (list_concat groups)) - INR (length groups))).

(** F from the OLS estimates: the group means and the residual sum of
    squares. *)
Definition F_stat_ols `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R)) : R
  := (list_sum (list_map (fun g => INR (length g)
                                   * ((mean g - overall_mean groups)
                                      * (mean g - overall_mean groups))) groups)
      / (INR (length groups) - 1))
     / (rss groups (optimal_mus groups)
        / (INR (length (list_concat groups)) - INR (length groups))).

Example F_stat_ss_nil `{lem : ExcludedMiddle} `{ua : Univalence}
  : F_stat_ss nil = 0 / (0 - 1) / (0 / (0 - 0)) := idpath.
Example F_stat_ols_nil `{lem : ExcludedMiddle} `{ua : Univalence}
  : F_stat_ols nil = 0 / (0 - 1) / (0 / (0 - 0)) := idpath.

Theorem anova1_f_eq_ols `{lem : ExcludedMiddle} `{ua : Univalence}
  (groups : list (list R)) : F_stat_ss groups = F_stat_ols groups.
Proof.
  unfold F_stat_ss, F_stat_ols. rewrite rss_optimal_eq_within_ss. unfold between_ss.
  refine (ap (fun w => w / (INR (length groups) - 1)
                       / (within_ss groups
                          / (INR (length (list_concat groups)) - INR (length groups))))
            (list_sum_map_ext _ _ groups (fun g _ => _))).
  cring_paths.
Qed.
