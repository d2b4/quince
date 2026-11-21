(** The F-statistic in terms of the OLS estimates of reparametrized
    one-way analysis of variance: the sums-of-squares form of F equals
    the form written with `μ̂ = ȳ`, `δ̂ᵢ = ȳᵢ - ȳ` and the residuals
    `yᵢⱼ - μ̂ - δ̂ᵢ`, over lists of reals.
    StatProofBook P377 (anova1-fols), part 2; part 1 is
    `StatsBook/Anova1Fols`. The page takes the estimates from P375
    (anova1-repara), which derives them from the reparametrized model
    `yᵢⱼ = μ + δᵢ + εᵢⱼ`; this file defines them by those formulas, as the
    page uses them, and does not formalise P375's derivation.

    Source: StatProofBook P377 (anova1-fols), "F-statistic in terms of ordinary least squares estimates in one-way analysis of variance", Joram Soch, 2022-11-15,
    https://statproofbook.github.io/P/anova1-fols.
    Layer: StatsBook.
    Provenance: StatProofBook; module P377 (anova1-fols), part 2; commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 76 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    part 2 of the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap ListConcat.
From Quince.Reals Require Import Axioms.
From Quince.StatsBook Require Import StatsLibList Anova1Fols.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** P375's estimate of the grand mean `μ`: the mean of all values. *)
Definition mu_hat `{lem : ExcludedMiddle} `{ua : Univalence}
  (groups : list (list R)) : R := overall_mean groups.

(** P375's estimate of the effect `δᵢ` of the group `g`: its mean less
    the grand mean. *)
Definition delta_hat `{lem : ExcludedMiddle} `{ua : Univalence}
  (groups : list (list R)) (g : list R) : R
  := mean g - overall_mean groups.

Example mu_hat_nil `{lem : ExcludedMiddle} `{ua : Univalence} : mu_hat nil = 0 / 0 := idpath.
Example delta_hat_nil `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : list R) : delta_hat nil g = mean g - 0 / 0 := idpath.

(** The reparametrized fit of a group is the group's mean, P369's
    estimate. *)
Lemma mu_hat_plus_delta_hat `{lem : ExcludedMiddle} `{ua : Univalence}
  (groups : list (list R)) (g : list R)
  : mu_hat groups + delta_hat groups g = mean g.
Proof. unfold mu_hat, delta_hat. cring_paths. Qed.

(** The residual sum of squares of the reparametrized fit,
    `Σᵢ Σⱼ (yᵢⱼ - μ̂ - δ̂ᵢ)²`. *)
Definition rss_repara `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R)) : R
  := list_sum (list_map (fun g => list_sum (list_map
       (fun y => (y - mu_hat groups - delta_hat groups g)
                 * (y - mu_hat groups - delta_hat groups g)) g)) groups).

(** F from the reparametrized estimates, P377's (anova1-fols-v2). *)
Definition F_stat_repara `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R)) : R
  := (list_sum (list_map (fun g => INR (length g)
                                   * (delta_hat groups g * delta_hat groups g)) groups)
      / (INR (length groups) - 1))
     / (rss_repara groups
        / (INR (length (list_concat groups)) - INR (length groups))).

Example rss_repara_nil `{lem : ExcludedMiddle} `{ua : Univalence} : rss_repara nil = 0 := idpath.
Example F_stat_repara_nil `{lem : ExcludedMiddle} `{ua : Univalence}
  : F_stat_repara nil = 0 / (0 - 1) / (0 / (0 - 0)) := idpath.

(** The reparametrized residual sum of squares is the within-group sum
    of squares. *)
Lemma rss_repara_eq_within_ss `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R))
  : rss_repara groups = within_ss groups.
Proof.
  unfold rss_repara, within_ss.
  refine (list_sum_map_ext _ _ groups (fun g _ => _)).
  unfold sse. refine (list_sum_map_ext _ _ g (fun y _ => _)).
  unfold mu_hat, delta_hat. cring_paths.
Qed.

(** P377, part 2: F in the reparametrized estimates is F from the
    ANOVA table. *)
Theorem anova1_f_eq_repara `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R))
  : F_stat_ss groups = F_stat_repara groups.
Proof.
  unfold F_stat_ss, F_stat_repara. rewrite rss_repara_eq_within_ss. unfold between_ss.
  refine (ap (fun w => w / (INR (length groups) - 1)
                       / (within_ss groups
                          / (INR (length (list_concat groups)) - INR (length groups))))
            (list_sum_map_ext _ _ groups (fun g _ => _))).
  unfold delta_hat. cring_paths.
Qed.

(** With part 1, the two OLS forms of F agree. *)
Corollary anova1_f_ols_eq_repara `{lem : ExcludedMiddle} `{ua : Univalence} (groups : list (list R))
  : F_stat_ols groups = F_stat_repara groups.
Proof. exact ((anova1_f_eq_ols groups)^ @ anova1_f_eq_repara groups). Qed.
