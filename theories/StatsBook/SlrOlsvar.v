(** Variance of the parameter estimates for simple linear regression.
    StatProofBook P273 (slr-olsvar), whose theorem is
    Var(beta1_hat) = sigma^2 / ((n-1) s_x^2) and
    Var(beta0_hat) = (x^T x / n) sigma^2 / ((n-1) s_x^2) for the OLS
    estimates of a simple linear regression with independent normal
    noise. This file models no random variable: the estimates are the
    linear combinations of the observations with the weights of P273's
    proof, the variance of such a combination of independent
    observations of variance sigma^2 is the definition sigma^2 sum w_i^2
    ([variance_of_linear_comb]), and (n-1) s_x^2 is written s_xx, the
    sum of squares of the regressors about their mean. What is proved is
    that these sums are sigma^2 / s_xx and sigma^2 sum x_i^2 / (n s_xx).

    Source: StatProofBook P273 (slr-olsvar), "Variance of parameter estimates for simple linear regression", Joram Soch, 2021-10-27,
    https://statproofbook.github.io/P/slr-olsvar.
    Layer: StatsBook.
    Provenance: StatProofBook; module P273 (slr-olsvar); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 190 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's algebra); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory Operations Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap ListMap2.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.StatsBook Require Import StatsLibList.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The variance of a linear combination of independent observations of
    variance sigma^2, taken as the definition sigma^2 sum w_i^2. *)
Definition variance_of_linear_comb (weights : list R) (sigma2 : R) : R
  := sigma2 * list_sum (list_map (fun w => w * w) weights).

(** The OLS slope as a linear combination of the observations. *)
Definition ols_slope_weights `{lem : ExcludedMiddle} `{ua : Univalence} (x : list R) : list R
  := list_map (fun xi => (xi - mean x) / sse (mean x) x) x.

(** The OLS intercept as a linear combination of the observations. *)
Definition ols_intercept_weights `{lem : ExcludedMiddle} `{ua : Univalence} (x : list R) : list R
  := list_map2 (fun _ ci => 1 / INR (length x) - mean x * ci)
       (fun _ => nil) (fun _ => nil) x (ols_slope_weights x).

Example variance_of_linear_comb_nil (s : R) : variance_of_linear_comb nil s = s * 0 := idpath.
Example ols_slope_weights_nil `{lem : ExcludedMiddle} `{ua : Univalence}
    : ols_slope_weights nil = nil := idpath.
Example ols_intercept_weights_nil `{lem : ExcludedMiddle} `{ua : Univalence}
    : ols_intercept_weights nil = nil := idpath.

Section OLSVariance.
  Context (x : list R) (Hlen : (0 < length x)%nat).

  Let Hn `{ua : Univalence} : 0 < INR (length x) := INR_length_pos x Hlen.

  (** The slope weights sum to zero. *)
  Lemma ols_slope_weights_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      : list_sum (ols_slope_weights x) = 0.
  Proof.
    unfold ols_slope_weights.
    refine (list_sum_map_ext _ (fun xi => / sse (mean x) x * (xi - mean x)) x
              (fun xi _ => _) @ _); [cring_paths |].
    refine (list_sum_map_mult_l _ _ x @ _).
    rewrite (list_sum_centered_zero x Hlen). cring_paths.
  Qed.

  (** The squared slope weights sum to 1 / s_xx. *)
  Lemma ols_slope_weights_sum_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      (Hsxx : sse (mean x) x <> 0)
    : list_sum (list_map (fun w => w * w) (ols_slope_weights x)) = 1 / sse (mean x) x.
  Proof.
    unfold ols_slope_weights. rewrite <- list_map_compose.
    refine (list_sum_map_ext _
              (fun xi => (/ sse (mean x) x * / sse (mean x) x) * ((xi - mean x) * (xi - mean x)))
              x (fun xi _ => _) @ _); [cring_paths |].
    refine (list_sum_map_mult_l _ _ x @ _).
    change (list_sum (list_map (fun xi => (xi - mean x) * (xi - mean x)) x))
      with (sse (mean x) x).
    cfield_paths. exact Hsxx.
  Qed.

  Theorem var_beta1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (Hsxx : sse (mean x) x <> 0) (sigma2 : R)
    : variance_of_linear_comb (ols_slope_weights x) sigma2 = sigma2 / sse (mean x) x.
  Proof.
    unfold variance_of_linear_comb. rewrite (ols_slope_weights_sum_sq Hsxx). cfield_paths. exact Hsxx.
  Qed.

  (** The sum of the squared regressors in terms of s_xx and the mean. *)
  Lemma sum_sq_regressors `{lem : ExcludedMiddle} `{ua : Univalence}
    : list_sum (list_map (fun xi => xi * xi) x)
      = sse (mean x) x + INR (length x) * (0 - mean x) * (0 - mean x).
  Proof.
    refine (_ @ sse_decomp_mean x 0 Hlen). unfold sse.
    refine (list_sum_map_ext _ _ x (fun xi _ => _)). cring_paths.
  Qed.

  Theorem var_beta0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (Hsxx : sse (mean x) x <> 0) (sigma2 : R)
    : variance_of_linear_comb (ols_intercept_weights x) sigma2
      = sigma2 * list_sum (list_map (fun xi => xi * xi) x)
        / (INR (length x) * sse (mean x) x).
  Proof.
    pose proof Hn.
    unfold variance_of_linear_comb, ols_intercept_weights.
    rewrite (list_map2_snd _ _ _ (length_list_map _ _)^), <- list_map_compose.
    refine (ap (mult sigma2)
              (list_sum_map_ext _
                 (fun ci => one / INR (length x) * (one / INR (length x))
                            + ((- (one + one) * (one / INR (length x)) * mean x) * ci
                               + (mean x * mean x) * (ci * ci)))
                 _ (fun ci _ => _)) @ _); [cring_paths |].
    rewrite list_sum_map_plus, list_sum_map_plus, list_sum_map_const,
      list_sum_map_mult_l, list_sum_map_mult_l, length_list_map,
      (list_map_id idmap _ (fun _ _ => idpath)).
    fold (ols_slope_weights x).
    rewrite ols_slope_weights_sum, (ols_slope_weights_sum_sq Hsxx), <- INR_of_nat,
      sum_sq_regressors.
    cfield_lra.
  Qed.
End OLSVariance.
