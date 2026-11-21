(** Ordinary least squares for simple linear regression, from data.
    For data [(xᵢ, yᵢ)] of size [n], given as [x y : nat -> R] read at
    [0, ..., n - 1], the residual sum of squares of the line
    [β₀ + β₁ x] is [RSS(β₀, β₁) = Σᵢ (yᵢ - β₀ - β₁ xᵢ)²] ([slr_rss]).
    With StatsBook/CorrSampZ's sample means [x̄], [ȳ] ([smean]) and
    unbiased variance [s_x²] ([svar_unb]), and D/cov-samp's unbiased
    sample covariance [s_xy] ([scov]), P271's estimates are
    [β̂₁ = s_xy / s_x²] ([slr_slope_hat]) and [β̂₀ = ȳ - β̂₁ x̄]
    ([slr_icpt_hat]). P271 finds them by setting the derivatives of the
    RSS to zero; this file proves instead that they minimise it, and are
    the only minimiser, through the decomposition
    [RSS(β₀, β₁) = RSS(β̂₀, β̂₁) + Σᵢ (xᵢ - x̄)² (β₁ - β̂₁)² + n (ȳ - β₀ - β₁ x̄)²]
    ([slr_rss_decomp]), as StatsBook/Anova1OlsUnique does for the group
    means: [slr_ols_min] and [slr_ols_unique]. P271's last step,
    [β̂₁ = Σᵢ (xᵢ - x̄)(yᵢ - ȳ) / Σᵢ (xᵢ - x̄)²], is [slr_slope_hat_dev].
    For these estimates it also proves P275, the fitted line through
    [(x̄, ȳ)] ([slr_comp_data]), and P279, [r_xy = (s_x / s_y) β̂₁]
    ([slr_corr_data]), which StatsBook/SlrComp and SlrCorr prove with
    the estimates as hypotheses. The theorems assume [1 < n] and that
    [x] is not constant ([0 < Σᵢ (xᵢ - x̄)²]), which the pages' divisions
    need, and P279 that [y] is not constant. The model's normal noise,
    on which P271 states the theorem, is not used: the minimisation is of
    the data's RSS alone, and the estimates' variances (P273) are not
    proved here.

    Source: StatProofBook P271 (slr-ols), "Ordinary least squares for
    simple linear regression", Joram Soch, 2021-10-27,
    https://statproofbook.github.io/P/slr-ols; P275 (slr-comp), "The
    regression line goes through the center of mass point", Joram Soch,
    2021-10-27, https://statproofbook.github.io/P/slr-comp; P279
    (slr-corr), "Relationship between correlation coefficient and slope
    estimate in simple linear regression", Joram Soch, 2021-10-27,
    https://statproofbook.github.io/P/slr-corr; with D/cov-samp ("Sample
    covariance"), read at commit c93146bf.

    Contents:
    1. The residual sum of squares and the estimates
    2. The decomposition of the residual sum of squares
    3. The estimates the unique minimiser
    4. The line through the means, and the correlation

    Layer: StatsBook.

    Provenance: StatProofBook; module P271 (slr-ols), with P275 (slr-comp),
    P279 (slr-corr), D/cov-samp; commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 111 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorems); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Derived.
From Quince.Analysis Require Import Sqrt.
From Quince.StatsBook Require Import StatsLibRange CorrSampZ.
Local Open Scope hierarchy_scope.

(** * 1. The residual sum of squares and the estimates *)

(** D/rss for the line [β₀ + β₁ x]. *)
Definition slr_rss (b0 b1 : R) (x y : nat -> R) (n : nat) : R
  := sum_range (fun i => (y i - b0 - b1 * x i) * (y i - b0 - b1 * x i)) n.

Example slr_rss_zero (b0 b1 : R) (x y : nat -> R) : slr_rss b0 b1 x y 0 = 0
  := idpath.

(** D/cov-samp: the unbiased sample covariance [s_xy]. *)
Definition scov `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : nat -> R) (n : nat) : R := dev_sp x y n / (INR n - 1).

Example scov_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : scov x y n = dev_sp x y n / (INR n - 1) := idpath.

(** P271's slope estimate [β̂₁ = s_xy / s_x²]. *)
Definition slr_slope_hat `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat) : R
  := scov x y n / svar_unb x n.

Example slr_slope_hat_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : slr_slope_hat x y n = scov x y n / svar_unb x n := idpath.

(** P271's intercept estimate [β̂₀ = ȳ - β̂₁ x̄]. *)
Definition slr_icpt_hat `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat) : R
  := smean y n - slr_slope_hat x y n * smean x n.

Example slr_icpt_hat_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : slr_icpt_hat x y n = smean y n - slr_slope_hat x y n * smean x n := idpath.

(** P271's last step: [β̂₁ = Σᵢ (xᵢ - x̄)(yᵢ - ȳ) / Σᵢ (xᵢ - x̄)²]. *)
Lemma slr_slope_hat_dev `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n -> slr_slope_hat x y n = dev_sp x y n / dev_ss x n.
Proof.
  intros h hx. pose proof (INR_pred_pos n h) as hp.
  unfold slr_slope_hat, scov, svar_unb. cfield_lra.
Qed.

(** * 2. The decomposition of the residual sum of squares *)

(** The RSS about any centres [mx], [my], by induction on [n]. *)
Lemma slr_rss_expand `{ua : Univalence} (b0 b1 mx my : R) (x y : nat -> R) (n : nat)
  : slr_rss b0 b1 x y n
    = sum_range (fun i => (y i - my) * (y i - my)) n
      - 2 * b1 * sum_range (fun i => (x i - mx) * (y i - my)) n
      + b1 * b1 * sum_range (fun i => (x i - mx) * (x i - mx)) n
      + 2 * (my - b0 - b1 * mx)
          * (sum_range (fun i => y i - my) n - b1 * sum_range (fun i => x i - mx) n)
      + INR n * (my - b0 - b1 * mx) * (my - b0 - b1 * mx).
Proof.
  unfold slr_rss. induction n as [| n IH].
  - cbn. cring_paths.
  - rewrite !sum_range_succ, IH, StatsLibList.INR_S. cring_paths.
Qed.

(** The same about the sample means, where the centred sums vanish. *)
Lemma slr_rss_means `{lem : ExcludedMiddle} `{ua : Univalence}
  (b0 b1 : R) (x y : nat -> R) (n : nat)
  : (0 < n)%nat
    -> slr_rss b0 b1 x y n
       = dev_ss y n - 2 * b1 * dev_sp x y n + b1 * b1 * dev_ss x n
         + INR n * (smean y n - b0 - b1 * smean x n) * (smean y n - b0 - b1 * smean x n).
Proof.
  intro h. rewrite (slr_rss_expand b0 b1 (smean x n) (smean y n)), !dev_ss_sum.
  unfold dev_sp. rewrite (range_centered_zero x n h), (range_centered_zero y n h).
  cring_paths.
Qed.

Theorem slr_rss_decomp `{lem : ExcludedMiddle} `{ua : Univalence}
  (b0 b1 : R) (x y : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n
    -> slr_rss b0 b1 x y n
       = slr_rss (slr_icpt_hat x y n) (slr_slope_hat x y n) x y n
         + dev_ss x n * (b1 - slr_slope_hat x y n) * (b1 - slr_slope_hat x y n)
         + INR n * (smean y n - b0 - b1 * smean x n) * (smean y n - b0 - b1 * smean x n).
Proof.
  intros h hx. assert (h0 : (0 < n)%nat) by exact (leq_trans _ h).
  rewrite !(slr_rss_means _ _ x y n h0), (slr_slope_hat_dev x y n h hx).
  unfold slr_icpt_hat. rewrite (slr_slope_hat_dev x y n h hx). cfield_lra.
Qed.

(** * 3. The estimates the unique minimiser *)

(** P271: the estimates minimise the RSS. *)
Theorem slr_ols_min `{lem : ExcludedMiddle} `{ua : Univalence}
  (b0 b1 : R) (x y : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n
    -> slr_rss (slr_icpt_hat x y n) (slr_slope_hat x y n) x y n ≤ slr_rss b0 b1 x y n.
Proof.
  intros h hx. rewrite (slr_rss_decomp b0 b1 x y n h hx).
  refine (Rle_trans _ _ _ (Rle_plus_nonneg _ _ _) (Rle_plus_nonneg _ _ _)).
  - rewrite <- Rmult_assoc. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hx) (Rle_0_sqr _)).
  - rewrite <- Rmult_assoc. exact (Rmult_le_pos _ _ (INR_nonneg n) (Rle_0_sqr _)).
Qed.

(** No other parameters reach the minimum. *)
Theorem slr_ols_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (b0 b1 : R) (x y : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n
    -> slr_rss b0 b1 x y n ≤ slr_rss (slr_icpt_hat x y n) (slr_slope_hat x y n) x y n
    -> (b0 = slr_icpt_hat x y n) * (b1 = slr_slope_hat x y n).
Proof.
  intros h hx hle. pose proof (INR_pos n (leq_trans _ h)) as hn.
  pose proof (slr_rss_decomp b0 b1 x y n h hx) as e.
  pose proof (slr_ols_min b0 b1 x y n h hx) as hge.
  set (d := b1 - slr_slope_hat x y n) in *.
  set (c := smean y n - b0 - b1 * smean x n) in *.
  assert (DA : 0 ≤ dev_ss x n * d * d).
  { rewrite <- Rmult_assoc. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hx) (Rle_0_sqr _)). }
  assert (DB : 0 ≤ INR n * c * c).
  { rewrite <- Rmult_assoc. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hn) (Rle_0_sqr _)). }
  assert (hs : dev_ss x n * d * d + INR n * c * c = 0).
  { refine (_ @ ap (fun s => s - slr_rss (slr_icpt_hat x y n) (slr_slope_hat x y n) x y n)
                   (e^ @ Rle_antisym _ _ hle hge) @ _); cring_paths. }
  pose proof (OrderedSquares.nonneg_plus_zero_l _ _ DA DB hs) as EA.
  pose proof (OrderedSquares.nonneg_plus_zero_r _ _ DA DB hs) as EB.
  assert (hd : d = 0).
  { apply OrderedSquares.square_zero.
    refine (_ @ ap (fun s => / dev_ss x n * s) EA @ _); cfield_lra. }
  assert (hc : c = 0).
  { apply OrderedSquares.square_zero.
    refine (_ @ ap (fun s => / INR n * s) EB @ _); cfield_lra. }
  assert (hb1 : b1 = slr_slope_hat x y n).
  { refine (_ @ ap (fun s => s + slr_slope_hat x y n) hd @ _); unfold d; cring_paths. }
  split.
  - unfold slr_icpt_hat. rewrite <- hb1.
    refine (_ @ ap (fun s => smean y n - b1 * smean x n - s) hc @ _); unfold c; cring_paths.
  - exact hb1.
Qed.

(** * 4. The line through the means, and the correlation *)

(** P275: the fitted line passes through [(x̄, ȳ)]. *)
Theorem slr_comp_data `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : slr_icpt_hat x y n + slr_slope_hat x y n * smean x n = smean y n.
Proof.
  unfold slr_icpt_hat. cring_paths.
Qed.

(** P279: [r_xy = (s_x / s_y) β̂₁]. *)
Theorem slr_corr_data `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n -> 0 < dev_ss y n
    -> corr_samp x y n = ssd x n / ssd y n * slr_slope_hat x y n.
Proof.
  intros h hx hy. pose proof (INR_pred_pos n h) as hp.
  pose proof (sqrt_lt_pos _ (Rdiv_pos _ _ hx hp)) as sx.
  pose proof (sqrt_lt_pos _ (Rdiv_pos _ _ hy hp)) as sy.
  pose proof (sqrt_lt_pos _ hp) as sn.
  rewrite (slr_slope_hat_dev x y n h hx).
  unfold corr_samp. rewrite (sqrt_dev_ss x n h hx), (sqrt_dev_ss y n h hy).
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hx hp))) as ex.
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hp)) as en.
  unfold ssd, svar_unb in *.
  set (r := sqrt (INR n - 1)) in *. set (u := sqrt (dev_ss x n / (INR n - 1))) in *.
  set (v := sqrt (dev_ss y n / (INR n - 1))) in *.
  assert (ed : dev_ss x n = r * r * (u * u)) by (rewrite ex, en; cfield_lra).
  rewrite ed. cfield_lra.
Qed.
