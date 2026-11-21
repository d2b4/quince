(** The sample correlation coefficient in terms of standard scores.
    For samples [x] and [y] of size [n], given as [x y : nat -> R] read
    at [0, ..., n - 1], D/corr-samp defines the sample correlation
    [r_xy = Σᵢ (xᵢ - x̄)(yᵢ - ȳ) / (√(Σᵢ (xᵢ - x̄)²) √(Σᵢ (yᵢ - ȳ)²))]
    ([corr_samp]), with D/mean-samp's sample mean [x̄] ([smean], which
    is StatsLibRange's [range_mean]).
    D/var-samp's unbiased sample variance is
    [s² = (1/(n - 1)) Σᵢ (xᵢ - x̄)²] ([svar_unb]); its square root
    [s] ([ssd]) gives the standard scores [zᵢ = (xᵢ - x̄)/s]
    ([zscore]). P299's theorem is
    [r_xy = (1/(n - 1)) Σᵢ zᵢ⁽ˣ⁾ zᵢ⁽ʸ⁾] ([corr_samp_z]), through its
    first step [√(Σᵢ (xᵢ - x̄)²) = √(n - 1) s] ([sqrt_dev_ss]). The page
    calls [s_x] and [s_y] the sample variances; they are their square
    roots, the sample standard deviations, as its proof uses them. The
    theorems assume [1 < n] and that neither sample is constant
    ([0 < Σᵢ (xᵢ - x̄)²]), which the page leaves implicit in its
    divisions. StatsBook/CorrZ is the population analogue.

    Source: StatProofBook P299 (corrsamp-z), "Sample correlation in
    terms of standard scores", Joram Soch, 2021-12-14,
    https://statproofbook.github.io/P/corrsamp-z; with D/corr-samp
    ("Sample correlation coefficient"), D/var-samp ("Sample variance")
    and D/mean-samp ("Sample mean"), read at commit c93146bf.

    Contents:
    1. Sample mean, variance and standard deviation
    2. Sample correlation and standard scores
    3. The sample correlation through standard scores

    Layer: StatsBook.

    Provenance: StatProofBook; module P299 (corrsamp-z), with D/corr-samp,
    D/var-samp, D/mean-samp; commit c93146bfb023d90e0f1037d48b88bf354e87494a;
    21 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Derived Archimedean.
From Quince.Analysis Require Import Sqrt.
From Quince.StatsBook Require Import StatsLibRange.
Local Open Scope hierarchy_scope.

(** * 1. Sample mean, variance and standard deviation *)

(** D/mean-samp: the mean of [x 0, ..., x (n - 1)], StatsLibRange's
    [range_mean], so that its lemmas apply. *)
Definition smean `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) (n : nat) : R := range_mean x n.

Example smean_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> R) (n : nat)
  : smean x n = sum_range x n / INR n := range_mean_sum x n.

(** The sum of squared deviations from the sample mean, StatsLibRange's
    [range_sse] about [smean x n]. *)
Definition dev_ss `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) (n : nat) : R := range_sse (smean x n) x n.

Lemma dev_ss_sum `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> R) (n : nat)
  : dev_ss x n = sum_range (fun i => (x i - smean x n) * (x i - smean x n)) n.
Proof. exact (range_sse_sum (smean x n) x n). Qed.

Example dev_ss_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) : dev_ss x 0 = 0 := idpath.

(** D/var-samp: the unbiased sample variance. *)
Definition svar_unb `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) (n : nat) : R := dev_ss x n / (INR n - 1).

Example svar_unb_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> R) (n : nat)
  : svar_unb x n = dev_ss x n / (INR n - 1) := idpath.

(** The sample standard deviation, the square root of [svar_unb]. *)
Definition ssd `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) (n : nat) : R := sqrt (svar_unb x n).

Example ssd_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> R) (n : nat)
  : ssd x n = sqrt (dev_ss x n / (INR n - 1)) := idpath.

(** * 2. Sample correlation and standard scores *)

(** The sum of products of deviations from the sample means. *)
Definition dev_sp `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat) : R
  := sum_range (fun i => (x i - smean x n) * (y i - smean y n)) n.

Example dev_sp_diag `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) (n : nat) : dev_sp x x n = dev_ss x n
  := (dev_ss_sum x n)^.

(** D/corr-samp: the sample correlation coefficient. *)
Definition corr_samp `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat) : R
  := dev_sp x y n / (sqrt (dev_ss x n) * sqrt (dev_ss y n)).

Example corr_samp_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : corr_samp x y n
    = dev_sp x y n / (sqrt (dev_ss x n) * sqrt (dev_ss y n)) := idpath.

(** The standard score of the [i]-th observation. *)
Definition zscore `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : nat -> R) (n i : nat) : R := (x i - smean x n) / ssd x n.

Example zscore_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> R) (n i : nat)
  : zscore x n i = (x i - smean x n) / sqrt (svar_unb x n) := idpath.

(** * 3. The sample correlation through standard scores *)

Lemma INR_pred_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : (1 < n)%nat -> 0 < INR n - 1.
Proof.
  intro h. apply Rlt_minus_pos.
  refine (transport (fun a => a < INR n) _ (INR_lt 1 n h)).
  simpl. cfield_paths.
Qed.

(** P299's first step: [√(Σᵢ (xᵢ - x̄)²) = √(n - 1) s]. *)
Lemma sqrt_dev_ss `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n -> sqrt (dev_ss x n) = sqrt (INR n - 1) * ssd x n.
Proof.
  intros h hd. pose proof (INR_pred_pos n h) as hp. unfold ssd, svar_unb.
  rewrite <- (sqrt_mult _ _ hp (Rdiv_pos _ _ hd hp)). apply ap. cfield_lra.
Qed.

(** P299: [r_xy = (1/(n - 1)) Σᵢ zᵢ⁽ˣ⁾ zᵢ⁽ʸ⁾]. *)
Theorem corr_samp_z `{lem : ExcludedMiddle} `{ua : Univalence} (x y : nat -> R) (n : nat)
  : (1 < n)%nat -> 0 < dev_ss x n -> 0 < dev_ss y n ->
    corr_samp x y n
    = / (INR n - 1) * sum_range (fun i => zscore x n i * zscore y n i) n.
Proof.
  intros h hx hy. pose proof (INR_pred_pos n h) as hp.
  pose proof (sqrt_lt_pos _ (Rdiv_pos _ _ hx hp)) as sx.
  pose proof (sqrt_lt_pos _ (Rdiv_pos _ _ hy hp)) as sy.
  pose proof (sqrt_lt_pos _ hp) as sn.
  unfold corr_samp. rewrite (sqrt_dev_ss x n h hx), (sqrt_dev_ss y n h hy).
  unfold zscore.
  rewrite (sum_range_ext _ (fun i => ((x i - smean x n) * (y i - smean y n))
                                     * / (ssd x n * ssd y n)) n).
  2: { intros i _. unfold ssd, svar_unb in *. cfield_lra. }
  rewrite <- (sum_range_mult_r (/ (ssd x n * ssd y n))
                (fun i => (x i - smean x n) * (y i - smean y n)) n).
  change (sum_range (fun i => (x i - smean x n) * (y i - smean y n)) n)
    with (dev_sp x y n).
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hp)) as e.
  set (r := sqrt (INR n - 1)) in *. rewrite <- e.
  unfold ssd, svar_unb in *. cfield_lra.
Qed.
