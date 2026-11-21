(** The F-statistic against the constant-only model, and R² through F.
    D/fstat defines the F-statistic comparing a linear regression [m₁]
    with [p] regressors against a null model [m₀] with [p₀] regressors
    on the same [n] observations,
    [F = ((RSS₀ - RSS)/(p - p₀)) / (RSS/(n - p))] ([fstat_cmp]). P442
    takes for [m₀] the model with the constant regressor [1ₙ] alone;
    its least-squares fit is the data's mean, the unique minimiser of
    the residual sum of squares about a constant
    (StatsBook/MeanMinimizesSse's [mean_minimizes_sse] and
    [sse_eq_mean]), so [RSS₀] is D/tss's total
    sum of squares ([tss], [const_rss_tss]) and [F] is
    StatsBook/FstatRsq's [fstat] ([fstat_cmp_const]). Part 2 of P442's
    theorem, its converse [R² = 1 - 1/(F (p-1)/(n-p) + 1)], is
    [rsq_fstat] for [F] written through [R²] and [rsq_fstat_ss] for [F]
    and [R²] through [TSS] and [RSS]; [rsq_fstat_data] states it for
    data [y] against the constant-only model. The full model's [RSS] is
    a real number, as in P442's proof: no design matrix or estimate of
    [β] is modelled, and neither is the normal noise. The theorems
    assume [0 < TSS], [0 < RSS], [p < n] and [1 < p] (for [rsq_fstat],
    [R² < 1]), which the page leaves implicit in its divisions.

    Source: StatProofBook P442 (fstat-rsq), "Relationship between
    F-statistic and R²", Joram Soch, 2024-03-15,
    https://statproofbook.github.io/P/fstat-rsq, part 2 of the theorem
    and the proof's first paragraph; with D/fstat ("F-statistic", D196),
    D/tss ("Total sum of squares", D37) and D/rss ("Residual sum of
    squares", D39), read at commit c93146bf. Part 1 is
    StatsBook/FstatRsq. The proof is not the page's chain of
    rearrangements: [field] closes it.

    Contents:
    1. The F-statistic and the total sum of squares
    2. The constant-only model
    3. R² through F

    Layer: StatsBook.

    Provenance: StatProofBook; module P442 (fstat-rsq), part 2, with D/fstat,
    D/tss, D/rss; commit c93146bfb023d90e0f1037d48b88bf354e87494a; 23 upstream
    lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Derived.
From Quince.StatsBook Require Import StatsLibList StatsLibRatios FstatRsq
  MeanMinimizesSse.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The F-statistic and the total sum of squares *)

(** D/fstat: the F-statistic of a model with [p] regressors and
    residual sum of squares [RSS] against a null model with [p0]
    regressors and residual sum of squares [RSS0], on [n] observations. *)
Definition fstat_cmp `{lem : ExcludedMiddle} `{ua : Univalence} (RSS0 RSS n p0 p : R) : R
  := ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p)).

Example fstat_cmp_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (RSS0 RSS n p0 p : R)
  : fstat_cmp RSS0 RSS n p0 p = ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p))
  := idpath.

(** D/tss: the sum of squared deviations of the data from their mean. *)
Definition tss `{lem : ExcludedMiddle} `{ua : Univalence} (y : list R) : R := sse (mean y) y.

Example tss_nil `{lem : ExcludedMiddle} `{ua : Univalence} : tss nil = 0 := idpath.

(** The data [1, 3] have mean [2] and total sum of squares [2]. *)
Example tss_one_three `{lem : ExcludedMiddle} `{ua : Univalence}
  : tss (1 :: (1 + 1 + 1) :: nil) = 1 + 1.
Proof.
  unfold tss, sse, mean. cbn. cfield_paths.
  apply Rlt_neq. rewrite Rplus_0_r. exact Rlt_0_2.
Qed.

(** * 2. The constant-only model *)

(** So the constant-only model's residual sum of squares, at its
    least-squares estimate, is the total sum of squares. *)
Lemma const_rss_tss `{lem : ExcludedMiddle} `{ua : Univalence} (y : list R) (b0 : R)
  : (0 < length y)%nat
    -> (forall c, sse b0 y <= sse c y) -> sse b0 y = tss y.
Proof.
  intros h hmin. apply Rle_antisym; [ exact (hmin (mean y)) | ].
  exact (mean_minimizes_sse y b0 h).
Qed.

(** With [p0 = 1] and [RSS0 = TSS], D/fstat's statistic is the [F] of
    StatsBook/FstatRsq. *)
Lemma fstat_cmp_const `{lem : ExcludedMiddle} `{ua : Univalence} (TSS RSS n p : R)
  : fstat_cmp TSS RSS n 1 p = fstat TSS RSS n p.
Proof. reflexivity. Qed.

(** * 3. R² through F *)

(** P442, part 2, for [F] written through [R²]. *)
Theorem rsq_fstat `{lem : ExcludedMiddle} `{ua : Univalence} (R2 n p : R)
  : R2 < 1 -> 0 < n - p -> 0 < p - 1
    -> R2 = 1 - 1 / (fstat_from_rsq R2 n p * ((p - 1) / (n - p)) + 1).
Proof.
  intros h1 hnp hp. unfold fstat_from_rsq.
  pose proof (Rlt_minus_pos _ _ h1) as h2.
  assert (e : R2 / (p - 1) / ((1 - R2) / (n - p)) * ((p - 1) / (n - p)) + 1
              = 1 / (1 - R2)) by cfield_lra.
  rewrite e. cfield_lra.
Qed.

(** P442, part 2, for [F] and [R²] through [TSS] and [RSS]. *)
Theorem rsq_fstat_ss `{lem : ExcludedMiddle} `{ua : Univalence} (TSS RSS n p : R)
  : 0 < TSS -> 0 < RSS -> 0 < n - p -> 0 < p - 1
    -> rsq TSS RSS = 1 - 1 / (fstat TSS RSS n p * ((p - 1) / (n - p)) + 1).
Proof.
  intros hT hR hnp hp. rewrite (fstat_rsq TSS RSS n p hT hR hnp hp).
  apply rsq_fstat; [ | exact hnp | exact hp ].
  unfold rsq. apply Rminus_lt_self. exact (Rdiv_pos _ _ hR hT).
Qed.

(** P442, part 2, for data [y], a full
    model with [p] regressors and residual sum of squares [RSS], and
    the constant-only model as the null model. *)
Theorem rsq_fstat_data `{lem : ExcludedMiddle} `{ua : Univalence} (y : list R) (RSS p : R)
  : 0 < tss y -> 0 < RSS -> 0 < INR (length y) - p -> 0 < p - 1
    -> rsq (tss y) RSS
       = 1 - 1 / (fstat_cmp (tss y) RSS (INR (length y)) 1 p
                  * ((p - 1) / (INR (length y) - p)) + 1).
Proof.
  intros hT hR hnp hp. rewrite fstat_cmp_const.
  exact (rsq_fstat_ss (tss y) RSS (INR (length y)) p hT hR hnp hp).
Qed.
