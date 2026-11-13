(** The F-statistic against the constant-only model, and R² through F.
    D/fstat defines the F-statistic comparing a linear regression [m₁]
    with [p] regressors against a null model [m₀] with [p₀] regressors
    on the same [n] observations,
    [F = ((RSS₀ - RSS)/(p - p₀)) / (RSS/(n - p))] ([fstat_cmp]). P442
    takes for [m₀] the model with the constant regressor [1ₙ] alone;
    its least-squares fit is the data's mean, the unique minimiser of
    the residual sum of squares about a constant
    ([const_fit_min], [const_fit_unique]), so [RSS₀] is D/tss's total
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

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Derived.
From Quince.StatsBook Require Import StatsLibList StatsLibRatios FstatRsq.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The F-statistic and the total sum of squares *)

(** D/fstat: the F-statistic of a model with [p] regressors and
    residual sum of squares [RSS] against a null model with [p0]
    regressors and residual sum of squares [RSS0], on [n] observations. *)
Definition fstat_cmp (RSS0 RSS n p0 p : R) : R
  := ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p)).

Example fstat_cmp_unfold (RSS0 RSS n p0 p : R)
  : fstat_cmp RSS0 RSS n p0 p = ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p))
  := idpath.

(** D/tss: the sum of squared deviations of the data from their mean. *)
Definition tss (y : list R) : R := sse (mean y) y.

Example tss_nil : tss nil = 0 := idpath.

(** The data [1, 3] have mean [2] and total sum of squares [2]. *)
Example tss_one_three : tss (1 :: (1 + 1 + 1) :: nil) = 1 + 1.
Proof.
  unfold tss, sse, mean. cbn. field_paths.
  apply Rlt_Req_neq'. exact Rlt_0_2.
Qed.

(** * 2. The constant-only model *)

(** The mean minimises the residual sum of squares of the model
    [yᵢ = β₀ + εᵢ] over [β₀]. *)
Lemma const_fit_min (y : list R) (c : R)
  : (0 < length y)%nat -> tss y <= sse c y.
Proof.
  intro h. rewrite (sse_decomp_mean y c h). unfold tss.
  assert (e : sse (mean y) y = sse (mean y) y + 0) by ring_paths.
  refine (transport (fun w => w <= _) e^ _).
  apply Rplus_le_compat; [ exact (Rle_of_eq _ _ idpath) | ].
  assert (e2 : INR (length y) * ((c - mean y) * (c - mean y))
               = INR (length y) * (c - mean y) * (c - mean y)) by ring_paths.
  refine (transport (fun w => 0 <= w) e2 _).
  apply Rmult_le_pos; [ apply INR_nonneg | exact (Rle_0_sqr _) ].
Qed.

(** And it is the only minimiser. *)
Lemma const_fit_unique (y : list R) (c : R)
  : (0 < length y)%nat -> sse c y = tss y -> c = mean y.
Proof.
  intros h e. rewrite (sse_decomp_mean y c h) in e. unfold tss in e.
  pose proof (INR_length_pos y h) as hn.
  set (d := c - mean y) in e. set (n := INR (length y)) in *.
  set (t := sse (mean y) y) in e.
  assert (z : d * d = 0).
  { assert (e3 : d * d = / n * ((t + n * d * d) - t))
      by (field_paths; apply Rlt_Req_neq'; exact hn).
    rewrite e3, e. ring_paths. }
  pose proof (square_zero d z) as z2.
  assert (e4 : c = d + mean y) by (unfold d; ring_paths).
  rewrite e4, z2. ring_paths.
Qed.

(** So the constant-only model's residual sum of squares, at its
    least-squares estimate, is the total sum of squares. *)
Lemma const_rss_tss (y : list R) (b0 : R)
  : (0 < length y)%nat
    -> (forall c, sse b0 y <= sse c y) -> sse b0 y = tss y.
Proof.
  intros h hmin. apply Rle_antisym; [ exact (hmin (mean y)) | ].
  exact (const_fit_min y b0 h).
Qed.

(** With [p0 = 1] and [RSS0 = TSS], D/fstat's statistic is the [F] of
    StatsBook/FstatRsq. *)
Lemma fstat_cmp_const (TSS RSS n p : R)
  : fstat_cmp TSS RSS n 1 p = fstat TSS RSS n p.
Proof. reflexivity. Qed.

(** * 3. R² through F *)

(** P442, part 2, for [F] written through [R²]. *)
Theorem rsq_fstat (R2 n p : R)
  : R2 < 1 -> 0 < n - p -> 0 < p - 1
    -> R2 = 1 - 1 / (fstat_from_rsq R2 n p * ((p - 1) / (n - p)) + 1).
Proof.
  intros h1 hnp hp. unfold fstat_from_rsq. field_paths.
  pose proof (Rlt_minus_pos _ _ h1) as h2. repeat split.
  - apply Rlt_Req_neq'; exact hnp.
  - apply Rlt_Req_neq'; exact h2.
  - apply Rlt_Req_neq'; exact hp.
  - assert (e : R2 + (1 - R2) = 1) by ring_paths. rewrite e.
    apply Rlt_Req_neq'. exact Rlt_0_1.
Qed.

(** P442, part 2, for [F] and [R²] through [TSS] and [RSS]. *)
Theorem rsq_fstat_ss (TSS RSS n p : R)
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
Theorem rsq_fstat_data (y : list R) (RSS p : R)
  : 0 < tss y -> 0 < RSS -> 0 < INR (length y) - p -> 0 < p - 1
    -> rsq (tss y) RSS
       = 1 - 1 / (fstat_cmp (tss y) RSS (INR (length y)) 1 p
                  * ((p - 1) / (INR (length y) - p)) + 1).
Proof.
  intros hT hR hnp hp. rewrite fstat_cmp_const.
  exact (rsq_fstat_ss (tss y) RSS (INR (length y)) p hT hR hnp hp).
Qed.
