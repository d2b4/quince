(** Partition of sums of squares in two-way analysis of variance: for
    balanced data y i j k (i < a, j < b, k < n) the total sum of squares
    about the grand mean is the sum of the factor A, factor B,
    interaction and residual sums of squares,
    SS_tot = SS_A + SS_B + SS_AB + SS_res.
    StatProofBook P379 (anova2-pss).

    Source: StatProofBook P379 (anova2-pss), "Partition of sums of
    squares in two-way analysis of variance", Joram Soch, 2022-11-16,
    https://statproofbook.github.io/P/anova2-pss. The data is indexed
    by three natural numbers, the page's y_ijk, in place of the nested
    lists of the Stdlib proof kept outside the repository.
    Layer: StatsBook.
    Provenance: StatProofBook; module P379 (anova2-pss); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 606 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Archimedean.
From Quince.StatsBook Require Import StatsLibRange Anova2Means.
Local Open Scope hierarchy_scope.

(** * 1. Deviations and sums of squares *)

Section TwoWaySS.
  Context (a b n : nat) (y : nat -> nat -> nat -> R).

  (** The deviations of the row, column and cell means. *)
  Definition dev_a `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : R := row_mean b n y i - grand_mean a b n y.
  Definition dev_b `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) : R := col_mean a n y j - grand_mean a b n y.
  Definition dev_ab `{lem : ExcludedMiddle} `{ua : Univalence} (i j : nat) : R
    := cell_mean n y i j - row_mean b n y i - col_mean a n y j + grand_mean a b n y.

  Definition ss_tot `{lem : ExcludedMiddle} `{ua : Univalence} : R
    := sum_range (fun i => sum_range (fun j => range_sse (grand_mean a b n y) (y i j) n) b) a.
  Definition ss_res `{lem : ExcludedMiddle} `{ua : Univalence} : R
    := sum_range (fun i => sum_range (fun j => range_sse (cell_mean n y i j) (y i j) n) b) a.
  Definition ss_a `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := INR b * INR n * sum_range (fun i => dev_a i * dev_a i) a.
  Definition ss_b `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := INR a * INR n * sum_range (fun j => dev_b j * dev_b j) b.
  Definition ss_ab `{lem : ExcludedMiddle} `{ua : Univalence} : R
    := INR n * sum_range (fun i => sum_range (fun j => dev_ab i j * dev_ab i j) b) a.

End TwoWaySS.

Example dev_a_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b n : nat) (y : nat -> nat -> nat -> R) (i : nat)
  : dev_a a b n y i = row_mean b n y i - grand_mean a b n y := idpath.
Example ss_tot_O `{lem : ExcludedMiddle} `{ua : Univalence}
    (b n : nat) (y : nat -> nat -> nat -> R) : ss_tot O b n y = 0 := idpath.
Example ss_res_O `{lem : ExcludedMiddle} `{ua : Univalence}
    (b n : nat) (y : nat -> nat -> nat -> R) : ss_res O b n y = 0 := idpath.
Example ss_a_O `{lem : ExcludedMiddle} `{ua : Univalence}
    (b n : nat) (y : nat -> nat -> nat -> R) : ss_a O b n y = INR b * INR n * 0 := idpath.
Example ss_ab_O `{lem : ExcludedMiddle} `{ua : Univalence}
    (b n : nat) (y : nat -> nat -> nat -> R) : ss_ab O b n y = INR n * 0 := idpath.

(** * 2. The partition *)

Section TwoWayPartition.
  Context (a b n : nat) (y : nat -> nat -> nat -> R)
    (Ha : (0 < a)%nat) (Hb : (0 < b)%nat) (Hn : (0 < n)%nat).

  Local Notation gm := (grand_mean a b n y).
  Local Notation P := (dev_a a b n y).
  Local Notation Q := (dev_b a b n y).
  Local Notation S := (dev_ab a b n y).

  (** Each cell's sum of squares about the grand mean decomposes about
      the cell mean. *)
  Lemma cell_decomp `{lem : ExcludedMiddle} `{ua : Univalence} (i j : nat)
    : range_sse gm (y i j) n
      = range_sse (cell_mean n y i j) (y i j) n
        + INR n * ((cell_mean n y i j - gm) * (cell_mean n y i j - gm)).
  Proof.
    refine (range_sse_decomp_mean (y i j) n gm Hn @ _). unfold cell_mean. cring_paths.
  Qed.

  Lemma ss_tot_decomp `{lem : ExcludedMiddle} `{ua : Univalence}
    : ss_tot a b n y
      = ss_res a b n y
        + INR n * sum_range (fun i => sum_range (fun j =>
            (cell_mean n y i j - gm) * (cell_mean n y i j - gm)) b) a.
  Proof.
    unfold ss_tot, ss_res.
    refine (sum_range2_ext _ _ a b (fun i j _ _ => cell_decomp i j) @ _).
    refine (sum_range2_plus _ _ a b @ ap (plus _) _).
    exact (sum_range2_mult_l (INR n) _ a b).
  Qed.

  (** The deviations sum to zero along each index. *)
  Lemma sum_dev_a `{lem : ExcludedMiddle} `{ua : Univalence} : sum_range (fun i => P i) a = 0.
  Proof.
    unfold dev_a. refine (sum_range_minus_const (fun i => row_mean b n y i) gm a @ _).
    rewrite (sum_row_means a b n y Ha Hb Hn), <- INR_of_nat. cring_paths.
  Qed.

  Lemma sum_dev_b `{lem : ExcludedMiddle} `{ua : Univalence} : sum_range (fun j => Q j) b = 0.
  Proof.
    unfold dev_b. refine (sum_range_minus_const (fun j => col_mean a n y j) gm b @ _).
    rewrite (sum_col_means a b n y Ha Hb Hn), <- INR_of_nat. cring_paths.
  Qed.

  Lemma sum_dev_ab_row `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : sum_range (fun j => S i j) b = 0.
  Proof.
    refine (fold_range_ext _ _ _
              (fun j => (cell_mean n y i j - col_mean a n y j) + (gm - row_mean b n y i)) b
              (fun j _ => _) @ _); [unfold dev_ab; cring_paths |].
    refine (fold_range_op _ _ b @ ap011 plus (sum_range_minus _ _ b) (sum_range_const _ b) @ _).
    rewrite (sum_cell_means_row b n y Hb Hn i), (sum_col_means a b n y Ha Hb Hn),
      <- INR_of_nat.
    cring_paths.
  Qed.

  Lemma sum_dev_ab_col `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) : sum_range (fun i => S i j) a = 0.
  Proof.
    refine (fold_range_ext _ _ _
              (fun i => (cell_mean n y i j - row_mean b n y i) + (gm - col_mean a n y j)) a
              (fun i _ => _) @ _); [unfold dev_ab; cring_paths |].
    refine (fold_range_op _ _ a @ ap011 plus (sum_range_minus _ _ a) (sum_range_const _ a) @ _).
    rewrite (sum_cell_means_col a n y Ha Hn j), (sum_row_means a b n y Ha Hb Hn),
      <- INR_of_nat.
    cring_paths.
  Qed.

  (** The squared deviations and the cross terms. *)
  Lemma sum_PP `{lem : ExcludedMiddle} `{ua : Univalence}
      : sum_range (fun i => sum_range (fun j => P i * P i) b) a
                 = INR b * sum_range (fun i => P i * P i) a.
  Proof. exact (sum_range2_const_inner (fun i => P i * P i) a b). Qed.

  Lemma sum_QQ `{lem : ExcludedMiddle} `{ua : Univalence}
      : sum_range (fun i => sum_range (fun j => Q j * Q j) b) a
                 = INR a * sum_range (fun j => Q j * Q j) b.
  Proof.
    exact (fold_range_swap _ a b @ sum_range2_const_inner (fun j => Q j * Q j) b a).
  Qed.

  Lemma sum_PQ `{lem : ExcludedMiddle} `{ua : Univalence}
      : sum_range (fun i => sum_range (fun j => P i * Q j) b) a = 0.
  Proof. refine (sum_range2_factor _ _ a b @ _). rewrite sum_dev_a. cring_paths. Qed.

  Lemma sum_PS `{lem : ExcludedMiddle} `{ua : Univalence}
      : sum_range (fun i => sum_range (fun j => P i * S i j) b) a = 0.
  Proof.
    refine (fold_range_ext _ _ _ (fun _ => 0) a (fun i _ => _) @ _).
    - refine ((sum_range_mult_l (P i) (fun j => S i j) b)^ @ _).
      rewrite sum_dev_ab_row. cring_paths.
    - refine (sum_range_const 0 a @ _). cring_paths.
  Qed.

  Lemma sum_QS `{lem : ExcludedMiddle} `{ua : Univalence}
      : sum_range (fun i => sum_range (fun j => Q j * S i j) b) a = 0.
  Proof.
    refine (fold_range_swap _ a b @ fold_range_ext _ _ _ (fun _ => 0) b (fun j _ => _) @ _).
    - refine ((sum_range_mult_l (Q j) (fun i => S i j) a)^ @ _).
      rewrite sum_dev_ab_col. cring_paths.
    - refine (sum_range_const 0 b @ _). cring_paths.
  Qed.

  (** The deviation of a cell mean splits into the three deviations. *)
  Lemma cell_dev_split `{lem : ExcludedMiddle} `{ua : Univalence} (i j : nat)
    : (cell_mean n y i j - gm) * (cell_mean n y i j - gm)
      = P i * P i + Q j * Q j + S i j * S i j
        + 2 * (P i * Q j) + 2 * (P i * S i j) + 2 * (Q j * S i j).
  Proof. unfold dev_a, dev_b, dev_ab. cring_paths. Qed.

  Theorem anova2_sum_of_squares `{lem : ExcludedMiddle} `{ua : Univalence}
    : ss_tot a b n y = ss_a a b n y + ss_b a b n y + ss_ab a b n y + ss_res a b n y.
  Proof.
    rewrite ss_tot_decomp.
    rewrite (sum_range2_ext _ _ a b (fun i j _ _ => cell_dev_split i j)).
    rewrite sum_range2_plus, sum_range2_plus, sum_range2_plus, sum_range2_plus,
      sum_range2_plus, sum_range2_mult_l, sum_range2_mult_l, sum_range2_mult_l,
      sum_PP, sum_QQ, sum_PQ, sum_PS, sum_QS.
    unfold ss_a, ss_b, ss_ab. cring_paths.
  Qed.

End TwoWayPartition.
