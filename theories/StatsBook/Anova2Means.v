(** The means of balanced two-way data: for observations y i j k with
    i < a levels of factor A, j < b levels of factor B and k < n
    replicates, the cell, row, column and grand totals and means, and
    the four identities between them (the cell means of a row sum to b
    times the row mean, of a column to a times the column mean; the row
    means sum to a times the grand mean, the column means to b times).

    Source: StatProofBook, definitions shared by P372 (anova2-fme) and
    P379 (anova2-pss); no single page. The data is indexed by three
    natural numbers, the pages' y_ijk, in place of the nested lists of
    the Stdlib proof kept outside the repository.
    Layer: StatsBook.
    Provenance: StatProofBook; module (shared library); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 65 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Archimedean.
From Quince.StatsBook Require Import StatsLibRange.
Local Open Scope hierarchy_scope.

(** * 1. Totals and means *)

Section TwoWayMeans.
  Context (a b n : nat) (y : nat -> nat -> nat -> R).

  Definition cell_total (i j : nat) : R := sum_range (y i j) n.
  Definition cell_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (i j : nat) : R := range_mean (y i j) n.
  Definition row_total (i : nat) : R := sum_range (fun j => cell_total i j) b.
  Definition row_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : R := row_total i / (INR b * INR n).
  Definition col_total (j : nat) : R := sum_range (fun i => cell_total i j) a.
  Definition col_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) : R := col_total j / (INR a * INR n).
  Definition grand_total : R := sum_range (fun i => row_total i) a.
  Definition grand_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := grand_total / (INR a * INR b * INR n).

End TwoWayMeans.

Example cell_total_O (y : nat -> nat -> nat -> R) (i j : nat) : cell_total O y i j = 0 := idpath.
Example cell_mean_O `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : nat -> nat -> nat -> R) (i j : nat) : cell_mean O y i j = 0 / 0 := idpath.
Example row_total_O (n : nat) (y : nat -> nat -> nat -> R) (i : nat) : row_total O n y i = 0 := idpath.
Example col_total_O (n : nat) (y : nat -> nat -> nat -> R) (j : nat) : col_total O n y j = 0 := idpath.
Example grand_total_O (b n : nat) (y : nat -> nat -> nat -> R) : grand_total O b n y = 0 := idpath.
Example grand_mean_O `{lem : ExcludedMiddle} `{ua : Univalence}
    (b n : nat) (y : nat -> nat -> nat -> R)
  : grand_mean O b n y = 0 / (0 * INR b * INR n) := idpath.

(** * 2. The mean identities *)

Section TwoWayMeanIdentities.
  Context (a b n : nat) (y : nat -> nat -> nat -> R)
    (Ha : (0 < a)%nat) (Hb : (0 < b)%nat) (Hn : (0 < n)%nat).

  Let HINRa `{ua : Univalence} : 0 < INR a := INR_pos a Ha.
  Let HINRb `{ua : Univalence} : 0 < INR b := INR_pos b Hb.
  Let HINRn `{ua : Univalence} : 0 < INR n := INR_pos n Hn.

  Lemma sum_cell_means_row `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat)
    : sum_range (fun j => cell_mean n y i j) b = INR b * row_mean b n y i.
  Proof.
    pose proof HINRb. pose proof HINRn.
    refine (fold_range_ext _ _ _ (fun j => cell_total n y i j / INR n) b
              (fun _ _ => range_mean_sum _ _) @ _).
    unfold row_mean, row_total, cell_total.
    refine ((sum_range_mult_r (/ INR n) (fun j => sum_range (y i j) n) b)^ @ _). cfield_lra.
  Qed.

  Lemma sum_cell_means_col `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat)
    : sum_range (fun i => cell_mean n y i j) a = INR a * col_mean a n y j.
  Proof.
    pose proof HINRa. pose proof HINRn.
    refine (fold_range_ext _ _ _ (fun i => cell_total n y i j / INR n) a
              (fun _ _ => range_mean_sum _ _) @ _).
    unfold col_mean, col_total, cell_total.
    refine ((sum_range_mult_r (/ INR n) (fun i => sum_range (y i j) n) a)^ @ _). cfield_lra.
  Qed.

  Lemma sum_row_means `{lem : ExcludedMiddle} `{ua : Univalence}
    : sum_range (fun i => row_mean b n y i) a = INR a * grand_mean a b n y.
  Proof.
    pose proof HINRa. pose proof HINRb. pose proof HINRn.
    unfold row_mean, grand_mean, grand_total.
    refine ((sum_range_mult_r (/ (INR b * INR n)) (fun i => row_total b n y i) a)^ @ _).
    cfield_lra.
  Qed.

  Lemma sum_col_means `{lem : ExcludedMiddle} `{ua : Univalence}
    : sum_range (fun j => col_mean a n y j) b = INR b * grand_mean a b n y.
  Proof.
    pose proof HINRa. pose proof HINRb. pose proof HINRn.
    unfold col_mean, grand_mean, grand_total, col_total, row_total.
    refine ((sum_range_mult_r (/ (INR a * INR n))
               (fun j => sum_range (fun i => cell_total n y i j) a) b)^ @ _).
    refine (ap (fun w => w * / (INR a * INR n))
              (fold_range_swap (fun i j => cell_total n y i j) a b)^ @ _).
    unfold sum_range. cfield_lra.
  Qed.

End TwoWayMeanIdentities.
