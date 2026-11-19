(** F-test for main effects in two-way analysis of variance: the mean
    squares of the two factors and of the residuals, the F-statistics
    F_A = MS_A / MS_res and F_B = MS_B / MS_res, and the form of the
    factor sums of squares as a multiple of the squared deviations of
    the row and column means.
    StatProofBook P372 (anova2-fme), whose theorem is that under the
    two-way normal model F_A ~ F(a - 1, n - ab) and F_B ~ F(b - 1, n - ab)
    under the null hypotheses for the main effects. This file defines
    the mean squares and the two statistics for balanced data (n
    replicates in every cell) and states the factor sums of squares in
    their form; no normal model and no distribution.

    Source: StatProofBook P372 (anova2-fme), "F-test for main effect in
    two-way analysis of variance", Joram Soch, 2022-11-10,
    https://statproofbook.github.io/P/anova2-fme. The data is indexed
    by three natural numbers, the page's y_ijk.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the statistics of the stated theorem, defined); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibRange Anova2Means Anova2Pss.
Local Open Scope hierarchy_scope.

Section TwoWayF.

  (** The mean squares: each sum of squares over its degrees of
      freedom, a - 1, b - 1 and a b (n - 1). *)
  Definition ms_a `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R) : R := ss_a a b n y / (INR a - 1).
  Definition ms_b `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R) : R := ss_b a b n y / (INR b - 1).
  Definition ms_res `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R)
      : R := ss_res a b n y / (INR a * INR b * (INR n - 1)).

  Definition F_a `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R) : R := ms_a a b n y / (ms_res a b n y).
  Definition F_b `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R) : R := ms_b a b n y / (ms_res a b n y).

  (** The factor sums of squares in the form the F-statistics use. *)
  Lemma ss_a_balanced_form `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R)
    : ss_a a b n y
      = INR b * INR n * sum_range (fun i => (row_mean b n y i - grand_mean a b n y)
                                            * (row_mean b n y i - grand_mean a b n y)) a.
  Proof. reflexivity. Qed.

  Lemma ss_b_balanced_form `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b n : nat) (y : nat -> nat -> nat -> R)
    : ss_b a b n y
      = INR a * INR n * sum_range (fun j => (col_mean a n y j - grand_mean a b n y)
                                            * (col_mean a n y j - grand_mean a b n y)) b.
  Proof. reflexivity. Qed.

End TwoWayF.

Example F_a_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b n : nat) (y : nat -> nat -> nat -> R)
  : F_a a b n y = ms_a a b n y / ms_res a b n y := idpath.
Example F_b_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b n : nat) (y : nat -> nat -> nat -> R)
  : F_b a b n y = ms_b a b n y / ms_res a b n y := idpath.
Example ms_res_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b n : nat) (y : nat -> nat -> nat -> R)
  : ms_res a b n y = ss_res a b n y / (INR a * INR b * (INR n - 1)) := idpath.
