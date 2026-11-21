(** The positive and negative parts of a real. [pos_part y] is
    [Rmax y 0] and [neg_part y] is [pos_part (- y)], so both are
    non-negative, [y] is their difference, neither exceeds [|y|], and
    [neg_part y] is [(|y| - y) / 2].

    Original; Folland, *Real Analysis*, section 2.1 (the positive and
    negative parts of a function), for the statements.

    Contents:
    1. The two parts
    2. Their laws

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.

Local Open Scope hierarchy_scope.

(** * 1. The two parts *)

Definition pos_part `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : R := Rmax y 0.

Definition neg_part `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : R := pos_part (- y).

Example neg_part_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) : neg_part y = Rmax (- y) 0 := idpath.

Example pos_part_one `{lem : ExcludedMiddle} `{ua : Univalence}
  : pos_part 1 = 1 := Rmax_left 1 0 (Rlt_le_incl 0 1 Rlt_0_1).

(** * 2. Their laws *)

Lemma pos_part_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : 0 ≤ pos_part y.
Proof. exact (Rmax_r y 0). Qed.

Lemma neg_part_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : 0 ≤ neg_part y.
Proof. exact (pos_part_nonneg (- y)). Qed.

Lemma pos_part_of_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (h : 0 ≤ y) : pos_part y = y.
Proof. exact (Rmax_left y 0 h). Qed.

Lemma pos_part_of_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (h : y ≤ 0) : pos_part y = 0.
Proof. exact (Rmax_right y 0 h). Qed.

Lemma pos_part_neg_part `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) : pos_part y = y + neg_part y.
Proof.
  unfold neg_part. destruct (Rle_lt_dec 0 y) as [l | l].
  - rewrite (pos_part_of_nonneg y l), (pos_part_of_nonpos (- y) (Ropp_le_0 y l)). cring_paths.
  - pose proof (Rlt_le_incl _ _ l) as l'.
    rewrite (pos_part_of_nonpos y l'), (pos_part_of_nonneg (- y) (Ropp_0_le y l')). cring_paths.
Qed.

Lemma pos_part_minus_neg_part `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) : pos_part y - neg_part y = y.
Proof. rewrite (pos_part_neg_part y). cring_paths. Qed.

Lemma pos_part_abs `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : Rabs (pos_part y) ≤ Rabs y.
Proof.
  destruct (Rle_lt_dec 0 y) as [l | l].
  - rewrite (pos_part_of_nonneg y l). exact (Rle_refl _).
  - rewrite (pos_part_of_nonpos y (Rlt_le_incl _ _ l)), Rabs_R0. exact (Rabs_pos y).
Qed.

Lemma neg_part_abs `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : Rabs (neg_part y) ≤ Rabs y.
Proof. unfold neg_part. rewrite <- (Rabs_Ropp y). exact (pos_part_abs (- y)). Qed.

Lemma neg_part_half `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) : neg_part y = / 2 * (Rabs y + - y).
Proof.
  unfold neg_part. destruct (Rle_lt_dec 0 y) as [l | l].
  - rewrite (Rabs_pos_eq _ l), (pos_part_of_nonpos _ (Ropp_le_0 y l)). cring_paths.
  - pose proof (Rlt_le_incl _ _ l) as l'.
    rewrite (Rabs_left _ l), (pos_part_of_nonneg _ (Ropp_0_le y l')).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.
