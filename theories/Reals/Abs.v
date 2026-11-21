(** The absolute value of a real, by the sign: its value on each sign,
    non-negativity, [x ≤ |x|], invariance under the opposite and under
    swapping a difference, the two-sided bounds [Rabs_def1],
    [Rabs_def2] and [Rabs_le], positivity off zero, and idempotence.
    Products and the triangle inequalities are AbsTriangle.v.

    Original. The statements follow Rocq Stdlib's Rbasic_fun.v in name
    where a name exists there; nothing is copied, the proofs are
    written against Axioms.v.

    Contents:
    1. [Rabs] and its value on each sign
    2. Bounds
    3. Zero and positivity
    4. Example

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
Local Open Scope hierarchy_scope.

(** * 1. [Rabs] and its value on each sign *)

Definition Rabs `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R :=
  match Rle_lt_dec 0 x with
  | inl _ => x
  | inr _ => - x
  end.

Lemma Rabs_pos_eq `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ x -> Rabs x = x.
Proof.
  intro H. unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p].
  - reflexivity.
  - exact (Empty_rec (Rlt_not_le x 0 p H)).
Qed.

Definition Rabs_right `{lem : ExcludedMiddle} `{ua : Univalence} := Rabs_pos_eq.

Lemma Rabs_left `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x < 0 -> Rabs x = - x.
Proof.
  intro H. unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p].
  - exact (Empty_rec (Rlt_not_le x 0 H p)).
  - reflexivity.
Qed.

Lemma Rabs_R0 `{lem : ExcludedMiddle} `{ua : Univalence} : Rabs 0 = 0.
Proof. exact (Rabs_pos_eq 0 (Rle_refl 0)). Qed.

Lemma Rabs_R1 `{lem : ExcludedMiddle} `{ua : Univalence} : Rabs 1 = 1.
Proof. exact (Rabs_pos_eq 1 (Rlt_le_incl 0 1 Rlt_0_1)). Qed.

Lemma Rabs_left1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x ≤ 0 -> Rabs x = - x.
Proof.
  intros [H | e].
  - exact (Rabs_left x H).
  - exact (ap Rabs e @ Rabs_R0 @ Ropp_0^ @ ap Ropp e^).
Qed.

Lemma Rabs_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ Rabs x.
Proof.
  unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p].
  - exact p.
  - exact (Rlt_le_incl 0 (- x) (Ropp_lt_0 x p)).
Qed.

Lemma Rle_abs `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x ≤ Rabs x.
Proof.
  unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p].
  - exact (Rle_refl x).
  - exact (Rlt_le_incl x (- x) (Rlt_trans x 0 (- x) p (Ropp_lt_0 x p))).
Qed.

Lemma Rabs_Ropp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rabs (- x) = Rabs x.
Proof.
  destruct (Rle_lt_dec 0 x) as [p | p].
  - exact (Rabs_left1 (- x) (Ropp_le_0 x p) @ Ropp_involutive x @ (Rabs_pos_eq x p)^).
  - exact (Rabs_pos_eq (- x) (Rlt_le_incl 0 (- x) (Ropp_lt_0 x p)) @ (Rabs_left x p)^).
Qed.

Lemma Rabs_minus_sym `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : Rabs (x - y) = Rabs (y - x).
Proof. refine ((Rabs_Ropp (x - y))^ @ ap Rabs _). cring_paths. Qed.

(** * 2. Bounds *)

Lemma Rabs_def1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (x a : R) : x < a -> - a < x -> Rabs x < a.
Proof.
  intros H1 H2. unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p].
  - exact H1.
  - exact (Rlt_rewrite_r (Ropp_involutive a) (Ropp_lt_contravar (- a) x H2)).
Qed.

Lemma Rabs_def2 `{lem : ExcludedMiddle} `{ua : Univalence}
  (x a : R) : Rabs x < a -> (x < a) * (- a < x).
Proof.
  unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p]; intro H.
  - exact (H, Rlt_le_trans (- a) 0 x (Ropp_0_lt a (Rle_lt_trans 0 x a p H)) p).
  - exact (Rlt_trans x 0 a p (Rle_lt_trans 0 (- x) a (Rlt_le_incl 0 (- x) (Ropp_lt_0 x p)) H),
           Rlt_rewrite_r (Ropp_involutive x) (Ropp_lt_contravar (- x) a H)).
Qed.

Lemma Rabs_le `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) : - b ≤ a -> a ≤ b -> Rabs a ≤ b.
Proof.
  intros H1 H2. unfold Rabs. destruct (Rle_lt_dec 0 a) as [p | p].
  - exact H2.
  - exact (Rle_rewrite_r (Ropp_involutive b) (Ropp_le_contravar (- b) a H1)).
Qed.

(** * 3. Zero and positivity *)

Lemma Rabs_pos_lt `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x <> 0 -> 0 < Rabs x.
Proof.
  intro H. unfold Rabs. destruct (Rle_lt_dec 0 x) as [[p | e] | p].
  - exact p.
  - exact (Empty_rec (H e^)).
  - exact (Ropp_lt_0 x p).
Qed.

Lemma Rabs_no_R0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x <> 0 -> Rabs x <> 0.
Proof. intros H e. exact (Rlt_irrefl 0 (Rlt_rewrite_r e (Rabs_pos_lt x H))). Qed.

Lemma Rabs_eq_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rabs x = 0 -> x = 0.
Proof.
  unfold Rabs. destruct (Rle_lt_dec 0 x) as [p | p]; intro e.
  - exact e.
  - exact (Ropp_eq_0 x e).
Qed.

Lemma Rabs_Rabsolu `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rabs (Rabs x) = Rabs x.
Proof. exact (Rabs_pos_eq (Rabs x) (Rabs_pos x)). Qed.

(** * 4. Example *)

Example Rabs_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : Rabs (- (1 : R)) = 1 := Rabs_Ropp one @ Rabs_R1.
