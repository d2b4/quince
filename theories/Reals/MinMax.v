(** Maximum and minimum of two reals, by the decidable order: each is a
    bound, is one of its arguments, is commutative, and is the least
    upper bound or greatest lower bound in the non-strict and strict
    senses; the opposite of a maximum is the minimum of the opposites.

    Original. The statements follow Rocq Stdlib's Rbasic_fun.v in name
    where a name exists there; nothing is copied, the proofs are
    written against Axioms.v.

    Contents:
    1. [Rmax]
    2. [Rmin]
    3. Opposites
    4. The maximum of finitely many terms
    5. Examples

    Layer: Reals.
    Dependencies: Axioms, Ring, Order, Inequalities, Hierarchy
    Operations, Notations and RangeSum, HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. [Rmax] *)

Definition Rmax (x y : R) : R :=
  match Rle_lt_dec x y with
  | inl _ => y
  | inr _ => x
  end.

Lemma Rmax_l (x y : R) : x ≤ Rmax x y.
Proof.
  unfold Rmax. destruct (Rle_lt_dec x y) as [p | p].
  - exact p.
  - exact (Rle_refl x).
Qed.

Lemma Rmax_r (x y : R) : y ≤ Rmax x y.
Proof.
  unfold Rmax. destruct (Rle_lt_dec x y) as [p | p].
  - exact (Rle_refl y).
  - exact (Rlt_le_incl y x p).
Qed.

Lemma Rmax_lub (x y z : R) : x ≤ z -> y ≤ z -> Rmax x y ≤ z.
Proof. intros Hx Hy. unfold Rmax. destruct (Rle_lt_dec x y); assumption. Qed.

Lemma Rmax_lub_lt (x y z : R) : x < z -> y < z -> Rmax x y < z.
Proof. intros Hx Hy. unfold Rmax. destruct (Rle_lt_dec x y); assumption. Qed.

Lemma Rmax_right (x y : R) : x ≤ y -> Rmax x y = y.
Proof.
  intro H. unfold Rmax. destruct (Rle_lt_dec x y) as [p | p].
  - reflexivity.
  - exact (Empty_rec (Rlt_not_le y x p H)).
Qed.

Lemma Rmax_left (x y : R) : y ≤ x -> Rmax x y = x.
Proof.
  intro H. unfold Rmax. destruct (Rle_lt_dec x y) as [p | p].
  - exact (Rle_antisym y x H p).
  - reflexivity.
Qed.

Lemma Rmax_comm (x y : R) : Rmax x y = Rmax y x.
Proof.
  exact (Rle_antisym _ _ (Rmax_lub x y _ (Rmax_r y x) (Rmax_l y x))
                         (Rmax_lub y x _ (Rmax_r x y) (Rmax_l x y))).
Qed.

Lemma Rmax_case (P : R -> Type) (x y : R) : P x -> P y -> P (Rmax x y).
Proof. intros Hx Hy. unfold Rmax. destruct (Rle_lt_dec x y); assumption. Defined.

(** * 2. [Rmin] *)

Definition Rmin (x y : R) : R :=
  match Rle_lt_dec x y with
  | inl _ => x
  | inr _ => y
  end.

Lemma Rmin_l (x y : R) : Rmin x y ≤ x.
Proof.
  unfold Rmin. destruct (Rle_lt_dec x y) as [p | p].
  - exact (Rle_refl x).
  - exact (Rlt_le_incl y x p).
Qed.

Lemma Rmin_r (x y : R) : Rmin x y ≤ y.
Proof.
  unfold Rmin. destruct (Rle_lt_dec x y) as [p | p].
  - exact p.
  - exact (Rle_refl y).
Qed.

Lemma Rmin_glb (x y z : R) : z ≤ x -> z ≤ y -> z ≤ Rmin x y.
Proof. intros Hx Hy. unfold Rmin. destruct (Rle_lt_dec x y); assumption. Qed.

Lemma Rmin_glb_lt (x y z : R) : z < x -> z < y -> z < Rmin x y.
Proof. intros Hx Hy. unfold Rmin. destruct (Rle_lt_dec x y); assumption. Qed.

Lemma Rmin_pos (x y : R) : 0 < x -> 0 < y -> 0 < Rmin x y.
Proof. exact (Rmin_glb_lt x y 0). Qed.

Lemma Rmin_left (x y : R) : x ≤ y -> Rmin x y = x.
Proof.
  intro H. unfold Rmin. destruct (Rle_lt_dec x y) as [p | p].
  - reflexivity.
  - exact (Empty_rec (Rlt_not_le y x p H)).
Qed.

Lemma Rmin_right (x y : R) : y ≤ x -> Rmin x y = y.
Proof.
  intro H. unfold Rmin. destruct (Rle_lt_dec x y) as [p | p].
  - exact (Rle_antisym x y p H).
  - reflexivity.
Qed.

Lemma Rmin_comm (x y : R) : Rmin x y = Rmin y x.
Proof.
  exact (Rle_antisym _ _ (Rmin_glb y x _ (Rmin_r x y) (Rmin_l x y))
                         (Rmin_glb x y _ (Rmin_r y x) (Rmin_l y x))).
Qed.

Lemma Rmin_case (P : R -> Type) (x y : R) : P x -> P y -> P (Rmin x y).
Proof. intros Hx Hy. unfold Rmin. destruct (Rle_lt_dec x y); assumption. Defined.

(** * 3. Opposites *)

Lemma Ropp_Rmax (x y : R) : - Rmax x y = Rmin (- x) (- y).
Proof.
  apply Rle_antisym.
  - exact (Rmin_glb _ _ _ (Ropp_le_contravar _ _ (Rmax_l x y))
                          (Ropp_le_contravar _ _ (Rmax_r x y))).
  - refine (Rle_rewrite_l (Ropp_involutive _) (Ropp_le_contravar _ _ (Rmax_lub x y _ _ _))).
    + exact (Rle_rewrite_l (Ropp_involutive x) (Ropp_le_contravar _ _ (Rmin_l (- x) (- y)))).
    + exact (Rle_rewrite_l (Ropp_involutive y) (Ropp_le_contravar _ _ (Rmin_r (- x) (- y)))).
Qed.

Lemma Ropp_Rmin (x y : R) : - Rmin x y = Rmax (- x) (- y).
Proof.
  apply Rle_antisym.
  - refine (Rle_rewrite_r (Ropp_involutive _) (Ropp_le_contravar _ _ (Rmin_glb x y _ _ _))).
    + exact (Rle_rewrite_r (Ropp_involutive x) (Ropp_le_contravar _ _ (Rmax_l (- x) (- y)))).
    + exact (Rle_rewrite_r (Ropp_involutive y) (Ropp_le_contravar _ _ (Rmax_r (- x) (- y)))).
  - exact (Rmax_lub _ _ _ (Ropp_le_contravar _ _ (Rmin_l x y))
                          (Ropp_le_contravar _ _ (Rmin_r x y))).
Qed.

(** * 4. The maximum of finitely many terms *)

(** Each term below [N] is bounded by the fold of [Rmax] over the
    range; the limits of Analysis/ bound a convergent sequence by it. *)
Lemma fold_range_Rmax_le (f : nat -> R) (N n : nat) (p : (n < N)%nat)
  : f n ≤ fold_range Rmax 0 f N.
Proof.
  induction p as [| m p IH].
  - exact (Rmax_r _ _).
  - exact (Rle_trans _ _ _ IH (Rmax_l _ _)).
Qed.

(** * 5. Examples *)

Example Rmax_example : Rmax 0 1 = 1 := Rmax_right 0 1 (Rlt_le_incl 0 1 Rlt_0_1).

Example Rmin_example : Rmin 0 1 = 0 := Rmin_left 0 1 (Rlt_le_incl 0 1 Rlt_0_1).
