(** The first consequences of the axioms of Reals/Axioms, derived
    rather than assumed: the right unit and inverse laws of addition
    and the right unit law of multiplication; the non-strict order
    [Rle], defined as [(Rlt x y) + (x = y)], a proposition; and its
    reflexivity, antisymmetry and transitivity, its mixed transitivity
    with [Rlt], its decision against [Rlt], and its compatibility with
    addition. Split from Reals/Axioms on 2026-10-23 (known defect
    S2-11), so that file holds only what is assumed and projected.

    Contents:
    1. Derived ring properties
    2. The non-strict order is a proposition
    3. Derived order properties

    Layer: Reals.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField.
From Quince.Reals Require Import Axioms.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Derived ring properties *)

Lemma Rplus_0_r : forall x : R, x + 0 = x.
Proof. intro x. exact (Rplus_comm x 0 @ Rplus_0_l x). Qed.

Lemma Rplus_opp_r : forall x : R, x + - x = 0.
Proof. intro x. exact (Rplus_comm x (-x) @ Rplus_opp_l x). Qed.

Lemma Rmult_1_r : forall x : R, x * 1 = x.
Proof. intro x. exact (Rmult_comm x one @ Rmult_1_l x). Qed.

(** * 2. The non-strict order is a proposition *)

(** Rle is an hProp because Rlt x y and x = y are disjoint hProps. *)
#[export] Instance Rle_ishprop : forall x y, IsHProp (Rle x y).
Proof.
  intros x y.
  apply hprop_allpath. intros [p1 | e1] [p2 | e2].
  - apply ap. apply path_ishprop.
  - destruct e2. exact (Empty_rec (Rlt_irrefl x p1)).
  - destruct e1. exact (Empty_rec (Rlt_irrefl x p2)).
  - apply ap. apply path_ishprop.
Defined. (* data: an instance whose fields are computed with *)

(** * 3. Derived order properties *)

Lemma Rle_refl : Reflexive (A:=R) (≤).
Proof. intro x. right. reflexivity. Defined. (* computes: the zero of ennreal is fin 0 (Rle_refl 0), compared with others by conversion *)

Lemma Rlt_le_incl : forall x y : R, x < y -> x ≤ y.
Proof. intros x y H. left. exact H. Qed.

(** The [le_lt_dec] of [Hierarchy/OrderedField] at [R], proved again
    so that its [≤] branch is [inl] of the strict inequality or of the
    path, as [Rle] is defined, rather than the generic
    [strict_ordered_ring_lt_le], which does not reduce. With the generic
    proof, instance search fails in [Measure/AELimit] and
    [Probability/SmallNoise], [Hoeffding] and [Etemadi] (checked
    2026-10-20). *)
Lemma Rle_lt_dec : forall x y : R, (x ≤ y) + (y < x).
Proof.
  intros x y.
  destruct (Rlt_trichotomy x y) as [[Hlt | Heq] | Hgt].
  - left. left. exact Hlt.
  - left. right. exact Heq.
  - right. exact Hgt.
Defined. (* computes: see the comment above *)

Lemma Rle_antisym : AntiSymmetric (A:=R) (≤).
Proof.
  intros x y [Hxy | Exy] [Hyx | Eyx].
  - exact (Empty_rec (Rlt_irrefl x (Rlt_trans x y x Hxy Hyx))).
  - exact Eyx^.
  - exact Exy.
  - exact Exy.
Qed.

Lemma Rle_trans : Transitive (A:=R) (≤).
Proof.
  intros x y z [Hxy | Exy] [Hyz | Eyz].
  - left. exact (Rlt_trans x y z Hxy Hyz).
  - left. destruct Eyz. exact Hxy.
  - left. destruct Exy. exact Hyz.
  - right. exact (Exy @ Eyz).
Qed.

Lemma Rle_lt_trans : forall x y z : R, x ≤ y -> y < z -> x < z.
Proof. exact le_lt_trans. Qed.

Lemma Rlt_le_trans : forall x y z : R, x < y -> y ≤ z -> x < z.
Proof. exact lt_le_trans. Qed.

Lemma Rplus_le_compat_l : forall x y z : R, y ≤ z -> x + y ≤ x + z.
Proof.
  intros x y z [Hlt | Heq].
  - left. exact (Rplus_lt_compat_l x y z Hlt).
  - right. exact (ap (fun w => x + w) Heq).
Qed.

Lemma Rplus_le_compat_r : forall x y z : R, x ≤ y -> x + z ≤ y + z.
Proof. exact ordered_ring_plus_le_r. Qed.

Lemma Rle_plus_nonneg : forall x y : R, 0 ≤ y -> x ≤ x + y.
Proof.
  intros x y Hy.
  pose proof (Rplus_le_compat_l x 0 y Hy) as H.
  refine (transport (fun w => w ≤ _) (Rplus_0_r x) H).
Qed.

Lemma Rplus_le_0_compat : forall x y : R, 0 ≤ x -> 0 ≤ y -> 0 ≤ x + y.
Proof. exact ordered_ring_plus_nonneg. Qed.

End Classical.
