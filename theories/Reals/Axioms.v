(** Axiomatic real number type for the HoTT foundation experiment.

    We declare R as an hSet with ordered field structure. The axiom set
    is minimal: redundant properties (right identity, right inverse, etc.)
    are derived from the core axioms + commutativity.

    Rle is DEFINED as (Rlt x y) + (x = y), not axiomatized. This makes
    it transparent and eliminates a large class of order axioms.

    Consistency will be validated in a later phase by constructing
    Dedekind or Cauchy reals.

    The operations are registered as instances of the Hierarchy
    operation classes, so the notations of hierarchy_scope apply; the
    laws are stated directly until the ordered-field predicates land.

    Layer: Reals.
    Dependencies: Hierarchy Operations and Notations, HoTT Basics,
    Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original: the axiom list
    follows the shape of Rocq Stdlib's Raxioms.v but is written fresh
    against Coq-HoTT. *)

From HoTT Require Import Basics Types Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
Local Open Scope hierarchy_scope.

(** * The type *)

Axiom R : Type.
Axiom R_ishset : IsHSet R.
#[export] Existing Instance R_ishset.

(** * Operations *)

Axiom R0 : R.
Axiom R1 : R.
Axiom Rplus : R -> R -> R.
Axiom Rmult : R -> R -> R.
Axiom Ropp : R -> R.
Axiom Rinv : R -> R.   (** Decidable: Rinv 0 = 0 *)

(** * Strict order *)

Axiom Rlt : R -> R -> Type.
Axiom Rlt_ishprop : forall x y, IsHProp (Rlt x y).
#[export] Existing Instance Rlt_ishprop.

(** * Typeclass registration *)

#[export] Instance R_zero : Zero R := R0.
#[export] Instance R_one : One R := R1.
#[export] Instance R_plus : Plus R := Rplus.
#[export] Instance R_mult : Mult R := Rmult.
#[export] Instance R_neg : Neg R := Ropp.
#[export] Instance R_inv : Inv R := Rinv.
#[export] Instance R_lt : Lt R := Rlt.

(** * Core axioms: commutative ring *)

Axiom Rplus_comm : forall x y : R, x + y = y + x.
Axiom Rplus_assoc : forall x y z : R, x + (y + z) = (x + y) + z.
Axiom Rplus_0_l : forall x : R, 0 + x = x.
Axiom Rplus_opp_l : forall x : R, - x + x = 0.

Axiom Rmult_comm : forall x y : R, x * y = y * x.
Axiom Rmult_assoc : forall x y z : R, x * (y * z) = (x * y) * z.
Axiom Rmult_1_l : forall x : R, 1 * x = x.

Axiom Rmult_plus_distr_l : forall x y z : R, x * (y + z) = x * y + x * z.

(** * Core axioms: decidable field *)

Axiom R1_neq_R0 : ~ ((1 : R) = 0).
Axiom Rinv_0 : / 0 = 0.
Axiom Rinv_l : forall x : R, x <> 0 -> x / x = 1.

(** * Core axioms: strict ordered field *)

Axiom Rlt_trans : Transitive (A:=R) (<).
Axiom Rlt_irrefl : Irreflexive (A:=R) (<).
Axiom Rlt_trichotomy : forall x y : R, (x < y) + (x = y) + (y < x).

Axiom Rplus_lt_compat_l : forall x y z : R, y < z -> x + y < x + z.
Axiom Rmult_lt_compat_l : forall x y z : R,
  0 < x -> y < z -> x * y < x * z.

(** * Core axioms: Archimedean *)

Fixpoint INR (n : nat) : R :=
  match n with
  | O => 0
  | S n' => 1 + INR n'
  end.

Axiom archimedes : forall x : R, merely (sig (fun n : nat => x < INR n)).

(** * Derived ring properties *)

Lemma Rplus_0_r : forall x : R, x + 0 = x.
Proof. intro x. exact (Rplus_comm x 0 @ Rplus_0_l x). Defined.

Lemma Rplus_opp_r : forall x : R, x + - x = 0.
Proof. intro x. exact (Rplus_comm x (-x) @ Rplus_opp_l x). Defined.

Lemma Rmult_1_r : forall x : R, x * 1 = x.
Proof. intro x. exact (Rmult_comm x one @ Rmult_1_l x). Defined.

(** * Non-strict order (DEFINED, not axiomatized) *)

Definition Rle (x y : R) : Type := (Rlt x y) + (x = y).

#[export] Instance R_le : Le R := Rle.

(** Rle is an hProp because Rlt x y and x = y are disjoint hProps. *)
#[export] Instance Rle_ishprop : forall x y, IsHProp (Rle x y).
Proof.
  intros x y.
  apply hprop_allpath. intros [p1 | e1] [p2 | e2].
  - apply ap. apply path_ishprop.
  - destruct e2. exact (Empty_rec (Rlt_irrefl x p1)).
  - destruct e1. exact (Empty_rec (Rlt_irrefl x p2)).
  - apply ap. apply path_ishprop.
Defined.

(** * Derived order properties *)

Lemma Rle_refl : Reflexive (A:=R) (≤).
Proof. intro x. right. reflexivity. Defined.

Lemma Rlt_le_incl : forall x y : R, x < y -> x ≤ y.
Proof. intros x y H. left. exact H. Defined.

Lemma Rle_lt_dec : forall x y : R, (x ≤ y) + (y < x).
Proof.
  intros x y.
  destruct (Rlt_trichotomy x y) as [[Hlt | Heq] | Hgt].
  - left. left. exact Hlt.
  - left. right. exact Heq.
  - right. exact Hgt.
Defined.

Lemma Rle_antisym : AntiSymmetric (A:=R) (≤).
Proof.
  intros x y [Hxy | Exy] [Hyx | Eyx].
  - exact (Empty_rec (Rlt_irrefl x (Rlt_trans x y x Hxy Hyx))).
  - exact Eyx^.
  - exact Exy.
  - exact Exy.
Defined.

Lemma Rle_trans : Transitive (A:=R) (≤).
Proof.
  intros x y z [Hxy | Exy] [Hyz | Eyz].
  - left. exact (Rlt_trans x y z Hxy Hyz).
  - left. destruct Eyz. exact Hxy.
  - left. destruct Exy. exact Hyz.
  - right. exact (Exy @ Eyz).
Defined.

Lemma Rle_lt_trans : forall x y z : R, x ≤ y -> y < z -> x < z.
Proof.
  intros x y z [Hxy | Exy] Hyz.
  - exact (Rlt_trans x y z Hxy Hyz).
  - destruct Exy. exact Hyz.
Defined.

Lemma Rlt_le_trans : forall x y z : R, x < y -> y ≤ z -> x < z.
Proof.
  intros x y z Hxy [Hyz | Eyz].
  - exact (Rlt_trans x y z Hxy Hyz).
  - destruct Eyz. exact Hxy.
Defined.

Lemma Rplus_le_compat_l : forall x y z : R, y ≤ z -> x + y ≤ x + z.
Proof.
  intros x y z [Hlt | Heq].
  - left. exact (Rplus_lt_compat_l x y z Hlt).
  - right. exact (ap (fun w => x + w) Heq).
Defined.

Lemma Rplus_le_compat_r : forall x y z : R, x ≤ y -> x + z ≤ y + z.
Proof.
  intros x y z Hle.
  refine (transport (fun w => w ≤ _) (Rplus_comm z x) _).
  refine (transport (fun w => _ ≤ w) (Rplus_comm z y) _).
  exact (Rplus_le_compat_l z x y Hle).
Defined.

Lemma Rle_plus_nonneg : forall x y : R, 0 ≤ y -> x ≤ x + y.
Proof.
  intros x y Hy.
  pose proof (Rplus_le_compat_l x 0 y Hy) as H.
  refine (transport (fun w => w ≤ _) (Rplus_0_r x) H).
Defined.

Lemma Rplus_le_0_compat : forall x y : R, 0 ≤ x -> 0 ≤ y -> 0 ≤ x + y.
Proof.
  intros x y Hx Hy.
  exact (Rle_trans 0 x (x + y) Hx (Rle_plus_nonneg x y Hy)).
Defined.

(** * Convenience definitions *)

Definition Rminus (x y : R) : R := x + (- y).
Definition Rdiv (x y : R) : R := x * (/ y).
Definition Rge (x y : R) : Type := y ≤ x.
Definition Rgt (x y : R) : Type := y < x.
