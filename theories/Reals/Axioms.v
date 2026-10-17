(** Axiomatic real numbers: a type with the field and order operations
    and one structure axiom, that they form an Archimedean ordered
    field in the sense of Hierarchy/OrderedRing. Every law that Rocq
    Stdlib's Raxioms.v states one by one is a lemma projected from
    that axiom, under Stdlib's name and with the same statement, so the
    files above see no change. Refounded on 2026-10-17 from
    twenty-seven axioms that stated the laws directly.

    Rle is DEFINED as (Rlt x y) + (x = y), not axiomatized; the
    structure axiom couples it to Rlt through the strictly ordered
    ring's x < y iff x ≤ y and not y ≤ x.

    Consistency will be validated in a later phase by constructing
    Dedekind or Cauchy reals.

    Contents:
    1. The type and its operations (eight axioms)
    2. Registration as instances of the operation classes
    3. The structure axiom [R_archimedean_field]
    4. The laws of Raxioms.v, projected
    5. Derived ring and order properties, as before

    Layer: Reals.
    Dependencies: Hierarchy Operations, Notations, Orders, Monoid,
    Ring, Field, OrderedRing, HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original: the axiom list
    follows the shape of Rocq Stdlib's Raxioms.v but is written fresh
    against Coq-HoTT. *)

From HoTT Require Import Basics Types Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field
  OrderedRing.
Local Open Scope hierarchy_scope.

(** * 1. The type and its operations *)

Axiom R : Type.

Axiom R0 : R.
Axiom R1 : R.
Axiom Rplus : R -> R -> R.
Axiom Rmult : R -> R -> R.
Axiom Ropp : R -> R.
Axiom Rinv : R -> R.   (** Decidable: Rinv 0 = 0 *)

Axiom Rlt : R -> R -> Type.

(** * 2. Typeclass registration *)

#[export] Instance R_zero : Zero R := R0.
#[export] Instance R_one : One R := R1.
#[export] Instance R_plus : Plus R := Rplus.
#[export] Instance R_mult : Mult R := Rmult.
#[export] Instance R_neg : Neg R := Ropp.
#[export] Instance R_inv : Inv R := Rinv.
#[export] Instance R_lt : Lt R := Rlt.

(** The non-strict order is defined, not axiomatized. *)
Definition Rle (x y : R) : Type := (Rlt x y) + (x = y).

#[export] Instance R_le : Le R := Rle.

(** * 3. The structure axiom *)

Axiom R_archimedean_field : IsArchimedeanField R.
#[export] Existing Instance R_archimedean_field.

(** The substructures, named once so the projections below are short. *)
Definition R_ordered_field : IsOrderedField R := _.
Definition R_strict_ordered_ring : IsStrictOrderedRing R := _.
Definition R_ordered_ring : IsOrderedRing R := _.
Definition R_strict_order : IsStrictOrder R := _.
Definition R_partial_order : IsPartialOrder R := _.
Definition R_decfield : IsDecField R := _.
Definition R_cring : IsCommutativeRing R := _.
Definition R_ring : IsRing R := _.
Definition R_plus_group : IsAbGroup (A := R) plus zero neg := ring_plus_group.
Definition R_plus_monoid : IsMonoid (A := R) plus zero
  := group_monoid (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).
Definition R_mult_monoid : IsMonoid (A := R) mult one := ring_mult_monoid.

(** * 4. The laws of Raxioms.v *)

#[export] Instance R_ishset : IsHSet R
  := sg_set (IsSemiGroup := monoid_semigroup (IsMonoid := R_plus_monoid)).

#[export] Instance Rlt_ishprop : forall x y, IsHProp (Rlt x y)
  := strict_order_mere (IsStrictOrder := R_strict_order).

(** Commutative ring *)

Definition Rplus_comm : forall x y : R, x + y = y + x
  := abgroup_comm (IsAbGroup := R_plus_group).
Definition Rplus_assoc : forall x y z : R, x + (y + z) = (x + y) + z
  := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_plus_monoid)).
Definition Rplus_0_l : forall x : R, 0 + x = x
  := monoid_unit_l (IsMonoid := R_plus_monoid).
Definition Rplus_opp_l : forall x : R, - x + x = 0
  := group_inv_l (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).

Definition Rmult_comm : forall x y : R, x * y = y * x
  := cring_mult_comm (IsCommutativeRing := R_cring).
Definition Rmult_assoc : forall x y z : R, x * (y * z) = (x * y) * z
  := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_mult_monoid)).
Definition Rmult_1_l : forall x : R, 1 * x = x
  := monoid_unit_l (IsMonoid := R_mult_monoid).

Definition Rmult_plus_distr_l : forall x y z : R, x * (y + z) = x * y + x * z
  := ring_distr_l (IsRing := R_ring).

(** Decidable field *)

Definition R1_neq_R0 : ~ ((1 : R) = 0)
  := decfield_nontrivial (IsDecField := R_decfield).
Definition Rinv_0 : / 0 = 0
  := decfield_inv_0 (IsDecField := R_decfield).
Definition Rinv_l : forall x : R, x <> 0 -> x / x = 1
  := decfield_mult_inv (IsDecField := R_decfield).

(** Strictly ordered field *)

Definition Rlt_trans : Transitive (A:=R) (<)
  := strict_order_transitive (IsStrictOrder := R_strict_order).
Definition Rlt_irrefl : Irreflexive (A:=R) (<)
  := strict_order_irreflexive (IsStrictOrder := R_strict_order).
Definition Rlt_trichotomy : forall x y : R, (x < y) + (x = y) + (y < x)
  := ordered_field_trichotomy (IsOrderedField := R_ordered_field).

Definition Rplus_lt_compat_l : forall x y z : R, y < z -> x + y < x + z
  := strict_ordered_ring_plus_lt_l.
Definition Rmult_lt_compat_l : forall x y z : R,
  0 < x -> y < z -> x * y < x * z
  := strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := R_strict_ordered_ring).

(** Archimedean *)

Fixpoint INR (n : nat) : R :=
  match n with
  | O => 0
  | S n' => 1 + INR n'
  end.

Lemma INR_of_nat : forall n : nat, INR n = of_nat n.
Proof.
  intro n. induction n as [| n IH].
  - reflexivity.
  - exact (ap (plus 1) IH).
Defined.

Lemma archimedes : forall x : R, merely (sig (fun n : nat => x < INR n)).
Proof.
  intro x.
  refine (Trunc_rec _ (archimedean_field_archimedean x)). intros [n p].
  apply tr. exists n.
  exact (transport (fun w => x < w) (INR_of_nat n)^ p).
Defined.

(** * 5. Derived ring properties *)

Lemma Rplus_0_r : forall x : R, x + 0 = x.
Proof. intro x. exact (Rplus_comm x 0 @ Rplus_0_l x). Defined.

Lemma Rplus_opp_r : forall x : R, x + - x = 0.
Proof. intro x. exact (Rplus_comm x (-x) @ Rplus_opp_l x). Defined.

Lemma Rmult_1_r : forall x : R, x * 1 = x.
Proof. intro x. exact (Rmult_comm x one @ Rmult_1_l x). Defined.

(** * Non-strict order *)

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
