(** Axiomatic real numbers: a type with the field and order operations
    and one structure axiom, that they form an Archimedean ordered
    field in the sense of Hierarchy/OrderedRing. Every law that Rocq
    Stdlib's Raxioms.v states one by one is a lemma projected from
    that axiom, under Stdlib's name and statement. Refounded on
    2026-10-17 from twenty-seven axioms stating the laws directly.
    Rle is DEFINED as (Rlt x y) + (x = y); the structure axiom couples
    it to Rlt through x < y iff x ≤ y and not y ≤ x. Completeness is
    the tenth axiom, in Completeness.v; Dedekind cuts are the model.

    Contents:
    1. The type, its operations (eight axioms), and their registration
    2. The structure axiom [R_archimedean_field]
    3. The laws of Raxioms.v, projected
    4. Derived ring properties
    5. Non-strict order
    6. Derived order properties

    Layer: Reals.
    Dependencies: Hierarchy Operations, Notations, Orders, Monoid,
    Ring, Field, OrderedRing, OrderedField, HoTT Basics, Types,
    Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original: the axiom list
    follows the shape of Rocq Stdlib's Raxioms.v but is written fresh
    against Coq-HoTT. *)

From HoTT Require Import Basics Types Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field
  OrderedRing OrderedField.
Local Open Scope hierarchy_scope.

(** * 1. The type, its operations, and their registration *)

Monomorphic Axiom R : Type. (** One type, not one per universe instance. *)

(** An argument or a cast of type [R] reads its numerals in
    [hierarchy_scope], even inside a [path_scope] notation. *)
Bind Scope hierarchy_scope with R.

Axiom R0 : R.
Axiom R1 : R.
Axiom Rplus : R -> R -> R.
Axiom Rmult : R -> R -> R.
Axiom Ropp : R -> R.
Axiom Rinv : R -> R.   (** Decidable: Rinv 0 = 0 *)

Axiom Rlt : R -> R -> Type.

#[export] Instance R_zero : Zero R := R0.
#[export] Instance R_one : One R := R1.
#[export] Instance R_plus : Plus R := Rplus.
#[export] Instance R_mult : Mult R := Rmult.
#[export] Instance R_neg : Neg R := Ropp.
#[export] Instance R_inv : Inv R := Rinv.
#[export] Instance R_lt : Lt R := Rlt.

Definition Rle (x y : R) : Type := (Rlt x y) + (x = y).

#[export] Instance R_le : Le R := Rle.

(** * 2. The structure axiom *)

Axiom R_archimedean_field : IsArchimedeanField R.
#[export] Existing Instance R_archimedean_field.

(** The substructures, named once so the projections below are short,
    and exported as instances. Coq-HoTT sets [Loose Hint Behavior
    "Strict"], so the [::] chains from [R_archimedean_field] down to
    them are used only in a file that imports Hierarchy [OrderedRing],
    [Field] and [Ring]; with these, importing this file is enough for
    [linarith] and for a statement over a ring structure at [R]. Their
    priority is low, so a file that imports those chains still finds
    the instance terms it found before, which a lemma stated over an
    ordered ring unifies with. [R_cring] is built from [R_ring], so
    that its ring is the ordered ring's: a lemma over an ordered ring
    unifies [ordered_ring_ring ?o] with [cring_ring R_cring]. *)
#[export] Instance R_ordered_field : IsOrderedField R | 100 := _.
#[export] Instance R_strict_ordered_ring : IsStrictOrderedRing R | 100 := _.
#[export] Instance R_ordered_ring : IsOrderedRing R | 100 := _.
#[export] Instance R_strict_order : IsStrictOrder R | 100 := _.
#[export] Instance R_partial_order : IsPartialOrder R | 100 := _.
#[export] Instance R_decfield : IsDecField R | 100 := _.
#[export] Instance R_ring : IsRing R | 100 := ordered_ring_ring.
#[export] Instance R_cring : IsCommutativeRing R | 100
  := Build_IsCommutativeRing R _ _ _ _ _ R_ring cring_mult_comm.
(** Search never reaches them through a projection of the hierarchy:
    a file that imports [Ring] but not [Field] would otherwise find
    [IsRing R] as [cring_ring R_cring] where it found [ordered_ring_ring
    ...] before, and [linarith] reads two [fsum]s elaborated along the
    two paths as two atoms. *)
#[export] Hint Cut [ _* (ordered_field_decfield | ordered_field_strict_ordered_ring
  | strict_ordered_ring_ordered_ring | strict_ordered_ring_strict_order
  | ordered_ring_ring | ordered_ring_partial_order | strict_order_mere
  | strict_order_irreflexive | strict_order_transitive | partial_order_preorder
  | partial_order_antisymmetric | decfield_cring | cring_ring | ring_plus_group
  | ring_mult_monoid)
  (R_ordered_field | R_strict_ordered_ring | R_ordered_ring | R_strict_order
  | R_partial_order | R_decfield | R_cring | R_ring) ] : typeclass_instances.
Definition R_plus_group : IsAbGroup (A := R) plus zero neg := ring_plus_group.
Definition R_plus_monoid : IsMonoid (A := R) plus zero
  := group_monoid (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).
Definition R_mult_monoid : IsMonoid (A := R) mult one := ring_mult_monoid.

(** The reals as a semiring, so the sums over a semiring of Combinatorics
    apply to them. Search does not reach the monoids of [R] through it;
    the additive one is reached through it only as a last resort, so a
    sum of reals keeps whichever monoid instance a file declares. *)
#[export] Instance issemiring_R : IsSemiRing R := issemiring_isring.
#[export] Hint Cut [ _* semiring_plus_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Cut [ _* semiring_mult_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Extern 100 (IsCommutativeMonoid (A := R) plus zero) =>
  exact (semiring_plus_monoid (IsSemiRing := issemiring_isring (A := R))) : typeclass_instances.

(** * 3. The laws of Raxioms.v *)

#[export] Instance R_ishset : IsHSet R
  := sg_set (IsSemiGroup := monoid_semigroup (IsMonoid := R_plus_monoid)).

#[export] Instance Rlt_ishprop : forall x y, IsHProp (Rlt x y)
  := strict_order_mere (IsStrictOrder := R_strict_order).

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

Definition R1_neq_R0 : ~ ((1 : R) = 0)
  := decfield_nontrivial (IsDecField := R_decfield).
Definition Rinv_0 : / 0 = 0
  := decfield_inv_0 (IsDecField := R_decfield).
Definition Rinv_l : forall x : R, x <> 0 -> x / x = 1
  := decfield_mult_inv (IsDecField := R_decfield).

Definition Rlt_trans : Transitive (A:=R) (<)
  := strict_order_transitive (IsStrictOrder := R_strict_order).
Definition Rlt_irrefl : Irreflexive (A:=R) (<)
  := strict_order_irreflexive (IsStrictOrder := R_strict_order).
Definition Rlt_trichotomy : forall x y : R, (x < y) + (x = y) + (y < x)
  := ordered_field_trichotomy (IsOrderedField := R_ordered_field).

Definition Rplus_lt_compat_l : forall x y z : R, y < z -> x + y < x + z
  := strict_ordered_ring_plus_lt_l.
Definition Rmult_lt_compat_l : forall x y z : R, 0 < x -> y < z -> x * y < x * z
  := strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := R_strict_ordered_ring).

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
Qed.

Lemma INR_add (n m : nat) : INR (n + m) = INR n + INR m.
Proof.
  induction n as [| n IH].
  - exact (Rplus_0_l _)^.
  - change (1 + INR (n + m) = (1 + INR n) + INR m). rewrite IH. exact (Rplus_assoc _ _ _).
Qed.

Lemma archimedes : forall x : R, merely (sig (fun n : nat => x < INR n)).
Proof.
  intro x.
  refine (Trunc_rec _ (archimedean_field_archimedean x)). intros [n p].
  apply tr. exists n.
  exact (transport (fun w => x < w) (INR_of_nat n)^ p).
Qed.

(** * 4. Derived ring properties *)

Lemma Rplus_0_r : forall x : R, x + 0 = x.
Proof. intro x. exact (Rplus_comm x 0 @ Rplus_0_l x). Qed.

Lemma Rplus_opp_r : forall x : R, x + - x = 0.
Proof. intro x. exact (Rplus_comm x (-x) @ Rplus_opp_l x). Qed.

Lemma Rmult_1_r : forall x : R, x * 1 = x.
Proof. intro x. exact (Rmult_comm x one @ Rmult_1_l x). Qed.

(** * 5. Non-strict order *)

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

(** * 6. Derived order properties *)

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
