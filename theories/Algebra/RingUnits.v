(** The units of a commutative ring. An element [x] is a unit when some
    [u] has [u * x = 1]. Such a [u] is unique, so being a unit is a
    proposition, and the units, paired with their witnesses, form an
    abelian group under multiplication: the inverse of [(x; u)] is
    [(u; x)]. Powers in the group are computed by powers in the ring.

    Original, with Mathlib [IsUnit], [Units] and [Units.instCommGroup]
    as the statement list only.

    Contents:
    1. The unit predicate
    2. The group of units
    3. Examples

    Layer: Algebra.
    Dependencies: CRingTactic; Numbers Int; Hierarchy Operations,
    Notations, Monoid, Ring, Power; HoTT Basics, Types, Spaces.Nat,
    Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import CRingTactic.

Local Open Scope hierarchy_scope.

(** * 1. The unit predicate *)

Section RingUnit.

  Context {A : Type} `{IsCommutativeRing A}.

  Lemma cring_inverse_unique (x u v : A) (p : u * x = 1) (q : v * x = 1) : u = v.
  Proof.
    refine ((monoid_unit_r (op := mult) u)^ @ ap (mult u) q^ @ _).
    refine (_ @ ap (fun w => w * v) p @ monoid_unit_l (op := mult) v).
    cring_paths.
  Qed.

  Definition ring_unit (x : A) : Type := {u : A & u * x = 1}.

  Global Instance ishprop_ring_unit (x : A) : IsHProp (ring_unit x).
  Proof.
    apply hprop_allpath. intros [u p] [v q]. apply path_sigma_hprop.
    exact (cring_inverse_unique x u v p q).
  Qed.

  Definition ring_unit_one : ring_unit 1 := (1; monoid_unit_l (op := mult) one).

  Definition ring_unit_mult (x y : A) (a : ring_unit x) (b : ring_unit y) : ring_unit (x * y).
  Proof.
    refine (a.1 * b.1; _).
    refine (_ @ ap011 mult a.2 b.2 @ monoid_unit_l (op := mult) one). cring_paths.
  Defined. (* data: its value is computed with *)

  (** * 2. The group of units *)

  Definition ring_units : Type := {x : A & ring_unit x}.

  Definition units_mult (a b : ring_units) : ring_units
    := (a.1 * b.1; ring_unit_mult a.1 b.1 a.2 b.2).

  Definition units_one : ring_units := (1; ring_unit_one).

  Definition units_inv (a : ring_units) : ring_units
    := (a.2.1; (a.1; cring_mult_comm _ _ @ a.2.2)).

  Definition path_ring_units (a b : ring_units) (p : a.1 = b.1) : a = b
    := path_sigma_hprop a b p.

  Global Instance isabgroup_ring_units : IsAbGroup units_mult units_one units_inv.
  Proof.
    repeat constructor.
    - exact _.
    - intros a b c. apply path_ring_units. exact (sg_assoc (op := mult) _ _ _).
    - intro a. apply path_ring_units. exact (monoid_unit_l (op := mult) _).
    - intro a. apply path_ring_units. exact (monoid_unit_r (op := mult) _).
    - intro a. apply path_ring_units. exact a.2.2.
    - intro a. apply path_ring_units. exact (cring_mult_comm _ _ @ a.2.2).
    - intros a b. apply path_ring_units. exact (cring_mult_comm _ _).
  Qed.

  Lemma ring_units_npow_pr1 (a : ring_units) (k : nat)
    : (@npow ring_units units_mult units_one a k).1 = npow a.1 k.
  Proof. induction k as [| k IH]; [reflexivity | exact (ap (mult a.1) IH)]. Qed.

End RingUnit.

(** * 3. Examples *)

(** Among the integers [-1] is its own inverse; in the group of units
    its square is one, with inverse one. *)
Example ring_unit_neg_one : ring_unit (A := Int) (- 1%int).
Proof. exists (- 1%int). reflexivity. Defined. (* computes: units_square_neg_one and its inverse reduce through it *)

Example units_square_neg_one
  : (units_mult (A := Int) (- 1%int; ring_unit_neg_one) (- 1%int; ring_unit_neg_one)).1 = 1
  := idpath.

Example units_square_neg_one_inverse
  : (units_mult (A := Int) (- 1%int; ring_unit_neg_one) (- 1%int; ring_unit_neg_one)).2.1 = 1
  := idpath.
