(** The class equation. A group acts on itself by conjugation,
    [g · x = g x g⁻¹]; its orbits are the conjugacy classes. The points
    conjugation fixes are the elements commuting with every element,
    the centre, which is a subgroup. Counting the orbits, a finite
    group has as many elements as its centre plus the sizes of its
    conjugacy classes of more than one element.

    Original. The statement shapes are Mathlib's
    [Group.nat_card_center_add_sum_card_noncenter_eq_card]
    (GroupTheory.ClassEquation), [Subgroup.center] and
    [ConjAct.fixedPoints_eq_center]; nothing is copied. Conjugation is
    NormalClosure's [conj_by].

    Contents:
    1. Conjugation as an action
    2. The centre
    3. The class equation

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, NormalClosure, Centralizer, GroupAction,
    OrbitStabiliser, OrbitCount; Combinatorics ClassCount; Hierarchy
    Operations, Notations, Monoid, AlgebraStructures; HoTT Basics,
    Types, Colimits.Quotient, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup NormalClosure Centralizer GroupAction
  OrbitStabiliser OrbitCount.

Local Open Scope nat_scope.

Section ClassEquation.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation conj := (conj_by (op := op) (inv := inv)).

  (** * 1. Conjugation as an action *)

  Global Instance isaction_conj_by : IsAction op e conj.
  Proof.
    srapply Build_IsAction; unfold conj_by.
    - intro x. group_paths op e inv.
    - intros g h x. group_paths op e inv.
  Qed.

  (** * 2. The centre *)

  (** [x] is central when it commutes with every element. *)
  Definition centre (x : A) : Type := forall h, op h x = op x h.

  Global Instance issubgroup_centre `{Funext} : IsSubgroup op e inv centre.
  Proof.
    srefine (Build_IsSubgroup A op e inv centre _ _ _ _); unfold centre.
    - intro h. exact (centralizer_unit h).
    - intros x y cx cy h. exact (centralizer_op h x y (cx h) (cy h)).
    - intros x cx h. exact (centralizer_inv h x (cx h)).
  Qed.

  Example centre_unit : centre e := fun h => centralizer_unit h.

  (** Conjugation fixes exactly the central elements. *)
  Lemma fixed_iff_centre (x : A) : fixed conj x <-> centre x.
  Proof.
    unfold fixed, centre, conj_by. split.
    - intros f h. refine (_ @ ap (fun y => op y h) (f h)). group_paths op e inv.
    - intros c g. refine (ap (op g) (c (inv g))^ @ _). group_paths op e inv.
  Qed.

  (** * 3. The class equation *)

  Context `{Univalence} `{Finite A}.

  (** The size of a conjugacy class. *)
  Definition class_size (z : Quotient (orbit conj)) : nat := orbit_card conj z.

  Definition equiv_fixed_centre : {x : A & fixed conj x} <~> subgroup_carrier centre
    := equiv_functor_sigma_id (fun x => equiv_iff_hprop_uncurried (fixed_iff_centre x)).

  Global Instance finite_centre : Finite (subgroup_carrier centre)
    := finite_equiv' _ equiv_fixed_centre _.

  Theorem class_equation
    : fcard A = fcard (subgroup_carrier centre)
                + finadd (fun u : {z : Quotient (orbit conj) & class_size z <> 1}
                          => class_size u.1).
  Proof.
    refine (fcard_orbits conj @ ap (fun n => n + _) _).
    exact (fcard_equiv' equiv_fixed_centre).
  Qed.
End ClassEquation.

(** In an abelian group, here [Bool] under [xorb], every element is central. *)
Example centre_bool : centre (op := xorb) true
  := fun h => if h as b return xorb b true = xorb true b then idpath else idpath.
