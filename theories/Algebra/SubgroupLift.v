(** Subgroups of subgroups, and preimages in a quotient group. A
    subgroup [Q] of the group of a subgroup [P] of [G] is a subgroup of
    [G], holding at [x] when [x] is in [P] and the pair is in [Q]; its
    elements are those of [Q]. For a normal subgroup [N] of a finite
    group, the elements of [G] whose class lies in a decidable subset
    [S] of [G/N] number [|S| · |N|], each class having [|N|] elements.

    Original. The statement shapes are Mathlib's [Subgroup.map] along
    [Subgroup.subtype] with [Subgroup.card_map_of_injective], and
    [QuotientGroup.preimageMkEquivSubgroupProdSet]
    (GroupTheory.Coset.Basic); nothing is copied.

    Contents:
    1. A subgroup of a subgroup
    2. Preimages in a quotient group, counted

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, QuotientGroup, LeftCoset,
    Lagrange; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; Combinatorics FiniteTypes; HoTT Basics, Types,
    Truncations, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup QuotientGroup LeftCoset Lagrange.

Local Open Scope nat_scope.

(** * 1. A subgroup of a subgroup *)

Section Lift.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (P : A -> Type) `{!IsSubgroup op e inv P} (Q : subgroup_carrier P -> Type)
    `{!IsSubgroup (subgroup_mul P) (subgroup_one P) (subgroup_neg P) Q}.

  Definition lift_subgroup (x : A) : Type := {px : P x & Q (x; px)}.

  Global Instance issubgroup_lift : IsSubgroup op e inv lift_subgroup.
  Proof.
    srefine (Build_IsSubgroup A op e inv lift_subgroup _ (subgroup_unit P; subgroup_unit Q) _ _).
    - intros x y [px qx] [py qy].
      exact (subgroup_op P x y px py; subgroup_op Q (x; px) (y; py) qx qy).
    - intros x [px qx]. exact (subgroup_inv P x px; subgroup_inv Q (x; px) qx).
  Qed.

  Definition equiv_lift_subgroup : subgroup_carrier lift_subgroup <~> subgroup_carrier Q
    := equiv_sigma_assoc' P (fun x px => Q (x; px)).

  Example equiv_lift_subgroup_unit
    : equiv_lift_subgroup (e; (subgroup_unit P; subgroup_unit Q)) = (subgroup_one P; subgroup_unit Q)
    := idpath.

  (** Not an instance: instance search would try it on every subgroup. *)
  Definition finite_lift_subgroup `{fQ : Finite (subgroup_carrier Q)}
    : Finite (subgroup_carrier lift_subgroup)
    := finite_equiv' _ equiv_lift_subgroup^-1 fQ.

  Lemma fcard_lift_subgroup `{fQ : Finite (subgroup_carrier Q)}
    : @fcard (subgroup_carrier lift_subgroup) finite_lift_subgroup = fcard (subgroup_carrier Q).
  Proof. exact (fcard_equiv' equiv_lift_subgroup). Qed.
End Lift.

(** * 2. Preimages in a quotient group, counted *)

Section Preimage.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} (N : A -> Type) `{!IsNormalSubgroup op e inv N}
    `{!Finite A} `{!Finite (subgroup_carrier N)}.

  Local Notation G := (quotient (op := op) (inv := inv) N).
  Local Notation cls := (qclass (op := op) (inv := inv) N).

  (** Each class has [|N|] elements. *)
  Lemma fcard_hfiber_qclass (z : G) : fcard (hfiber cls z) = fcard (subgroup_carrier N).
  Proof.
    revert z. srapply Quotient_ind_hprop. intro y.
    refine (fcard_equiv' (equiv_coset_subgroup (op := op) (inv := inv) N y oE _)).
    apply equiv_functor_sigma_id. intro x.
    refine (equiv_iff_hprop (symmetric_coset N x y) (symmetric_coset N y x) oE _).
    exact (equiv_inverse (path_quotient (qrel N) x y)).
  Qed.

  Context (S : G -> Type) `{forall z, IsHProp (S z)} `{forall z, Decidable (S z)}.

  Definition equiv_preimage_qclass
    : {x : A & S (cls x)} <~> {w : {z : G & S z} & hfiber cls w.1}.
  Proof. make_equiv_contr_basedpaths. Defined. (* data: its value is computed with *)

  Example equiv_preimage_qclass_pr1 (x : A) (s : S (cls x))
    : (equiv_preimage_qclass (x; s)).2.1 = x := idpath.

  Theorem fcard_preimage_qclass
    : fcard {x : A & S (cls x)} = fcard {z : G & S z} * fcard (subgroup_carrier N).
  Proof.
    refine (fcard_equiv' equiv_preimage_qclass @ fcard_sigma _ @ _).
    refine (_ @ finadd_const _ _). apply ap, path_forall. intro w.
    exact (fcard_hfiber_qclass w.1).
  Qed.
End Preimage.
