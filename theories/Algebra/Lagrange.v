(** Lagrange's theorem. For a finite group [G] and a finite subgroup
    [H], counting the elements of [G] class by class over the left
    cosets gives [|G| = [G : H] · |H|], each class having [|H|]
    elements; so the order of a subgroup divides the order of the group.
    For a normal subgroup the quotient group is the coset space, so its
    order is the index and [|G / N| · |N| = |G|]. Finiteness of [H] is
    assumed rather than derived, since a subgroup of a finite group need
    not be detachable constructively.

    Re-proved from Coq-HoTT Algebra.Groups.Finite
    ([divides_fcard_subgroup], [fcard_grp_quotient]) onto the Quince
    tower: the cardinality of Combinatorics/FiniteTypes' [Finite] through
    [fcard_quotient] and [finadd_const], with the index the cardinality
    of the coset space of a subgroup predicate.

    Contents:
    1. Lagrange's theorem
    2. The order of a quotient group

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, QuotientGroup, LeftCoset;
    Hierarchy Operations, Notations, Monoid, AlgebraStructures;
    Combinatorics FiniteTypes; HoTT Basics, Types, Colimits.Quotient,
    Spaces.Nat.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Subgroup NormalSubgroup QuotientGroup LeftCoset.

Local Open Scope nat_scope.

(** * 1. Lagrange's theorem *)

Section Lagrange.

  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (P : A -> Type) `{!IsSubgroup op e inv P} `{!Finite A} `{!Finite (subgroup_carrier P)}.

  Theorem lagrange : fcard A = index (op := op) (e := e) (inv := inv) P * fcard (subgroup_carrier P).
  Proof.
    refine (fcard_quotient (coset (op := op) (inv := inv) P) @ _ @ finadd_const _ _).
    apply ap, path_forall. srapply Quotient_ind_hprop. exact (fcard_class P).
  Qed.

  Corollary divides_fcard_subgroup : (fcard (subgroup_carrier P) | fcard A).
  Proof. exact (index (op := op) (e := e) (inv := inv) P; lagrange^). Qed.

End Lagrange.

(** * 2. The order of a quotient group *)

Section QuotientOrder.

  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N} `{!Finite A} `{!Finite (subgroup_carrier N)}.

  Global Instance finite_quotient_group : Finite (quotient (op := op) (inv := inv) N)
    := finite_left_cosets (op := op) (e := e) (inv := inv) N.

  Example fcard_quotient_group_index
    : fcard (quotient (op := op) (inv := inv) N) = index (op := op) (e := e) (inv := inv) N := idpath.

  Corollary fcard_quotient_group
    : fcard (quotient (op := op) (inv := inv) N) * fcard (subgroup_carrier N) = fcard A.
  Proof. exact (lagrange N)^. Qed.

End QuotientOrder.
