(** The units of a finite field are cyclic: some unit [c] has every
    unit as a power [cⁱ] with [i] below its order, and that order is the
    number of units; so some [g] has every non-zero element as a power.
    A decidable field is an integral domain
    ([Field.isintegraldomain_isdecfield]), so this is the case of a
    field of [Algebra.DomainCyclic.domain_units_cyclic], whose proof
    through an element of maximal order and [xᵐ − 1]
    ([Algebra.PowMinusOne]) is the classical one.

    Original. The statements are Mathlib's instance [IsCyclic Rˣ] for a
    finite group of units of a domain (RingTheory.IntegralDomain), here
    only for a finite field with decidable paths, and
    [IsCyclic.exists_generator] (GroupTheory.SpecificGroups.Cyclic.Subgroup);
    nothing is copied.

    Contents:
    1. The units are cyclic
    2. A generator of the non-zero elements

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Field Power.
From Quince.Algebra Require Import ElementOrder RingUnits DomainCyclic.
From Quince.Combinatorics Require Import FiniteTypes.

Local Open Scope hierarchy_scope.

(** * 1. The units are cyclic *)

Section Cyclic.
  Context `{Funext} {K : Type} `{IsDecField K} `{DecidablePaths K} `{Finite K}.

  Local Notation G := (ring_units (A := K)).
  Local Notation upow := (@npow G units_mult units_one).
  Local Notation uord := (elem_order (op := units_mult) (e := units_one) (inv := units_inv)).

  (** Some unit [c] has every unit as a power [cⁱ] with [i] below its
      order, and that order is the number of units. *)
  Theorem units_cyclic
    : merely {c : G & ((forall y : G, {i : nat & ((i < uord c)%nat * (upow c i = y))%type})
                       * (uord c = fcard G))%type}.
  Proof. exact (@domain_units_cyclic _ _ _ _ _ _ _ isintegraldomain_isdecfield _). Qed.

  (** * 2. A generator of the non-zero elements *)

  (** A non-zero element of a decidable field is a unit. *)
  Definition unit_of_nonzero (x : K) (nx : x <> 0) : G
    := (x; (/ x; cring_mult_comm _ _ @ decfield_mult_inv x nx)).

  Example unit_of_nonzero_pr1 (x : K) (nx : x <> 0) : (unit_of_nonzero x nx).1 = x := idpath.

  (** Some [g] has every non-zero element as a power. *)
  Corollary field_generator : merely {g : K & forall x : K, x <> 0 -> {i : nat & npow g i = x}}.
  Proof.
    pose proof units_cyclic as m. strip_truncations. destruct m as [c [h _]]. apply tr.
    exists c.1. intros x nx. destruct (h (unit_of_nonzero x nx)) as [i [_ p]].
    exact (i; (ring_units_npow_pr1 c i)^ @ ap pr1 p).
  Qed.

End Cyclic.
