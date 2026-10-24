(** Primitive roots modulo a prime. The integers modulo a prime [p] are
    a finite field ([IntModField], [IntModFinite]), so their units are
    cyclic ([Algebra/CyclicUnits]): some unit [g] has every unit as a
    power, and its order is the number of units, [φ(p) = p − 1]
    ([Totient]). So every residue not divisible by [p] is a power of
    [g].

    Original. The statement is Mathlib's [ZMod.isCyclic_units_prime]
    (RingTheory.ZMod.UnitsCyclic) with the generator's order; nothing is
    copied.

    Contents:
    1. A primitive root
    2. Every non-zero residue a power

    Layer: NumberTheory.
    Dependencies: IntMod, IntModField, IntModFinite, Totient; Algebra
    RingUnits, ElementOrder, CyclicUnits; Numbers Int; Hierarchy
    Operations, Notations, Monoid, Ring, Field, Power; Combinatorics
    FiniteTypes; HoTT Basics, Types, Truncations, Spaces.Nat,
    Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field Power.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingUnits ElementOrder CyclicUnits.
From Quince.NumberTheory Require Import IntMod IntModField IntModFinite Totient.

Local Open Scope hierarchy_scope.

Section PrimitiveRoot.
  Context `{Funext} (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  Local Instance finite_zmod_p : Finite (zmod P) := finite_zmod p (lt_zero_prime p).

  Local Notation upow := (@npow (zmod_units p) units_mult units_one).
  Local Notation uord := (elem_order (op := units_mult) (e := units_one) (inv := units_inv)).

  (** * 1. A primitive root *)

  (** A unit [g] modulo [p] of order [p − 1] whose powers are every unit. *)
  Theorem primitive_root
    : merely {g : zmod_units p &
        ((uord g = nat_pred p)
         * forall y, {i : nat & ((i < nat_pred p)%nat * (upow g i = y))%type})%type}.
  Proof.
    pose proof (units_cyclic (K := zmod P)) as m. strip_truncations. destruct m as [g [h ho]].
    assert (c : uord g = nat_pred p).
    { refine (ho @ _ @ fcard_zmod_units p (lt_zero_prime p) @ totient_prime p).
      exact (ap (@fcard _) (path_ishprop _ _)). }
    apply tr. exists g. split. 1: exact c.
    intro y. destruct (h y) as [i [l q]]. exact (i; (c # l, q)).
  Qed.

  (** * 2. Every non-zero residue a power *)

  Corollary primitive_root_zmod
    : merely {g : zmod P & forall x : zmod P, x <> 0 -> {i : nat & npow g i = x}}.
  Proof. exact (field_generator (K := zmod P)). Qed.

End PrimitiveRoot.

(** [3] is a primitive root modulo [7]: [3² = 2] and [3³ = −1], so its
    order divides [6] but neither [2] nor [3]. *)
Example pow_3_mod_7
  : (zmod_eqb 7%int (npow (zmod_class 7%int 3%int) 2) (zmod_class 7%int 2%int),
     zmod_eqb 7%int (npow (zmod_class 7%int 3%int) 3) (- one)) = (true, true) := idpath.
