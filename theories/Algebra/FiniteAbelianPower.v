(** In a finite abelian group every element raised to the order of the
    group is the unit. Enumerate the group as [Fin n]; translation by [x]
    is a permutation, so the product of all elements equals the product
    of their translates, which is [x ^ n] times the product of all
    elements; cancel. This is the argument behind Euler's theorem; it
    needs neither Lagrange's theorem nor Univalence.

    Original; the statement is Mathlib's [pow_card_eq_one] restricted to
    commutative groups, and the proof is the classical one for Euler's
    theorem (Ivory, 1806).

    Contents:
    1. Products of constants
    2. The power of the order

    Layer: Algebra.
    Dependencies: Combinatorics ListSum, FiniteSum; Hierarchy
    Operations, Notations, Monoid, Power; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Power.
From Quince.Combinatorics Require Import ListSum FiniteSum.

Local Open Scope hierarchy_scope.

Section FiniteAbelian.

  Context {G : Type} {op : G -> G -> G} {e : G} {inv : G -> G} `{!IsAbGroup op e inv}.

  Local Instance plus_op : Plus G := op.
  Local Instance zero_op : Zero G := e.
  Local Instance mult_op : Mult G := op.
  Local Instance one_op : One G := e.

  Local Instance iscommutativemonoid_op : IsCommutativeMonoid (A := G) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. Products of constants *)

  Lemma sum_fin_const_npow (n : nat) (x : G) : sum_fin n (fun _ => x) = npow x n.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    exact (ap (fun w => op w x) IH @ abgroup_comm (op := op) _ _).
  Qed.

  (** Translation by [x], as a permutation with inverse translation by [x]. *)
  Definition translate_equiv (x : G) : G <~> G.
  Proof.
    refine (equiv_adjointify (op (inv x)) (op x) _ _); intro y.
    - exact (sg_assoc (op := op) _ _ _ @ ap (fun w => op w y) (group_inv_l (op := op) x)
             @ monoid_unit_l (op := op) y).
    - exact (sg_assoc (op := op) _ _ _ @ ap (fun w => op w y) (group_inv_r (op := op) x)
             @ monoid_unit_l (op := op) y).
  Defined. (* data: its value is computed with *)

  (** * 2. The power of the order *)

  Theorem abgroup_pow_card `{Finite G} (x : G) : @npow G op e x (fcard G) = e.
  Proof.
    pose proof (merely_equiv_fin G) as en. strip_truncations.
    set (n := fcard G) in *.
    pose (P := sum_fin n (fun k => en^-1 k)).
    assert (h : P = op (npow x n) P).
    { refine (sum_along_equiv n n idmap en (en oE translate_equiv x) @ _).
      refine (sum_fin_plus n (fun _ => x) (fun k => en^-1 k) @ _).
      exact (ap (fun w => op w P) (sum_fin_const_npow n x)). }
    apply (group_cancel_r (op := op) P). exact (monoid_unit_l (op := op) P @ h)^.
  Qed.

End FiniteAbelian.

Example npow_xorb_two : @npow Bool xorb false true 2 = false := idpath.
