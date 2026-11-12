(** Monomials over numbered variables, as syntax: a monomial is a list
    of variable numbers, read as their product. Sorting a monomial puts
    its numbers in increasing order, so two monomials equal up to
    commutativity sort to the same list (by design; not proved
    here); [mono_eqb] decides equality of the sorted lists, of which
    only the direction [mono_eqb_eq] is proved, and [mono_leb] orders
    them lexicographically. Nothing here reads a monomial's value:
    Numbers/Monomial.v gives its product in a commutative ring, on
    which Algebra/CRingNormal.v and Numbers/LinarithPoly.v build their
    normal forms, and Combinatorics/NatNormalize.v sorts by the same
    functions for [nat_norm].

    Original. Moved from Numbers/Monomial.v on 2026-11-07, so that
    Combinatorics/NatNormalize.v, which Numbers/ is above, sorts by
    the same functions in place of its own copies.

    Layer: Combinatorics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
Local Open Scope list_scope.

Fixpoint cnat_leb (i j : nat) : Bool :=
  match i, j with O, _ => true | S _, O => false | S i, S j => cnat_leb i j end.

Fixpoint cnat_eqb (i j : nat) : Bool :=
  match i, j with O, O => true | S i, S j => cnat_eqb i j | _, _ => false end.

Fixpoint mono_eqb (m1 m2 : list nat) : Bool :=
  match m1, m2 with
  | nil, nil => true
  | i :: m1, j :: m2 => if cnat_eqb i j then mono_eqb m1 m2 else false
  | _, _ => false
  end.

Fixpoint mono_leb (m1 m2 : list nat) : Bool :=
  match m1, m2 with
  | nil, _ => true
  | _ :: _, nil => false
  | i :: m1, j :: m2 => if cnat_eqb i j then mono_leb m1 m2 else cnat_leb i j
  end.

Fixpoint cinsert_nat (i : nat) (m : list nat) : list nat :=
  match m with nil => [i] | j :: m' => if cnat_leb i j then i :: m else j :: cinsert_nat i m' end.

Fixpoint csort_nat (m : list nat) : list nat :=
  match m with nil => nil | i :: m => cinsert_nat i (csort_nat m) end.

Lemma cnat_eqb_eq (i j : nat) : cnat_eqb i j = true -> i = j.
Proof.
  revert j. induction i as [| i IH]; intros [| j] p; try reflexivity; try discriminate.
  exact (ap S (IH j p)).
Qed.

Lemma mono_eqb_eq (m1 m2 : list nat) : mono_eqb m1 m2 = true -> m1 = m2.
Proof.
  revert m2. induction m1 as [| i m1 IH]; intros [| j m2] p; try reflexivity; try discriminate.
  cbn in p. remember (cnat_eqb i j) as b eqn:q; destruct b; [| discriminate].
  exact (ap011 cons (cnat_eqb_eq i j q) (IH m2 p)).
Qed.

Example csort_nat_example
  : csort_nat (2 :: 0 :: 1 :: 0 :: nil)%nat = (0 :: 0 :: 1 :: 2 :: nil)%nat := idpath.

(** A shorter monomial comes first; otherwise the first difference decides. *)
Example mono_leb_example
  : (mono_leb (0 :: 1 :: nil)%nat (0 :: 2 :: nil)%nat,
     mono_leb (1 :: nil)%nat (0 :: 2 :: nil)%nat) = (true, false) := idpath.
