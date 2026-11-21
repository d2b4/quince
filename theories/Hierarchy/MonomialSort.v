(** Monomials over numbered variables, as syntax: a monomial is a list
    of variable numbers, read as their product. [ins_by] and [sort_by]
    are insertion sort by any boolean order, the library's one sort;
    [csort_nat] sorts a monomial's numbers by [cnat_leb], so two
    monomials equal up to commutativity sort to the same list
    ([MonomialOrder]'s [csort_nat_perm]). [mono_eqb] decides equality
    of monomials ([mono_eqb_eq] here, [MonomialOrder]'s
    [mono_eqb_cases]) and [mono_leb] orders them lexicographically;
    [MonomialOrder] proves both orders total, antisymmetric and
    transitive. Nothing here reads a monomial's value:
    Numbers/Monomial.v gives its product in a commutative ring, on
    which Algebra/CRingNormal.v and Numbers/LinarithPoly.v build their
    normal forms, and Combinatorics/NatNormalize.v sorts by the same
    functions for [nat_norm].

    Original. Moved from Numbers/Monomial.v on 2026-11-07, so that
    Combinatorics/NatNormalize.v, which Numbers/ is above, sorts by
    the same functions in place of its own copies. [ins_by] and
    [sort_by] moved here from Combinatorics/NatNormalComplete.v on
    2026-11-12, replacing the three sorts that copied them.

    Layer: Hierarchy.

    Provenance: original.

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

(** Insertion sort by a boolean order [leb]. *)
Section InsertionSort.

Context {A : Type} (leb : A -> A -> Bool).

Fixpoint ins_by (a : A) (l : list A) : list A
  := match l with
     | nil => a :: nil
     | b :: l' => if leb a b then a :: l else b :: ins_by a l'
     end.

Fixpoint sort_by (l : list A) : list A
  := match l with nil => nil | a :: l => ins_by a (sort_by l) end.

End InsertionSort.

Example ins_by_example
  : ins_by cnat_leb 1%nat (0 :: 2 :: nil)%nat = (0 :: 1 :: 2 :: nil)%nat
  := idpath.

Example sort_by_example
  : sort_by cnat_leb (2 :: 0 :: 1 :: nil)%nat = (0 :: 1 :: 2 :: nil)%nat
  := idpath.

(** A monomial is sorted by [cnat_leb]. *)
Notation cinsert_nat := (ins_by cnat_leb).
Notation csort_nat := (sort_by cnat_leb).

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
