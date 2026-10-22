(** Monomials over numbered variables: a monomial is a list of variable
    numbers, read as their product. Sorting a monomial puts its numbers
    in increasing order, so two monomials equal up to commutativity
    sort to the same list; [mono_eqb] decides equality of the sorted
    lists. In a commutative ring the denotation of a monomial at an
    environment is the product of the variables' values, unchanged by
    sorting. Algebra/CRingNormal.v builds the normal forms of [cring]
    on these monomials, and Numbers/LinarithPoly.v those of
    [linarith].

    Original. Moved from Algebra/CRingNormal.v and
    Algebra/CRingTactic.v on 2026-10-22, so that [linarith], which
    is below Algebra/, reads products by the same monomials.

    Contents:
    1. Comparing and sorting monomials
    2. Denotation in a commutative ring

    Layer: Numbers.
    Dependencies: Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
Local Open Scope list_scope.

(** * 1. Comparing and sorting monomials *)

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

(** * 2. Denotation in a commutative ring *)

Section Denotation.

  Local Open Scope hierarchy_scope.

  Fixpoint mono_den {A : Type} `{Mult A, One A} (env : nat -> A) (m : list nat) : A :=
    match m with nil => 1 | i :: m => env i * mono_den env m end.

  Context {A : Type} `{IsCommutativeRing A} (env : nat -> A).

  Lemma mono_den_app (m1 m2 : list nat) : mono_den env (m1 ++ m2) = mono_den env m1 * mono_den env m2.
  Proof.
    induction m1 as [| i m1 IH]; cbn [app mono_den].
    - exact (monoid_unit_l _)^.
    - exact (ap (mult _) IH @ sg_assoc (op := mult) _ _ _).
  Qed.

  Lemma mono_den_insert (i : nat) (m : list nat)
    : mono_den env (cinsert_nat i m) = env i * mono_den env m.
  Proof.
    induction m as [| j m IH]; cbn [cinsert_nat]; [reflexivity |].
    destruct (cnat_leb i j); [reflexivity |]. cbn [mono_den]. rewrite IH.
    exact (@commonoid_left_comm _ _ _ iscommutativemonoid_mult_iscommutativering _ _ _).
  Qed.

  Lemma mono_den_sort (m : list nat) : mono_den env (csort_nat m) = mono_den env m.
  Proof.
    induction m as [| i m IH]; [reflexivity |]. cbn [csort_nat mono_den].
    rewrite mono_den_insert, IH. reflexivity.
  Qed.

End Denotation.

(** A monomial is the product of its variables' values, ending in [1]. *)
Example mono_den_two {A : Type} `{Mult A, One A} (env : nat -> A) (i j : nat)
  : mono_den env (i :: j :: nil) = (env i * (env j * 1))%hierarchy := idpath.
