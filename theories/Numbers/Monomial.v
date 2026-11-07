(** Monomials over numbered variables: a monomial is a list of variable
    numbers, read as their product, compared and sorted by
    Combinatorics/MonomialSort.v. In a commutative ring the denotation
    of a monomial at an environment is the product of the variables'
    values, unchanged by sorting. Algebra/CRingNormal.v builds the
    normal forms of [cring] on these monomials, and
    Numbers/LinarithPoly.v those of [linarith].

    Original. Moved from Algebra/CRingNormal.v and
    Algebra/CRingTactic.v on 2026-10-22, so that [linarith], which
    is below Algebra/, reads products by the same monomials. The
    comparison and sorting moved on to Combinatorics/MonomialSort.v
    on 2026-11-07.

    Layer: Numbers.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import MonomialSort.
Local Open Scope list_scope.

(** * Denotation in a commutative ring *)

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
