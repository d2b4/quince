(** Exponentials in a lattice: a binary operation [imp x y] right
    adjoint to meeting with x, the structure that makes a bounded
    lattice a Heyting algebra. Exponentials are unique, so the type of
    exponentials of a lattice is a proposition.

    Translated from UniMath.OrderTheory.Lattice.Heyting (Langston
    Barrett) into the Coq-HoTT foundation; refounded on 2026-10-17 over
    the [IsLattice] class. Upstream only defines the structure; the
    uniqueness lemma is added here.

    Contents:
    1. Exponentials [is_exponential], [Exponential]
    2. Adjunction, evaluation and uniqueness

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Heyting (the
    exponential structure); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94;
    30 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder.
Local Open Scope hierarchy_scope.

(** * 1. Exponentials *)

Definition is_exponential {A : Type} `{Meet A} (imp : A -> A -> A) : Type :=
  forall x y z : A, z ≤ imp x y <-> z ⊓ x ≤ y.

Record Exponential (A : Type) `{Meet A} := {
  exponential_map :> A -> A -> A ;
  exponential_is_exponential : is_exponential exponential_map }.

Arguments exponential_map {A _} _ _ _.
Arguments exponential_is_exponential {A _} _ _ _ _.
Arguments Build_Exponential {A _} _ _.

Example is_exponential_bool_unfolds
  : is_exponential (A := Bool) orb
    = (forall x y z : Bool, z ⊓ orb x y = z <-> (z ⊓ x) ⊓ y = z ⊓ x)
  := idpath.

(** * 2. Adjunction, evaluation and uniqueness *)

Section ExponentialProperties.

  Context {A : Type} `{IsLattice A}.

  Global Instance ishprop_is_exponential `{Funext} (imp : A -> A -> A)
    : IsHProp (is_exponential imp).
  Proof.
    unfold is_exponential, iff. exact _.
  Qed.

  Definition exponential_adjoint_l (e : Exponential A) {x y z : A}
    : z ≤ e x y -> z ⊓ x ≤ y :=
    fst (exponential_is_exponential e x y z).

  Definition exponential_adjoint_r (e : Exponential A) {x y z : A}
    : z ⊓ x ≤ y -> z ≤ e x y :=
    snd (exponential_is_exponential e x y z).

  Lemma exponential_eval (e : Exponential A) (x y : A) : e x y ⊓ x ≤ y.
  Proof.
    exact (exponential_adjoint_l e (reflexivity (e x y))).
  Qed.

  Lemma path_exponential_map `{Funext} (e e' : Exponential A)
    : exponential_map e = exponential_map e'.
  Proof.
    apply path_forall; intro x; apply path_forall; intro y.
    apply antisymm_lattice_le.
    - exact (exponential_adjoint_r e' (exponential_eval e x y)).
    - exact (exponential_adjoint_r e (exponential_eval e' x y)).
  Qed.

  Lemma path_exponential `{Funext} (e e' : Exponential A) : e = e'.
  Proof.
    destruct e as [e He], e' as [e' He'].
    pose proof (p := path_exponential_map
                       (Build_Exponential e He) (Build_Exponential e' He')).
    cbn in p. destruct p.
    apply ap. apply path_ishprop.
  Qed.

  Global Instance ishprop_exponential `{Funext} : IsHProp (Exponential A).
  Proof.
    apply hprop_allpath. exact path_exponential.
  Qed.

End ExponentialProperties.
