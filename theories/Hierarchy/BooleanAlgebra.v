(** Boolean algebras: distributive bounded lattices in which every
    element has a complement, with the complement as a derived
    operation.

    Translated from UniMath.OrderTheory.Lattice.Boolean (Langston
    Barrett, 2019, over Catherine Lelay's lattices of 2016) into the
    Coq-HoTT foundation; refounded on 2026-10-17 as an [IsX] class
    over an explicit carrier per
    docs/standards/hierarchy.md. The upstream file's final lemma (every
    Boolean algebra is a Heyting algebra) is aborted upstream; Heyting.v
    proves it.

    Because complements are unique in a distributive lattice, the class
    is a proposition even though it carries a choice of complement, and
    [compl] is a definition rather than an operation class.

    Contents:
    1. The class [IsBooleanAlgebra], a proposition
    2. The complement operation [compl] and its laws
    3. Bool is a Boolean algebra

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Boolean; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 83 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import
  Operations Notations BoundedLattice Complement
  DistributiveLattice.
Local Open Scope hierarchy_scope.

(** * 1. The class *)

Class IsBooleanAlgebra (A : Type) `{Meet A, Join A, Top A, Bot A} := {
  boolean_algebra_bounded_lattice :: IsBoundedLattice A ;
  boolean_algebra_distributive :: IsDistributiveLattice A ;
  boolean_algebra_complement : forall x : A, complement x }.

Global Instance ishprop_isbooleanalgebra `{Funext} {A : Type}
  `{Meet A, Join A, Top A, Bot A}
  : IsHProp (IsBooleanAlgebra A).
Proof.
  apply hprop_allpath. intros [b1 d1 c1] [b2 d2 c2].
  destruct (path_ishprop b1 b2), (path_ishprop d1 d2).
  apply ap. apply path_ishprop.
Qed.

(** * 2. The complement operation *)

Section BooleanAlgebraOperations.

  Context {A : Type} `{IsBooleanAlgebra A}.

  Definition compl (x : A) : A :=
    complement_element (boolean_algebra_complement x).

  Lemma join_compl (x : A) : x ⊔ compl x = ⊤.
  Proof.
    exact (complement_top (boolean_algebra_complement x)).
  Qed.

  Lemma meet_compl (x : A) : x ⊓ compl x = ⊥.
  Proof.
    exact (complement_bottom (boolean_algebra_complement x)).
  Qed.

  Lemma compl_compl (x : A) : compl (compl x) = x.
  Proof.
    apply (is_complement_unique (compl x)).
    - exact (boolean_algebra_complement (compl x)).2.
    - apply is_complement_symm. exact (boolean_algebra_complement x).2.
  Qed.

End BooleanAlgebraOperations.

(** * 3. Bool is a Boolean algebra *)

Global Instance isbooleanalgebra_bool : IsBooleanAlgebra Bool :=
  {| boolean_algebra_bounded_lattice := isboundedlattice_bool ;
     boolean_algebra_distributive := isdistributivelattice_bool ;
     boolean_algebra_complement := bool_complement |}.

Example bool_compl_true : compl true = false := idpath.
