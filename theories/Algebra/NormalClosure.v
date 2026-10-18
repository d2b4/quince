(** The normal closure of a family. In a group, the conjugates of a
    family [X] are the [g x g⁻¹] with [x] in [X], an inductive family;
    the normal closure of [X] is the subgroup they generate. It
    contains [X], as [x = e x e⁻¹]. It is normal: conjugating by [g] is
    a homomorphism, so the elements whose conjugate by [g] lies in the
    closure form a subgroup, and it contains every conjugate
    [h x h⁻¹], whose conjugate by [g] is the conjugate [(g h) x (g h)⁻¹].
    It lies in every normal subgroup containing [X]; in particular a
    homomorphism vanishing on [X] vanishes on its normal closure.

    Original. The statement shapes are Mathlib's
    [Subgroup.normalClosure], [Subgroup.subset_normalClosure],
    [Subgroup.normalClosure_normal] and [Subgroup.normalClosure_le_normal];
    nothing is copied. The construction is over the words of
    [SubgroupGenerated], so it needs no resizing.

    Contents:
    1. Conjugates
    2. The normal closure
    3. Its universal property

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, KernelImage, NormalSubgroup,
    SubgroupGenerated; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage NormalSubgroup SubgroupGenerated.

Section NormalClosure.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (X : A -> Type).

  (** * 1. Conjugates *)

  Inductive conjugate : A -> Type :=
    | conj_in (g x : A) : X x -> conjugate (op g (op x (inv g))).

  Definition conj_by (g : A) (x : A) : A := op g (op x (inv g)).

  Example conj_by_unfold (g x : A) : conj_by g x = op g (op x (inv g)) := idpath.

  Global Instance isgrouphom_conj_by (g : A) : IsGroupHom op op (conj_by g).
  Proof. constructor. intros x y. unfold conj_by. group_paths op e inv. Defined.

  (** * 2. The normal closure *)

  Definition normal_closure : A -> Type := generated (op := op) (e := e) (inv := inv) conjugate.

  Global Instance issubgroup_normal_closure : IsSubgroup op e inv normal_closure := _.

  Lemma normal_closure_in (x : A) : X x -> normal_closure x.
  Proof.
    intro px. refine (transport normal_closure _ (generated_in conjugate _ (conj_in e x px))).
    group_paths op e inv.
  Defined.

  Global Instance isnormal_normal_closure : IsNormalSubgroup op e inv normal_closure.
  Proof.
    constructor; [exact _ |]. intros g n p.
    refine (generated_rec conjugate (fun y => normal_closure (conj_by g y)) _ n p).
    intros y c. destruct c as [h x px].
    refine (transport normal_closure _ (generated_in conjugate _ (conj_in (op g h) x px))).
    unfold conj_by. group_paths op e inv.
  Defined.

  (** * 3. Its universal property *)

  Theorem normal_closure_rec (N : A -> Type) `{!IsNormalSubgroup op e inv N}
    (i : forall x, X x -> N x) (x : A) : normal_closure x -> N x.
  Proof.
    refine (generated_rec conjugate N _ x). intros y c.
    destruct c as [g z pz]. exact (normal_conj N g z (i z pz)).
  Defined.

  Corollary normal_closure_vanish {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opB eB invB} (f : A -> B) `{!IsGroupHom op opB f} (v : forall x, X x -> f x = eB)
    (x : A) : normal_closure x -> f x = eB.
  Proof. exact (normal_closure_rec (kernel (eB := eB) f) v x). Defined.

End NormalClosure.

Example normal_closure_unit {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (X : A -> Type) : normal_closure (op := op) (e := e) (inv := inv) X e
  := subgroup_unit _.
