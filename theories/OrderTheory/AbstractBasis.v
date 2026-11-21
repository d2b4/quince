(** Abstract bases and their ideals: a type with a transitive mere
    relation [≺] that interpolates, and the directed lower sets of it.
    The rounded ideal completion of [IdealCompletion.v] is the DCPO of
    these ideals.

    Translated from UniMath.OrderTheory.DCPOs.Examples.IdealCompletion
    (Niels van der Weide), sections 1 to 3 and, from section 4,
    [is_ideal_principal_ideal] (here [isideal_principal_subset]), into
    the Coq-HoTT foundation.  Upstream's basis is a sigma type of a type, a relation
    and three laws; here the laws are the property class
    [IsAbstractBasis] over an explicit carrier and relation, and an
    ideal is the record [IsBasisIdeal] (standards: hierarchy.md).  A
    preorder is a reflexive basis, [isabstractbasis_preorder].

    Contents:
    1. The class [IsAbstractBasis]; transitivity and both
       interpolations; reflexive bases
    2. Preorders as abstract bases
    3. Ideals [IsBasisIdeal], [is_ideal]; ideals are rounded
    4. Principal ideals [principal_subset]

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (sections 1-3); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 745 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Orders.
From Quince.OrderTheory Require Import Preorders.

(** * 1. Abstract bases *)

(** A mere, transitive relation in which every element has an element
    below it and any two elements below [b] have one between them and
    [b]. *)
Class IsAbstractBasis {B : Type} (R : Relation B) := {
  abstract_basis_mere :: forall a b : B, IsHProp (R a b) ;
  abstract_basis_transitive :: Transitive R ;
  abstract_basis_nullary : forall a : B, merely { b : B & R b a } ;
  abstract_basis_binary : forall a1 a2 b : B, R a1 b -> R a2 b ->
    merely { a : B & (R a b * R a1 a) * R a2 a } }.

Global Instance ishprop_isabstractbasis `{Funext} {B : Type} (R : Relation B)
  : IsHProp (IsAbstractBasis R).
Proof.
  apply hprop_allpath. intros [m t n b] [m' t' n' b'].
  destruct (path_ishprop m m').
  destruct (path_ishprop t t'), (path_ishprop n n'), (path_ishprop b b').
  reflexivity.
Qed.

(** A reflexive basis gives an algebraic completion
    ([IdealCompletionAlgebraic.v]). *)
Definition is_reflexive_abstract_basis {B : Type} (R : Relation B) : Type :=
  Reflexive R.

(** * 2. Preorders as abstract bases *)

(** Both interpolations take [b] itself, by reflexivity. Named, not
    global: instance search should not try every preorder. *)
Definition isabstractbasis_preorder {A : Type} `{Le A} `{!IsPreOrder A}
  : IsAbstractBasis (B := A) le.
Proof.
  constructor.
  - exact _.
  - exact _.
  - intro a. apply tr. exists a. exact (@reflexivity A le _ a).
  - intros a1 a2 b p q. apply tr. exists b. exact ((@reflexivity A le _ b, p), q).
Defined. (* data: the interpolants are [b] itself, which the example reads *)

(** Paths on a set are a preorder, and so an abstract basis. *)
Example paths_basis_nullary {A : Type} `{IsHSet A} (a : A)
  : @abstract_basis_nullary A (@paths A)
      (@isabstractbasis_preorder A (@paths A)
        (Build_IsPreOrder A (@paths A) _ _ _)) a
    = tr (a; idpath).
Proof.
  reflexivity.
Qed.

(** * 3. Ideals *)

Section Ideals.

  Context {B : Type} (R : Relation B) `{!IsAbstractBasis R}.

  (** An ideal is an inhabited, directed lower set. *)
  Record IsBasisIdeal (P : B -> HProp) : Type := {
    ideal_inhabited : merely { b : B & P b } ;
    ideal_directed : forall a1 a2 : B, P a1 -> P a2 ->
      merely { b : B & (P b * R a1 b) * R a2 b } ;
    ideal_lower : forall a b : B, P b -> R a b -> P a }.

  Arguments ideal_inhabited {P} _.
  Arguments ideal_directed {P} _ {a1 a2} _ _.
  Arguments ideal_lower {P} _ {a b} _ _.

  Definition issig_isbasisideal (P : B -> HProp)
    : { _ : merely { b : B & P b } &
        { _ : forall a1 a2 : B, P a1 -> P a2 ->
                merely { b : B & (P b * R a1 b) * R a2 b } &
          forall a b : B, P b -> R a b -> P a } } <~> IsBasisIdeal P
    := ltac:(issig).

  Global Instance ishprop_isbasisideal `{Funext} (P : B -> HProp) : IsHProp (IsBasisIdeal P).
  Proof.
    exact (istrunc_equiv_istrunc _ (issig_isbasisideal P)).
  Qed.

  (** Being an ideal, as a subtype of the subtypes of [B]. *)
  Definition is_ideal `{Funext} : (B -> HProp) -> HProp :=
    fun P => Build_HProp (IsBasisIdeal P).

  (** Every element of an ideal has a larger one in it. *)
  Lemma ideal_rounded {P : B -> HProp} (HP : IsBasisIdeal P) {a : B} (Ha : P a)
    : merely { b : B & R a b * P b }.
  Proof.
    refine (Trunc_functor _ _ (ideal_directed HP Ha Ha)).
    intros [b [[Pb p] _]]. exact (b; (p, Pb)).
  Qed.

  (** * 4. Principal ideals *)

  (** The elements below [b]. *)
  Definition principal_subset (b : B) : B -> HProp :=
    fun a => Build_HProp (R a b).

  Example principal_subset_apply (a b : B)
    : principal_subset b a = Build_HProp (R a b).
  Proof.
    reflexivity.
  Qed.

  Lemma isideal_principal_subset (b : B) : IsBasisIdeal (principal_subset b).
  Proof.
    constructor.
    - exact (abstract_basis_nullary b).
    - intros a1 a2 p q.
      refine (Trunc_functor _ _ (abstract_basis_binary a1 a2 b p q)).
      intros [a [[r s] t]]. exact (a; ((r, s), t)).
    - intros a c p q. exact (transitivity q p).
  Qed.

End Ideals.

Arguments ideal_inhabited {B R P} _.
Arguments ideal_directed {B R P} _ {a1 a2} _ _.
Arguments ideal_lower {B R P} _ {a b} _ _.
