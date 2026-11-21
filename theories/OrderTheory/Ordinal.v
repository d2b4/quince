(** Ordinals as types with a relation: the property class
    [IsExtensional R] (elements with the same predecessors are equal, a
    proposition under Funext on a set); the property class [IsOrdinal
    A] over [Lt] (a set with a mere, extensional, well-founded,
    transitive relation), a proposition under Funext; an ordinal is a
    strict order; the structure record [Ordinal]; order isomorphisms
    [OrderIso], reflexive, symmetric and transitive; under Univalence,
    paths in [Ordinal] are order isomorphisms. [Empty], [Unit] and
    [nat] are ordinals.

    Re-proved from Coq-HoTT Sets.Ordinals (Extensional, IsOrdinal,
    Ordinal, irreflexive_ordinal_relation, Isomorphism and its
    groupoid laws, equiv_path_Ordinal, path_Ordinal), which is above
    the kernel line of docs/standards/kernel.md; the examples are
    original. Statements follow HoTT Book definitions 10.3.9 and
    10.3.17 and example 10.3.18 ([nat]); paths in [Ordinal] as order
    isomorphisms are the univalence step of theorem 10.3.10, whose
    conclusion, for ordinals only, is Simulation's [ishset_ordinal].

    Contents:
    1. Extensionality
    2. The class [IsOrdinal], strict order
    3. The record [Ordinal]
    4. Order isomorphisms
    5. Paths in [Ordinal] under Univalence
    6. Examples: [Empty], [Unit], [nat]

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (Extensional, IsOrdinal,
    Ordinal, Isomorphism and its groupoid laws, equiv_path_Ordinal,
    path_Ordinal); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 840
    upstream lines; reproved.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.OrderTheory Require Import WellFounded.
Local Open Scope hierarchy_scope.

(** * 1. Extensionality *)

(** Two elements with the same elements below them are equal. *)
Class IsExtensional {A : Type} (R : Relation A) :=
  extensional : forall a b : A, (forall c, R c a <-> R c b) -> a = b.

Global Instance ishprop_isextensional `{Funext} {A : Type} `{IsHSet A}
  (R : Relation A) : IsHProp (IsExtensional R).
Proof. unfold IsExtensional. exact _. Qed.

(** * 2. The class [IsOrdinal], strict order *)

Class IsOrdinal (A : Type) `{Lt A} := {
  ordinal_hset :: IsHSet A ;
  ordinal_mere :: forall a b : A, IsHProp (a < b) ;
  ordinal_extensional :: IsExtensional (A := A) lt ;
  ordinal_wellfounded :: IsWellFounded (A := A) lt ;
  ordinal_transitive :: Transitive (A := A) lt }.

Global Instance ishprop_isordinal `{Funext} {A : Type} `{Lt A}
  : IsHProp (IsOrdinal A).
Proof.
  apply hprop_allpath. intros [s m e w t] [s' m' e' w' t'].
  destruct (path_ishprop s s'), (path_ishprop m m').
  destruct (path_ishprop e e'), (path_ishprop w w'), (path_ishprop t t').
  reflexivity.
Qed.

(** An ordinal is a strict order: irreflexivity from well-foundedness. *)
Global Instance isstrictorder_isordinal {A : Type} `{IsOrdinal A}
  : IsStrictOrder A
  := isstrictorder_iswellfounded _.

(** * 3. The record [Ordinal] *)

Record Ordinal := {
  ordinal_carrier :> Type ;
  ordinal_lt :: Lt ordinal_carrier ;
  ordinal_isordinal :: IsOrdinal ordinal_carrier }.

Definition issig_ordinal
  : {A : Type & {R : Lt A & IsOrdinal A}} <~> Ordinal
  := ltac:(issig).

(** * 4. Order isomorphisms *)

(** An equivalence reflecting and preserving the relations. *)
Definition OrderIso (A B : Type) `{Lt A} `{Lt B} : Type
  := {f : A <~> B & forall a a' : A, a < a' <-> f a < f a'}.

Definition orderiso_id (A : Type) `{Lt A} : OrderIso A A.
Proof.
  exists equiv_idmap. intros a a'. reflexivity.
Defined. (* data: its value is computed with *)

Definition orderiso_inverse {A B : Type} `{Lt A} `{Lt B}
  : OrderIso A B -> OrderIso B A.
Proof.
  intros [f h]. exists (equiv_inverse f). intros b b'.
  split.
  - intros r. apply h. rewrite !eisretr. exact r.
  - intros r. apply h in r. rewrite !eisretr in r. exact r.
Defined. (* data: its value is computed with *)

Definition orderiso_compose {A B C : Type} `{Lt A} `{Lt B} `{Lt C}
  : OrderIso B C -> OrderIso A B -> OrderIso A C.
Proof.
  intros [g hg] [f hf]. exists (g oE f). intros a a'. cbn.
  split.
  - intros r. apply hg, hf. exact r.
  - intros r. apply hf, hg. exact r.
Defined. (* data: its value is computed with *)

Global Instance ishprop_orderiso_iff `{Funext} {A B : Type} `{Lt A} `{Lt B}
  (mB : forall b b' : B, IsHProp (b < b')) (mA : forall a a' : A, IsHProp (a < a'))
  (f : A <~> B)
  : IsHProp (forall a a' : A, a < a' <-> f a < f a')
  := _.

(** * 5. Paths in [Ordinal] under Univalence *)

Section Paths.
  Context `{Univalence}.

  (** For mere relations, paths between the pairs (type, relation) are
      order isomorphisms. *)
  Lemma equiv_path_typewithrel {A B : Type} (R : Lt A) (S : Lt B)
    (mR : forall a a' : A, IsHProp (R a a'))
    (mS : forall b b' : B, IsHProp (S b b'))
    : ((A; R) = (B; S) :> {X : Type & Lt X}) <~> OrderIso A B.
  Proof.
    refine (_ oE (equiv_path_sigma Lt (A; R) (B; S))^-1%equiv).
    unfold OrderIso.
    srapply (equiv_functor_sigma' (equiv_equiv_path A B)).
    intros p. destruct p. cbn.
    assert (hp : IsHProp (R = S)).
    { refine (istrunc_equiv_istrunc (forall a a', R a a' = S a a') _).
      refine (equiv_path_arrow R S oE _).
      exact (equiv_functor_forall_id (fun a => equiv_path_arrow (R a) (S a))). }
    apply equiv_iff_hprop.
    - intros q a a'. destruct q. split; exact idmap.
    - intros h. apply path_forall; intros a. apply path_forall; intros a'.
      apply path_universe_uncurried. apply equiv_iff_hprop; apply h.
  Qed.

  Definition ordinal_to_sig (A : Ordinal)
    : {X : {A : Type & Lt A} & @IsOrdinal X.1 X.2}
    := exist (fun X : {A : Type & Lt A} => @IsOrdinal X.1 X.2)
         (exist Lt (ordinal_carrier A) (ordinal_lt A)) (ordinal_isordinal A).

  Lemma isequiv_ordinal_to_sig : IsEquiv ordinal_to_sig.
  Proof.
    srapply isequiv_adjointify.
    - intros [X ord]. exact (Build_Ordinal X.1 X.2 ord).
    - intros [X ord]. destruct X as [A R]. reflexivity.
    - intros [A R ord]. reflexivity.
  Qed.

  (** Paths between ordinals are order isomorphisms. *)
  Definition equiv_path_ordinal (A B : Ordinal) : (A = B) <~> OrderIso A B.
  Proof.
    refine (equiv_path_typewithrel _ _ _ _ oE _).
    refine ((equiv_path_sigma_hprop (ordinal_to_sig A) (ordinal_to_sig B))^-1%equiv oE _).
    exact (equiv_ap' (Build_Equiv _ _ ordinal_to_sig isequiv_ordinal_to_sig) A B).
  Defined. (* data: its value is computed with *)

  Definition path_ordinal {A B : Ordinal} (f : A <~> B)
    (h : forall a a' : A, a < a' <-> f a < f a') : A = B
    := (equiv_path_ordinal A B)^-1 (f; h).
End Paths.

(** * 6. Examples: [Empty], [Unit], [nat] *)

Section Examples.
  (** The empty ordinal. *)
  #[local] Instance lt_empty : Lt Empty := fun _ _ => Empty.

  Global Instance isordinal_empty : IsOrdinal Empty.
  Proof.
    constructor.
    - exact _.
    - exact _.
    - intros [].
    - intros [].
    - intros [].
  Qed.

  Definition ordinal_empty : Ordinal := Build_Ordinal Empty _ _.

  (** The one-element ordinal, with the empty relation. *)
  #[local] Instance lt_unit : Lt Unit := fun _ _ => Empty.

  Global Instance isordinal_unit : IsOrdinal Unit.
  Proof.
    constructor.
    - exact _.
    - exact _.
    - intros [] [] _. reflexivity.
    - intros u. constructor. intros v [].
    - intros u v w [].
  Qed.

  Definition ordinal_unit : Ordinal := Build_Ordinal Unit _ _.

  (** The natural numbers with [<]. *)
  #[local] Instance lt_nat_example : Lt nat := Spaces.Nat.Core.lt.

  Lemma isextensional_lt_nat : IsExtensional (A := nat) lt.
  Proof.
    intros a b h.
    destruct (nat_trichotomy a b) as [[l|e]|l].
    - destruct (lt_irrefl a (snd (h a) l)).
    - exact e.
    - destruct (lt_irrefl b (fst (h b) l)).
  Qed.

  Global Instance isordinal_nat : IsOrdinal nat.
  Proof.
    constructor.
    - exact _.
    - exact _.
    - exact isextensional_lt_nat.
    - exact iswellfounded_lt_nat.
    - exact _.
  Qed.

  Definition ordinal_nat : Ordinal := Build_Ordinal nat _ _.

  (** The order isomorphism of [Unit] with itself, and its inverse,
      compute. *)
  Example orderiso_unit_inverse
    : (orderiso_inverse (orderiso_id Unit)).1 tt = tt := idpath.
  Example ordinal_nat_lt : lt (A := ordinal_nat) 2%nat 3%nat := leq_refl 3.
End Examples.
