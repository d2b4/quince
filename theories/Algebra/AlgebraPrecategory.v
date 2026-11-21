(** Isomorphisms in a precategory of structures on sets, and the
    precategory of abelian groups with its univalence. An equivalence of
    sets that is a homomorphism of structures is an isomorphism of
    structures when the inverse of such an equivalence is again a
    homomorphism, and an isomorphism of structures is an equivalence
    that is a homomorphism. The abelian groups are the precategory of
    structures (Categories/Structure) of a standard notion of structure
    on [hset_precategory]: an abelian group structure on a set, kept by
    the group homomorphisms. A homomorphism that is the identity both
    ways identifies two structures on a set, since the unit and the
    inverse are determined by the operation; so under Univalence the
    precategory is univalent by the structure identity principle
    [isunivalent_structures], and AbGroupPath's paths between abelian
    groups come from this.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbelianGroup
    ([equiv_path_abgroup]) and Algebra.Groups.Group
    ([equiv_path_group']) onto Categories/Structure; Coq-HoTT proves the
    principle for groups by hand, as AbGroupPath did. The HoTT Book: The
    Univalent Foundations Program, Homotopy Type Theory, first edition,
    section 9.8, theorem 9.8.2.

    Contents:
    1. Isomorphisms of structures on sets
    2. Abelian groups

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.AbelianGroup
    (`equiv_path_abgroup`), with HoTT.Algebra.Groups.Group
    (`equiv_path_group'`); the precategory of abelian groups; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1644 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category Iso Univalent Structure.
From Quince.Algebra Require Import GroupHom.

Local Open Scope hierarchy_scope.

(** * 1. Isomorphisms of structures on sets *)

Section Iso.

  Context `{Funext} (P : NotionOfStructure hset_precategory)
    (inv : forall (A B : HSet) (e : A <~> B) (s : P A) (t : P B),
        is_structure_hom P (x := A) (y := B) (e : A -> B) s t
        -> is_structure_hom P (x := B) (y := A) (e^-1 : B -> A) t s).

  Local Notation S := (precategory_of_structures hset_precategory P).

  (** An equivalence of sets that is a homomorphism is an isomorphism of
      structures. *)
  Definition structure_iso {A B : HSet} {s : P A} {t : P B} (e : A <~> B)
    (h : is_structure_hom P (x := A) (y := B) (e : A -> B) s t)
    : @Iso S (A; s) (B; t).
  Proof.
    snapply Build_Iso.
    - exact (e : A -> B; h).
    - snapply Build_IsIso.
      + exact (e^-1 : B -> A; inv A B e s t h).
      + apply path_sigma_hprop. apply path_forall. exact (eissect e).
      + apply path_sigma_hprop. apply path_forall. exact (eisretr e).
  Defined. (* data: an isomorphism *)

  Example structure_iso_mor {A B : HSet} {s : P A} {t : P B} (e : A <~> B)
    (h : is_structure_hom P (x := A) (y := B) (e : A -> B) s t) (x : A)
    : (iso_mor (structure_iso e h)).1 x = e x
    := idpath.

  (** An isomorphism of structures is an equivalence of the sets, and a
      homomorphism. *)
  Definition structure_iso_equiv {a b : S} (i : Iso a b) : a.1 <~> b.1
    := equiv_adjointify (iso_mor i).1 (iso_inv (iso_is_iso i)).1
         (ap10 (ap pr1 (iso_retr (iso_is_iso i)))) (ap10 (ap pr1 (iso_sect (iso_is_iso i)))).

  Example structure_iso_equiv_apply {a b : S} (i : Iso a b) (x : a.1)
    : structure_iso_equiv i x = (iso_mor i).1 x
    := idpath.

End Iso.

(** Over a univalent precategory, the objects with an isomorphism from a
    given one form a contractible type. *)
Lemma contr_iso_univalent {C : PreCategory} (U : IsUnivalent C) (a : C)
  : Contr {b : C & Iso a b}.
Proof.
  exact (contr_equiv' {b : C & a = b}
           (equiv_functor_sigma_id (fun b => Build_Equiv _ _ idtoiso (U a b)))).
Qed.

(** * 2. Abelian groups *)

(** An abelian group structure on a type: an operation, a unit and an
    inverse satisfying the laws. *)
Definition abgroup_structure_on (X : Type) : Type
  := {op : X -> X -> X & {e : X & {inv : X -> X & IsAbGroup op e inv}}}.

(** Two group structures on one carrier with the same operation are
    equal, as the unit and the inverse are determined by it. *)
Lemma path_abgroup_structure `{Funext} {X : Type} (s t : abgroup_structure_on X)
  (h : forall x y, s.1 x y = t.1 x y)
  : s = t.
Proof.
  destruct s as [op [e [inv P]]], t as [op' [e' [inv' P']]]; cbn in h.
  assert (p : op = op') by (funext x y; exact (h x y)).
  destruct p.
  assert (q : e = e').
  { exact (monoid_unit_unique (unit := e') e (monoid_unit_l (unit := e))
      (monoid_unit_r (unit := e))). }
  destruct q.
  assert (r : inv = inv').
  { funext x. exact (group_inv_unique (inv := inv') x (inv x) (group_inv_r (inv := inv) x)). }
  destruct r.
  apply ap, ap, ap, path_ishprop.
Qed.

Section AbGroups.

  Context `{Funext}.

  (** Abelian group structures on sets, kept by the group
      homomorphisms. *)
  Definition abgroup_structure : NotionOfStructure hset_precategory
    := Build_NotionOfStructure hset_precategory (fun A => abgroup_structure_on A)
         (fun A B f s t => IsGroupHom s.1 t.1 f) _
         (fun A s => isgrouphom_id s.1)
         (fun A B C f g s t u h k => @isgrouphom_compose _ _ _ s.1 t.1 u.1 f g h k).

  Global Instance isstandard_abgroup_structure : IsStandardStructure abgroup_structure.
  Proof.
    intros A s t h _. exact (path_abgroup_structure s t (@grouphom_op _ _ _ _ idmap h)).
  Qed.

  (** The precategory of abelian groups. *)
  Definition abgroup_precategory : PreCategory
    := precategory_of_structures hset_precategory abgroup_structure.

  Example abgroup_precategory_hom (A B : HSet) (s : abgroup_structure_on A)
    (t : abgroup_structure_on B)
    : @hom abgroup_precategory _ (A; s) (B; t) = {f : A -> B & IsGroupHom s.1 t.1 f}
    := idpath.

  (** An abelian group as an object, and an object as an abelian
      group; the second undoes the first by the records' eta rule. *)
  Definition abgroup_object (G : AbGroup) : abgroup_precategory
    := (Build_HSet G; (abgroup_op G; (abgroup_unit G; (abgroup_inv G; abgroup_is_abgroup G)))).

  Definition object_abgroup (s : abgroup_precategory) : AbGroup
    := Build_AbGroup s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.

  Example object_abgroup_object (G : AbGroup) : object_abgroup (abgroup_object G) = G := idpath.

  (** The inverse of an equivalence that is a group homomorphism is
      one, so such an equivalence is an isomorphism. *)
  Definition abgroup_structure_iso {A B : HSet} {s : abgroup_structure_on A}
    {t : abgroup_structure_on B} (e : A <~> B) (h : IsGroupHom s.1 t.1 e)
    : @Iso abgroup_precategory (A; s) (B; t)
    := structure_iso abgroup_structure
         (fun A B e s t h => @isgrouphom_inverse _ _ s.1 t.1 e h _) e h.

  Example abgroup_structure_iso_mor {A B : HSet} {s : abgroup_structure_on A}
    {t : abgroup_structure_on B} (e : A <~> B) (h : IsGroupHom s.1 t.1 e)
    : (iso_mor (abgroup_structure_iso e h)).1 = e
    := idpath.

  (** The two-element group as an object: [true ⊕ true = false]. *)
  Example abgroup_object_xor : (abgroup_object bool_xor_group).2.1 true true = false
    := idpath.

End AbGroups.

(** Under Univalence the precategory of abelian groups is univalent. *)
Theorem isunivalent_abgroup_precategory `{Univalence} : IsUnivalent abgroup_precategory.
Proof. exact (isunivalent_structures _ _ isunivalent_hset). Qed.
