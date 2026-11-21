(** Paths between abelian groups. An isomorphism of abelian groups is
    an equivalence of carriers preserving the operation; under
    univalence, paths in [AbGroup] are equivalent to isomorphisms
    ([equiv_path_abgroup]), the structure identity principle for
    abelian groups. So a statement about an isomorphism holds of all
    isomorphisms once it holds of the identity ([abgroup_iso_ind]), and
    the type of isomorphisms between two groups is a set.

    The unit and the inverse of a group are determined by its
    operation, so an isomorphism preserves them
    ([GroupHom.grouphom_unit], [grouphom_inv]) and its type records
    only the operation. The type of groups with an isomorphism from [G]
    is contractible, an identity system, as a retract of the objects of
    AlgebraPrecategory's [abgroup_precategory] with an isomorphism from
    [G], which the structure identity principle makes univalent.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbelianGroup
    ([equiv_path_abgroup]) and Algebra.Groups.Group ([equiv_path_group'])
    onto the record [AbGroup] of [Hierarchy.AlgebraStructures]; Coq-HoTT
    goes through its groups, whose operations are classes, and its
    record [GroupIsomorphism].

    Contents:
    1. Isomorphisms of abelian groups
    2. The structure identity principle

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.AbelianGroup
    (`equiv_path_abgroup`), with HoTT.Algebra.Groups.Group
    (`equiv_path_group'`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    1644 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Homotopy.IdentitySystems.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Iso.
From Quince.Algebra Require Import GroupHom AlgebraPrecategory.

(** * 1. Isomorphisms of abelian groups *)

(** An isomorphism: an equivalence of carriers preserving the
    operation. *)
Definition AbGroupIso (G H : AbGroup) : Type
  := {f : G <~> H & IsGroupHom (abgroup_op G) (abgroup_op H) f}.

Definition abgroup_iso_equiv {G H : AbGroup} (f : AbGroupIso G H) : G <~> H := f.1.

Coercion abgroup_iso_equiv : AbGroupIso >-> Equiv.

Global Instance isgrouphom_abgroup_iso {G H : AbGroup} (f : AbGroupIso G H)
  : IsGroupHom (abgroup_op G) (abgroup_op H) f
  := f.2.

Definition abgroup_iso_id (G : AbGroup) : AbGroupIso G G
  := (equiv_idmap G; isgrouphom_id _).

Example abgroup_iso_id_apply (G : AbGroup) (x : G) : abgroup_iso_id G x = x := idpath.

Definition abgroup_iso_inverse {G H : AbGroup} (f : AbGroupIso G H) : AbGroupIso H G
  := (f^-1%equiv; isgrouphom_inverse f).

Definition abgroup_iso_compose {G H K : AbGroup} (g : AbGroupIso H K) (f : AbGroupIso G H)
  : AbGroupIso G K
  := (equiv_compose' (abgroup_iso_equiv g) (abgroup_iso_equiv f); isgrouphom_compose _ _).

(** Two isomorphisms are equal when their maps are. *)
Definition path_abgroup_iso `{Funext} {G H : AbGroup} {f g : AbGroupIso G H}
  (h : forall x, f x = g x)
  : f = g
  := path_sigma_hprop _ _ (path_equiv (path_forall _ _ h)).

Global Instance ishset_abgroup_iso `{Funext} (G G' : AbGroup) : IsHSet (AbGroupIso G G').
Proof.
  apply istrunc_sigma.
Qed.

(** * 2. The structure identity principle *)

(** The groups with an isomorphism from [G] form a contractible type: a
    retract of the objects of the univalent [abgroup_precategory] with
    an isomorphism from [G]. *)
Global Instance contr_abgroup_iso `{Univalence} (G : AbGroup)
  : Contr {H : AbGroup & AbGroupIso G H}.
Proof.
  snapply (@contr_retract _ _
    (contr_iso_univalent isunivalent_abgroup_precategory (abgroup_object G))).
  - intros [t i]. exact (object_abgroup t; (structure_iso_equiv _ i; (iso_mor i).2)).
  - intros [K f]. exact (abgroup_object K;
      abgroup_structure_iso (s := (abgroup_object G).2) (t := (abgroup_object K).2) f.1 f.2).
  - intros [K f]. apply (path_sigma' _ idpath). apply path_abgroup_iso. intro x. reflexivity.
Qed.

(** Paths between abelian groups are isomorphisms. *)
Definition equiv_path_abgroup `{Univalence} {G H : AbGroup} : AbGroupIso G H <~> G = H
  := equiv_path_from_contr G (AbGroupIso G) (abgroup_iso_id G) _ H.

(** A path from the identity, read back, is the identity. *)
Example equiv_path_abgroup_inv_idpath `{Univalence} (G : AbGroup)
  : equiv_path_abgroup^-1 (idpath G) = abgroup_iso_id G
  := idpath.

(** Induction on isomorphisms: a statement about every isomorphism out
    of [G] holds once it holds of the identity. *)
Definition abgroup_iso_ind `{Univalence} {G : AbGroup}
  (P : forall H, AbGroupIso G H -> Type) (d : P G (abgroup_iso_id G))
  {H : AbGroup} (f : AbGroupIso G H)
  : P H f
  := transport (fun x : {H : AbGroup & AbGroupIso G H} => P x.1 x.2)
       (path_contr (G; abgroup_iso_id G) (H; f)) d.
