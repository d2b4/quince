(** Paths between groups. Under univalence, paths in [Group] are
    equivalent to isomorphisms ([equiv_path_group]), the structure
    identity principle for groups. So a statement about an isomorphism
    holds of all isomorphisms once it holds of the identity
    ([group_iso_ind]), the path an isomorphism gives transports
    elements along its map ([transport_equiv_path_group]), and the type
    of isomorphisms between two groups is a set.

    An isomorphism is SubgroupFactor's [GroupIso]: an equivalence of
    carriers preserving the operation. The unit and the inverse of a
    group are determined by its operation, so two group structures on
    one carrier with the same operation are equal
    ([path_group_structure]); group structures on sets, kept by the
    group homomorphisms, then form a standard notion of structure, and
    the precategory of groups is univalent
    ([isunivalent_group_precategory]). The type of groups with an
    isomorphism from [G] is contractible, a retract of the objects of
    that precategory with an isomorphism from [G], so it is an identity
    system. AbGroupPath does the same for abelian groups.

    Re-proved from Coq-HoTT Algebra.Groups.Group ([equiv_path_group'],
    [equiv_path_group]) onto the record [Group] of
    [Hierarchy.AlgebraStructures]. Coq-HoTT's groups take their
    operations as classes and its proof contracts the structures
    directly; here the contraction comes from the univalent
    precategory of structures. Coq-HoTT's [equiv_path_group] only
    restates [equiv_path_group'] with named universes, which this file
    does not need.

    Contents:
    1. The univalent precategory of groups
    2. The structure identity principle

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Group
    (`equiv_path_group'`, `equiv_path_group`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 41 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet Homotopy.IdentitySystems.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category Iso Univalent Structure.
From Quince.Algebra Require Import GroupHom AlgebraPrecategory SubgroupFactor.

Local Open Scope hierarchy_scope.

(** * 1. The univalent precategory of groups *)

(** A group structure on a type: an operation, a unit and an inverse
    satisfying the laws. *)
Definition group_structure_on (X : Type) : Type
  := {op : X -> X -> X & {e : X & {inv : X -> X & IsGroup op e inv}}}.

(** Two group structures on one carrier with the same operation are
    equal, as the unit and the inverse are determined by it. *)
Lemma path_group_structure `{Funext} {X : Type} (s t : group_structure_on X)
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

Section Groups.

  Context `{Funext}.

  (** Group structures on sets, kept by the group homomorphisms. *)
  Definition group_structure : NotionOfStructure hset_precategory
    := Build_NotionOfStructure hset_precategory (fun A => group_structure_on A)
         (fun A B f s t => IsGroupHom s.1 t.1 f) _
         (fun A s => isgrouphom_id s.1)
         (fun A B C f g s t u h k => @isgrouphom_compose _ _ _ s.1 t.1 u.1 f g h k).

  Global Instance isstandard_group_structure : IsStandardStructure group_structure.
  Proof.
    intros A s t h _. exact (path_group_structure s t (@grouphom_op _ _ _ _ idmap h)).
  Qed.

  (** The precategory of groups. *)
  Definition group_precategory : PreCategory
    := precategory_of_structures hset_precategory group_structure.

  Example group_precategory_hom (A B : HSet) (s : group_structure_on A)
    (t : group_structure_on B)
    : @hom group_precategory _ (A; s) (B; t) = {f : A -> B & IsGroupHom s.1 t.1 f}
    := idpath.

  (** A group as an object, and an object as a group; the second
      undoes the first by the records' eta rule. *)
  Definition group_object (G : Group) : group_precategory
    := (Build_HSet G; (group_op G; (group_unit G; (group_inv G; group_is_group G)))).

  Definition object_group (s : group_precategory) : Group
    := Build_Group s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.

  Example object_group_object (G : Group) : object_group (group_object G) = G := idpath.

  (** The inverse of an equivalence that is a group homomorphism is
      one, so such an equivalence is an isomorphism. *)
  Definition group_structure_iso {A B : HSet} {s : group_structure_on A}
    {t : group_structure_on B} (e : A <~> B) (h : IsGroupHom s.1 t.1 e)
    : @Iso group_precategory (A; s) (B; t)
    := structure_iso group_structure
         (fun A B e s t h => @isgrouphom_inverse _ _ s.1 t.1 e h _) e h.

  Example group_structure_iso_mor {A B : HSet} {s : group_structure_on A}
    {t : group_structure_on B} (e : A <~> B) (h : IsGroupHom s.1 t.1 e)
    : (iso_mor (group_structure_iso e h)).1 = e
    := idpath.

  (** The two-element group as an object: [true ⊕ true = false]. *)
  Example group_object_xor
    : (group_object (Build_Group Bool xorb false idmap (abgroup_group (IsAbGroup := isabgroup_xorb)))).2.1 true true = false
    := idpath.

End Groups.

(** Under Univalence the precategory of groups is univalent. *)
Theorem isunivalent_group_precategory `{Univalence} : IsUnivalent group_precategory.
Proof. exact (isunivalent_structures _ _ isunivalent_hset). Qed.

(** * 2. The structure identity principle *)

(** Two isomorphisms are equal when their maps are. *)
Definition path_group_iso `{Funext} {G H : Group} {f g : GroupIso G H}
  (h : forall x, f x = g x)
  : f = g
  := path_sigma_hprop _ _ (path_equiv (path_forall _ _ h)).

Global Instance ishset_group_iso `{Funext} (G G' : Group) : IsHSet (GroupIso G G').
Proof.
  apply istrunc_sigma.
Qed.

(** The groups with an isomorphism from [G] form a contractible type: a
    retract of the objects of the univalent [group_precategory] with an
    isomorphism from [G]. *)
Global Instance contr_group_iso `{Univalence} (G : Group)
  : Contr {H : Group & GroupIso G H}.
Proof.
  snapply (@contr_retract _ _
    (contr_iso_univalent isunivalent_group_precategory (group_object G))).
  - intros [t i]. exact (object_group t; (structure_iso_equiv _ i; (iso_mor i).2)).
  - intros [K f]. exact (group_object K;
      group_structure_iso (s := (group_object G).2) (t := (group_object K).2) f.1 f.2).
  - intros [K f]. apply (path_sigma' _ idpath). apply path_group_iso. intro x. reflexivity.
Qed.

(** The structure identity principle: paths between groups are
    isomorphisms. Coq-HoTT's [equiv_path_group']. *)
Definition equiv_path_group `{Univalence} {G H : Group} : GroupIso G H <~> G = H
  := equiv_path_from_contr G (GroupIso G) (group_iso_id G) _ H.

(** A path from the identity, read back, is the identity. *)
Example equiv_path_group_inv_idpath `{Univalence} (G : Group)
  : equiv_path_group^-1 (idpath G) = group_iso_id G
  := idpath.

(** Induction on isomorphisms: a statement about every isomorphism out
    of [G] holds once it holds of the identity. *)
Definition group_iso_ind `{Univalence} {G : Group}
  (P : forall H, GroupIso G H -> Type) (d : P G (group_iso_id G))
  {H : Group} (f : GroupIso G H)
  : P H f
  := transport (fun x : {H : Group & GroupIso G H} => P x.1 x.2)
       (path_contr (G; group_iso_id G) (H; f)) d.

Example group_iso_ind_id `{Univalence} {G : Group}
  (P : forall H, GroupIso G H -> Type) (d : P G (group_iso_id G))
  : group_iso_ind P d (group_iso_id G) = d.
Proof.
  unfold group_iso_ind. rewrite (path_contr (path_contr _ _) idpath). reflexivity.
Qed.

(** The path an isomorphism gives transports elements along its map. *)
Lemma transport_equiv_path_group `{Univalence} {G K : Group} (f : GroupIso G K) (x : G)
  : transport (fun L : Group => L) (equiv_path_group f) x = f x.
Proof.
  revert K f. snapply group_iso_ind.
  exact (ap (fun p => transport (fun L : Group => L) p x) (eisretr (@equiv_path_group _ G G) idpath)).
Qed.
