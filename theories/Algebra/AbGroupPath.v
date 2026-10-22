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
    only the operation. The proof contracts the type of groups with an
    isomorphism from [G], as an identity system: [path_abgroup_structure]
    identifies two group structures on one carrier whose operations
    agree.

    Re-proved from Coq-HoTT Algebra.AbGroups.AbelianGroup
    ([equiv_path_abgroup]) and Algebra.Groups.Group ([equiv_path_group'])
    onto the record [AbGroup] of [Hierarchy.AlgebraStructures]; Coq-HoTT
    goes through its groups, whose operations are classes, and its
    record [GroupIsomorphism].

    Contents:
    1. Isomorphisms of abelian groups
    2. The structure identity principle

    Layer: Algebra.
    Dependencies: GroupHom; Hierarchy Operations, Notations, Monoid,
    Group, AlgebraStructures; HoTT Basics, Types,
    Homotopy.IdentitySystems.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Homotopy.IdentitySystems.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom.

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

Local Definition issig_abgroup
  : {X : Type & {op : X -> X -> X & {e : X & {inv : X -> X & IsAbGroup op e inv}}}}
    <~> AbGroup
  := ltac:(issig).

(** Two group structures on one carrier with the same operation are
    equal, as the unit and the inverse are determined by it. *)
Lemma path_abgroup_structure `{Funext} {X : Type} {op : X -> X -> X} {e : X} {inv : X -> X}
  (P : IsAbGroup op e inv) {op' : X -> X -> X} {e' : X} {inv' : X -> X}
  (P' : IsAbGroup op' e' inv') (h : forall x y, op x y = op' x y)
  : ((op; (e; (inv; P))) : {op : X -> X -> X & {e : X & {inv : X -> X & IsAbGroup op e inv}}})
    = (op'; (e'; (inv'; P'))).
Proof.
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

(** The groups with an isomorphism from [G] form a contractible type. *)
Global Instance contr_abgroup_iso `{Univalence} (G : AbGroup)
  : Contr {H : AbGroup & AbGroupIso G H}.
Proof.
  refine (contr_equiv' {X : {X : Type & {op : X -> X -> X & {e : X & {inv : X -> X &
      IsAbGroup op e inv}}}} & {f : G <~> X.1 & IsGroupHom (abgroup_op G) X.2.1 f}} _).
  { exact (equiv_functor_sigma' (Q := fun H => AbGroupIso G H) issig_abgroup
      (fun _ => equiv_idmap)). }
  simple refine (contr_sigma_sigma _ _ (fun X : Type => G <~> X)
    (fun X s f => IsGroupHom (abgroup_op G) s.1 f) (abgroup_carrier G) (equiv_idmap G)).
  cbn.
  refine (Build_Contr _ ((abgroup_op G; (abgroup_unit G; (abgroup_inv G; abgroup_is_abgroup G)));
    isgrouphom_id _) _).
  intros [[op [e [inv P]]] h].
  apply path_sigma_hprop; cbn.
  exact (path_abgroup_structure _ _ (fun x y => grouphom_op idmap x y)).
Defined. (* data: a center and contraction, computed with *)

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
