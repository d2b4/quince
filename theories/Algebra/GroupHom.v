(** Group homomorphisms. For groups given by explicit operations, units
    and inverses, as in Hierarchy/Monoid, a homomorphism is a map
    preserving the operation; it then preserves the unit, by cancelling
    [f e · f e = f e], and inverses, by uniqueness of inverses. The
    identity and composites of homomorphisms are homomorphisms, and so
    is the inverse of a homomorphism that is an equivalence.

    Re-proved from Coq-HoTT Algebra.Groups.Group ([IsSemiGroupPreserving],
    [grp_homo_unit], [grp_homo_inv], [grp_homo_id], [grp_homo_compose],
    [grp_iso_inverse]) onto the Quince tower: the homomorphism is a
    class over a map between carriers with explicit operations, not a
    wild-category morphism of bundled groups.

    Contents:
    1. Homomorphisms
    2. Identities, composites and inverses
    3. Examples

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Group; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1311 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group.

(** * 1. Homomorphisms *)

Class IsGroupHom {A B : Type} (opA : A -> A -> A) (opB : B -> B -> B) (f : A -> B) := {
  grouphom_op : forall x y : A, f (opA x y) = opB (f x) (f y) }.

Arguments grouphom_op {A B opA opB} f {_} x y.

Global Instance ishprop_isgrouphom `{Funext} {A B : Type} (opA : A -> A -> A)
  (opB : B -> B -> B) `{IsHSet B} (f : A -> B) : IsHProp (IsGroupHom opA opB f).
Proof.
  apply hprop_allpath. intros [p] [q].
  apply ap. apply path_ishprop.
Qed.

Section Hom.

  Context {A B : Type} {opA : A -> A -> A} {eA : A} {invA : A -> A}
    {opB : B -> B -> B} {eB : B} {invB : B -> B}
    `{!IsGroup opA eA invA} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom opA opB f}.

  Lemma grouphom_unit : f eA = eB.
  Proof.
    apply (group_cancel_l (f eA)).
    exact ((grouphom_op f eA eA)^ @ ap f (monoid_unit_l eA) @ (monoid_unit_r (f eA))^).
  Qed.

  Lemma grouphom_inv (x : A) : f (invA x) = invB (f x).
  Proof.
    apply group_inv_unique.
    exact ((grouphom_op f x (invA x))^ @ ap f (group_inv_r x) @ grouphom_unit).
  Qed.

End Hom.

(** * 2. Identities, composites and inverses *)

Global Instance isgrouphom_id {A : Type} (op : A -> A -> A) : IsGroupHom op op idmap
  := Build_IsGroupHom A A op op idmap (fun _ _ => idpath).

Global Instance isgrouphom_compose {A B C : Type} {opA : A -> A -> A} {opB : B -> B -> B}
  {opC : C -> C -> C} (f : A -> B) (g : B -> C) `{!IsGroupHom opA opB f} `{!IsGroupHom opB opC g}
  : IsGroupHom opA opC (g o f)
  := Build_IsGroupHom A C opA opC (g o f)
       (fun x y => ap g (grouphom_op f x y) @ grouphom_op g (f x) (f y)).

Definition isgrouphom_inverse {A B : Type} {opA : A -> A -> A} {opB : B -> B -> B}
  (f : A -> B) `{!IsGroupHom opA opB f} `{!IsEquiv f} : IsGroupHom opB opA f^-1.
Proof.
  constructor. intros x y. apply (equiv_inj f).
  refine (eisretr f _ @ _ @ (grouphom_op f _ _)^).
  exact (ap011 opB (eisretr f x)^ (eisretr f y)^).
Qed.

(** * 3. Examples *)

Example isgrouphom_xorb_id : IsGroupHom xorb xorb idmap := _.

(** The constant map at the unit is a homomorphism. *)
Definition isgrouphom_const_false : IsGroupHom xorb xorb (fun _ => false)
  := Build_IsGroupHom Bool Bool xorb xorb (fun _ => false) (fun _ _ => idpath).

Example grouphom_op_const_false
  : @grouphom_op _ _ _ _ (fun _ => false) isgrouphom_const_false true true = idpath := idpath.

Example isgrouphom_xorb_compose : IsGroupHom xorb xorb (idmap o idmap) := _.
