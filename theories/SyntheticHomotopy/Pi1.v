(** The fundamental group. For a pointed type [X], the set
    [Tr 0 (loops X)] of loops up to homotopy is a group under
    concatenation, with the constant loop as unit and reversal as
    inverse: a [Group] of Hierarchy/AlgebraStructures. A pointed map
    [f : X ->* Y] acts on it through its action on loops, [loops_fun]
    of Algebra/OoGroup; this is a homomorphism, and composites and the
    identity act as composites and the identity.

    Re-proved from Coq-HoTT Homotopy.HomotopyGroup ([Pi1],
    [is0functor_pi1], [is1functor_pi1]) onto Quince's [Group] and
    [IsGroupHom], without the wild-category instances: of
    [is1functor_pi1], the identity and composition laws, pointwise, and
    not the action of pointed homotopies; the operations
    are defined by recursion on the truncation, so they compute on
    [tr], where upstream builds them with [strip_truncations].

    Contents:
    1. The group of loops up to homotopy
    2. The homomorphism of a pointed map

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HomotopyGroup (Pi1,
    is0functor_pi1, is1functor_pi1 without the action of homotopies); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 465 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Pointed.Core Pointed.Loops Truncations.Core.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom OoGroup.

Local Open Scope pointed_scope.

(** * 1. The group of loops up to homotopy *)

Section Pi1.

  Context (X : pType).

  Definition pi1_op (a b : Tr 0 (loops X)) : Tr 0 (loops X)
    := Trunc_rec (fun p => Trunc_rec (fun q => tr (p @ q)) b) a.

  Definition pi1_unit : Tr 0 (loops X) := tr 1.

  Definition pi1_inv : Tr 0 (loops X) -> Tr 0 (loops X) := Trunc_rec (fun p => tr p^).

  Example pi1_op_tr (p q : loops X) : pi1_op (tr p) (tr q) = tr (p @ q) := idpath.

  Example pi1_inv_tr (p : loops X) : pi1_inv (tr p) = tr p^ := idpath.

  Global Instance isgroup_pi1 : IsGroup pi1_op pi1_unit pi1_inv.
  Proof.
    repeat split.
    - exact _.
    - intros a b c. strip_truncations. exact (ap tr (concat_p_pp a b c)).
    - intro a. strip_truncations. exact (ap tr (concat_1p a)).
    - intro a. strip_truncations. exact (ap tr (concat_p1 a)).
    - intro a. strip_truncations. exact (ap tr (concat_Vp a)).
    - intro a. strip_truncations. exact (ap tr (concat_pV a)).
  Qed.

End Pi1.

Definition Pi1 (X : pType) : Group
  := Build_Group (Tr 0 (loops X)) (pi1_op X) (pi1_unit X) (pi1_inv X) _.

Example Pi1_unit (X : pType) : group_unit (Pi1 X) = tr 1 := idpath.

(** * 2. The homomorphism of a pointed map *)

Definition pi1_fmap {X Y : pType} (f : X ->* Y) : Pi1 X -> Pi1 Y
  := Trunc_rec (fun p => tr (loops_fun f p)).

Example pi1_fmap_tr {X Y : pType} (f : X ->* Y) (p : loops X)
  : pi1_fmap f (tr p) = tr (loops_fun f p) := idpath.

Global Instance isgrouphom_pi1_fmap {X Y : pType} (f : X ->* Y)
  : IsGroupHom (pi1_op X) (pi1_op Y) (pi1_fmap f).
Proof.
  constructor. intros a b. strip_truncations. exact (ap tr (loops_fun_pp f a b)).
Qed.

Lemma pi1_fmap_compose {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y) (a : Pi1 X)
  : pi1_fmap (g o* f) a = pi1_fmap g (pi1_fmap f a).
Proof. strip_truncations. exact (ap tr (loops_fun_compose g f a)). Qed.

Lemma pi1_fmap_idmap {X : pType} (a : Pi1 X) : pi1_fmap (@pmap_idmap X) a = a.
Proof. strip_truncations. exact (ap tr (loops_fun_idmap a)). Qed.
