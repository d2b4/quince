(** The classifying space of an abelian group is an H-space. For an
    abelian group [A], the two copies of the identity commute, so
    SyntheticHomotopy/ClassifyingSpaceRec2's [bg_fmap11] of them is a
    multiplication [B A -> B A -> B A] ([bg_mul]); at the base point on
    either side it is [B] of the identity, so the base point is a unit
    on both sides ([ishspace_bg]). An abelian group is a group by forgetting
    commutativity ([group_of_abgroup]).

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.ClassifyingSpace.Core, section [HSpace_bg] (lines 738–773,
    without [bg_mul_symm], which no Quince file uses); the Coq-HoTT
    contributors. Upstream's [fmap11_B grp_homo_id
    grp_homo_id commutativity] is [bg_fmap11 idmap idmap abgroup_comm],
    and upstream's definitional [bg_mul b bbase ≡ fmap B grp_homo_id]
    is here the propositional [bg_fmap11_bbase'], so the right unit law
    is [bg_fmap11_bbase'] followed by [bg_fmap_idmap].

    Contents:
    1. Abelian groups as groups
    2. The H-space [B A]

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Core (section
    HSpace_bg, lines 738–773: bg_mul, bg_mul_left_id, bg_mul_right_id,
    ishspace_bg; not bg_mul_symm); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 29 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Truncations.Core.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceFunctor
  ClassifyingSpaceRec2 HSpace.

Local Open Scope pointed_scope.

(** * 1. Abelian groups as groups *)

Definition group_of_abgroup (A : AbGroup) : Group
  := Build_Group A (abgroup_op A) (abgroup_unit A) (abgroup_inv A) _.

Example group_of_abgroup_op (A : AbGroup) (a b : A)
  : group_op (group_of_abgroup A) a b = abgroup_op A a b := idpath.

(** * 2. The H-space [B A] *)

Section HSpaceBG.

  Context {A : AbGroup}.

  Local Notation G := (group_of_abgroup A).

  Definition bg_mul : ClassifyingSpace G -> ClassifyingSpace G -> ClassifyingSpace G
    := bg_fmap11 (G := G) (H := G) (K := G) idmap idmap abgroup_comm.

  (** On the right of the base point it is [B] of the identity. *)
  Example bg_mul_bbase_l (b : ClassifyingSpace G) : bg_mul bbase b = bg_fmap idmap b
    := idpath.

  Definition bg_mul_left_id (b : ClassifyingSpace G) : bg_mul bbase b = b
    := bg_fmap_idmap b.

  Definition bg_mul_right_id (b : ClassifyingSpace G) : bg_mul b bbase = b
    := bg_fmap11_bbase' idmap idmap abgroup_comm b @ bg_fmap_idmap b.

  Global Instance ishspace_bg : IsHSpace (pClassifyingSpace G)
    := Build_IsHSpace (pClassifyingSpace G) bg_mul bg_mul_left_id bg_mul_right_id.

  Example ishspace_bg_mult (a b : ClassifyingSpace G)
    : hspace_op (X := pClassifyingSpace G) a b = bg_mul a b := idpath.

End HSpaceBG.
