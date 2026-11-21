(** The wild category of ∞-groups. It is the one induced from the wild
    category of pointed types along [classifying_space]: an arrow
    [G $-> H] is a homomorphism [ooGroupHom G H], a pointed map of
    classifying spaces, and a 2-cell between two homomorphisms is a
    pointed homotopy. Identities and composites are [grouphom_idmap]
    and [grouphom_compose] by [idpath], and [classifying_space] is a
    1-functor to [pType] that acts on arrows and 2-cells as the
    identity.

    Re-proved from Coq-HoTT Algebra.ooGroup ([isgraph_oogroup],
    [is01cat_oogroup], [is2graph_oogroup], [is1cat_oogroup]; the module
    names no author), with upstream's construction: Quince's
    [Categories/WildOpposite] gives the induced structure and
    [Categories/WildPType] the wild category of pointed types. The
    instances [is0functor_group_to_oogroup] and
    [is1functor_group_to_oogroup] are left out, since Quince has no
    wild category of groups; their action on arrows is
    SyntheticHomotopy/ClassifyingSpaceHom's [group_to_oogroup_fmap].

    Contents:
    1. ∞-groups as a wild 1-category
    2. The classifying space as a 1-functor

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.ooGroup (the wild-category
    instances); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 296 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Categories Require Import Category WildCore WildOpposite WildPType.
From Quince.Algebra Require Import OoGroup.

Local Open Scope pointed_scope.
Local Open Scope wild_scope.

(** * 1. ∞-groups as a wild 1-category *)

Global Instance hom_oogroup : Hom ooGroup := hom_induced classifying_space.

Global Instance catid_oogroup : CatId ooGroup := catid_induced classifying_space.

Global Instance catcomp_oogroup : CatComp ooGroup
  := catcomp_induced classifying_space.

Global Instance is2graph_oogroup : Is2Graph ooGroup
  := is2graph_induced classifying_space.

Global Instance is1cat_oogroup : Is1Cat ooGroup := is1cat_induced classifying_space.

(** The arrows are the homomorphisms, with their identities and
    composites. *)
Example hom_oogroup_grouphom (G H : ooGroup) : (G $-> H) = ooGroupHom G H
  := idpath.

Example cat_id_oogroup (G : ooGroup) : cat_id G = grouphom_idmap G
  := idpath.

Example cat_comp_oogroup {G H K : ooGroup} (φ : G $-> H) (ψ : H $-> K)
  : cat_comp φ ψ = grouphom_compose ψ φ
  := idpath.

(** A 2-cell is a pointed homotopy of maps of classifying spaces. *)
Example hom2_oogroup {G H : ooGroup} (φ ψ : G $-> H) : (φ $-> ψ) = (φ ==* ψ)
  := idpath.

(** The identity homomorphism acts on elements as the identity. *)
Example cat_id_oogroup_apply (G : ooGroup) (g : G) : grouphom_fun (cat_id G) g = g.
Proof.
  unfold grouphom_fun, loops_fun; simpl.
  exact (concat_1p _ @ concat_p1 _ @ ap_idmap g).
Qed.

(** * 2. The classifying space as a 1-functor *)

Global Instance is0functor_classifying_space : Is0Functor classifying_space
  := is0functor_induced classifying_space.

Global Instance is1functor_classifying_space : Is1Functor classifying_space
  := is1functor_induced classifying_space.

Example fmap_classifying_space {G H : ooGroup} (φ : G $-> H)
  : fmap classifying_space φ = φ
  := idpath.
