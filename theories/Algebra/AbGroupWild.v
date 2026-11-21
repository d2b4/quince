(** The wild 1-category of abelian groups. Its objects are the abelian
    groups [AbGroup] themselves, a morphism [A $-> B] is a map with a
    proof that it is a homomorphism, [AbHom.hom_carrier], and a 2-cell
    between two morphisms is a pointwise homotopy of their maps. The
    forgetful map to [Type] is a 1-functor, and under [Funext] the
    category has morphism extensionality.

    Re-proved from Coq-HoTT Algebra.Groups.Group ([isgraph_group] to
    [hasmorext_group]) and Algebra.AbGroups.AbelianGroup
    ([isgraph_abgroup] to [hasmorext_abgroup]). Coq-HoTT builds the
    category of groups and induces that of abelian groups from it along
    [abgroup_group]; here the structure is given on [AbGroup] at once,
    with homomorphisms the unbundled [GroupHom.IsGroupHom], since
    Quince has no wild category of groups. [AlgebraPrecategory]'s
    [abgroup_precategory] is the same category with objects the sets
    carrying an abelian group structure; the one here has [AbGroup] as
    objects, as [AbSES] and [AbExt] take them.

    Contents:
    1. Morphisms, identities and composites
    2. 2-cells, and the wild 1-category
    3. The forgetful functor, and morphism extensionality

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Group (`isgraph_group` to
    `hasmorext_group`), HoTT.Algebra.AbGroups.AbelianGroup (`isgraph_abgroup`
    to `hasmorext_abgroup`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    63 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Categories Require Import Category WildCore WildStrong WildUniverse.
From Quince.Algebra Require Import GroupHom.

Local Open Scope wild_scope.

(** * 1. Morphisms, identities and composites *)

Global Instance hom_abgroup : Hom AbGroup
  := fun A B => {f : A -> B & IsGroupHom (abgroup_op A) (abgroup_op B) f}.

Global Instance catid_abgroup : CatId AbGroup
  := fun A => (idmap; isgrouphom_id _).

Global Instance catcomp_abgroup : CatComp AbGroup
  := fun A B C f g => (g.1 o f.1; @isgrouphom_compose _ _ _ _ _ _ f.1 g.1 f.2 g.2).

(** A morphism of abelian groups, from a homomorphism. *)
Definition abgroup_hom {A B : AbGroup} (f : A -> B)
  `{hf : !IsGroupHom (abgroup_op A) (abgroup_op B) f} : A $-> B
  := (f; hf).

Example cat_comp_abgroup_apply {A B C : AbGroup} (f : A $-> B) (g : B $-> C) (a : A)
  : (cat_comp f g).1 a = g.1 (f.1 a)
  := idpath.

Example cat_id_abgroup_apply (A : AbGroup) (a : A) : (cat_id A).1 a = a
  := idpath.

Example abgroup_hom_apply {A B : AbGroup} (f : A -> B)
  `{!IsGroupHom (abgroup_op A) (abgroup_op B) f} (a : A)
  : (abgroup_hom f).1 a = f a
  := idpath.

(** * 2. 2-cells, and the wild 1-category *)

Global Instance is2graph_abgroup : Is2Graph AbGroup
  := fun A B (f g : A $-> B) => f.1 == g.1.

Global Instance catid_abgroup_hom {A B : AbGroup} : CatId (A $-> B)
  := fun f a => idpath.

Global Instance catcomp_abgroup_hom {A B : AbGroup} : CatComp (A $-> B)
  := fun f g h (p : f.1 == g.1) (q : g.1 == h.1) a => p a @ q a.

Global Instance is0gpd_abgroup_hom {A B : AbGroup} : Is0Gpd (A $-> B)
  := fun f g (p : f.1 == g.1) a => (p a)^.

Global Instance is0functor_abgroup_postcomp {A B C : AbGroup} (h : B $-> C)
  : Is0Functor (cat_postcomp A h)
  := fun f g (p : f.1 == g.1) a => ap h.1 (p a).

Global Instance is0functor_abgroup_precomp {A B C : AbGroup} (h : A $-> B)
  : Is0Functor (cat_precomp C h)
  := fun f g (p : f.1 == g.1) a => p (h.1 a).

Global Instance is1cat_abgroup : Is1Cat AbGroup.
Proof.
  snapply Build_Is1Cat; try exact _; intros; intro; reflexivity.
Defined. (* data: a wild-category structure, its cells computed with *)

Example cat_idl_abgroup {A B : AbGroup} (f : A $-> B) (a : A)
  : cat_idl f a = idpath
  := idpath.

(** * 3. The forgetful functor, and morphism extensionality *)

Global Instance is0functor_abgroup_carrier : Is0Functor abgroup_carrier
  := fun A B f => f.1.

Global Instance is1functor_abgroup_carrier : Is1Functor abgroup_carrier.
Proof.
  snapply Build_Is1Functor.
  - intros A B f g p; exact p.
  - intros A a; reflexivity.
  - intros A B C f g a; reflexivity.
Defined. (* data: the functor's cells, computed with *)

Example fmap_abgroup_carrier {A B : AbGroup} (f : A $-> B)
  : fmap abgroup_carrier f = f.1
  := idpath.

Global Instance hasmorext_abgroup `{Funext} : HasMorExt AbGroup.
Proof.
  intros A B f g.
  srefine (isequiv_homotopic (apD10 o pr1_path) _).
  - srapply isequiv_compose.
    srapply isequiv_pr1_path_hprop; intro; apply ishprop_isgrouphom.
  - intros []; reflexivity.
Defined. (* data: an equivalence, inverted to build paths of morphisms *)
