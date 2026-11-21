(** Pointed types and pointed maps as a wild category. [pType] is a
    graph whose arrows are pointed maps [X ->* Y], and each
    [pForall A P] is a graph whose arrows are pointed homotopies, so the
    2-cells of [pType] are pointed homotopies ([hom_ptype],
    [hom_pforall]). With identities and composites of pointed maps,
    [pType] is a wild 1-category ([is1cat_ptype]); each [pForall A P] is
    a 1-groupoid ([is1gpd_pforall]); the unit type is a zero object, so
    [pType] is a pointed category whose zero morphisms are the constant
    maps ([ispointedcat_ptype]); and forgetting the base point is a
    1-functor to [Type] ([is1functor_pointed_type]).

    Adapted from Coq-HoTT (commit fd312335), module Pointed.Core (lines
    535-625, 705-718); the Coq-HoTT contributors. The module is in the
    closed core of Coq-HoTT and is imported (docs/standards/kernel.md),
    but its wild-category instances are named in Coq-HoTT's WildCat,
    above the kernel line, so they are re-proved here onto Quince's wild
    categories, with upstream's proofs, over the module's own pointed
    maps, homotopies and their laws. Composition is diagrammatic, as in
    [WildCore]: [cat_comp f g] is [g o* f], and [cat_comp p q] of
    pointed homotopies is [p @* q].

    Contents:
    1. Graphs of pointed maps and pointed homotopies
    2. Pointed types as a 1-category
    3. The zero object and the forgetful functor

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Pointed.Core (lines 535–625, 705–718:
    pType and pForall as graphs, 0-coherent categories, is1cat_ptype,
    is1cat_pforall, is1gpd_pforall, ispointedcat_ptype, the forgetful
    functor); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 91 upstream
    lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Categories Require Import Category WildCore WildStrong
  WildGroupoid WildPointed WildUniverse.

Local Open Scope pointed_scope.
Local Open Scope wild_scope.

(** * 1. Graphs of pointed maps and pointed homotopies *)

(** The definitions for [pForall] also give the higher structure of
    [pType], since [X ->* Y] is [pForall X (pfam_const Y)]. *)
Global Instance hom_ptype : Hom pType := fun X Y => X ->* Y.

Global Instance hom_pforall (A : pType) (P : pFam A) : Hom (pForall A P)
  := pHomotopy.

Global Instance catid_ptype : CatId pType := @pmap_idmap.

Global Instance catcomp_ptype : CatComp pType
  := fun X Y Z f g => g o* f.

Global Instance catid_pforall (A : pType) (P : pFam A) : CatId (pForall A P)
  := phomotopy_reflexive.

Global Instance catcomp_pforall (A : pType) (P : pFam A)
  : CatComp (pForall A P)
  := fun f g h p q => p @* q.

Global Instance is2graph_ptype : Is2Graph pType := fun X Y => _.

Global Instance is2graph_pforall (A : pType) (P : pFam A)
  : Is2Graph (pForall A P)
  := fun f g => _.

Global Instance is0gpd_pforall (A : pType) (P : pFam A) : Is0Gpd (pForall A P)
  := fun f g h => h^*.

Example cat_comp_ptype {X Y Z : pType} (f : X ->* Y) (g : Y ->* Z) (x : X)
  : cat_comp (A := pType) f g x = g (f x)
  := idpath.

Example cat_id_ptype {X : pType} (x : X)
  : cat_id (A := pType) X x = x
  := idpath.

(** * 2. Pointed types as a 1-category *)

Global Instance is1cat_ptype : Is1Cat pType.
Proof.
  snapply Build_Is1Cat'.
  1, 2, 3: exact _.
  - intros A B C h f g p.
    exact (pmap_postwhisker h p).
  - intros A B C h f g p.
    exact (pmap_prewhisker h p).
  - intros ? ? ? ? f g h; exact (pmap_compose_assoc h g f).
  - intros ? ? f; exact (pmap_precompose_idmap f).
  - intros ? ? f; exact (pmap_postcompose_idmap f).
Defined. (* data: a wild-category structure or cell *)

Global Instance is1cat_pforall (A : pType) (P : pFam A)
  : Is1Cat (pForall A P) | 10.
Proof.
  snapply Build_Is1Cat'.
  1, 2, 3: exact _.
  - intros f g h p q r s.
    exact (phomotopy_postwhisker s p).
  - intros f g h p q r s.
    exact (phomotopy_prewhisker p s).
  - intros ? ? ? ? p q r. exact (phomotopy_compose_assoc p q r).
  - intros ? ? p; exact (phomotopy_compose_1p p).
  - intros ? ? p; exact (phomotopy_compose_p1 p).
Defined. (* data: a wild-category structure or cell *)

Global Instance is1gpd_pforall (A : pType) (P : pFam A)
  : Is1Gpd (pForall A P) | 10.
Proof.
  snapply Build_Is1Gpd.
  + intros ? ? p. exact (phomotopy_compose_pV p).
  + intros ? ? p. exact (phomotopy_compose_Vp p).
Defined. (* data: a wild-category structure or cell *)

(** * 3. The zero object and the forgetful functor *)

Global Instance ispointedcat_ptype : IsPointedCat pType.
Proof.
  snapply Build_IsPointedCat.
  + exact pUnit.
  + intro A.
    exists pconst.
    exact punit_pmap_pconst.
  + intro B.
    exists pconst.
    exact phomotopy_pconst_contr.
Defined. (* computes: the Example below reduces through it *)

(** The constant map is definitionally the zero morphism. *)
Example path_zero_morphism_pconst (A B : pType)
  : (@pconst A B) = zero_morphism A B
  := idpath.

Global Instance is0functor_pointed_type : Is0Functor pointed_type
  := fun X Y f => f.

Example fmap_pointed_type {X Y : pType} (f : X ->* Y) (x : X)
  : fmap pointed_type f x = f x
  := idpath.

Global Instance is1functor_pointed_type
  : Is1Functor (A := pType) (B := Type) pointed_type.
Proof.
  snapply Build_Is1Functor.
  + intros ? ? ? ? h. exact h.
  + intros. reflexivity.
  + intros. reflexivity.
Defined. (* data: a wild-category structure or cell *)
