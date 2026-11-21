(** The path groupoid of a type as a wild 1-groupoid: objects the
    points, morphisms the paths, composition concatenation, which is
    already in [cat_comp]'s diagrammatic order, and 2-cells the paths
    between paths. The laws are the kernel's path algebra. Paths of
    paths are an equivalence onto their 2-cells, so the path groupoid
    has morphism extensionality. The path 2-graph [is2graph_paths] on
    any graph is the one a precategory carries in [WildPreCategory].

    The graph structures are definitions, not instances: an instance
    [Hom A] for every type [A] would be found for every graph. The
    operations on them are instances exported to the files that import
    this one.

    Re-proved from Coq-HoTT WildCat.Paths ([isgraph_paths],
    [is2graph_paths], [is3graph_paths], [is01cat_paths], [is0gpd_paths],
    [is0functor_cat_postcomp_paths], [is0functor_cat_precomp_paths],
    [is1cat_paths], [is1gpd_paths]; the module names no author). The
    (2,1)-category instance [is21cat_paths] is in [WildTwoOneCat];
    morphism extensionality is new here.

    Contents:
    1. The path graph and its 2-graph
    2. The path groupoid

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Paths; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 126 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildStrong WildGroupoid.

Local Open Scope wild_scope.

(** * 1. The path graph and its 2-graph *)

Definition hom_paths (A : Type) : Hom A := @paths A.

Definition is2graph_paths (A : Type) `{Hom A} : Is2Graph A
  := fun a b => hom_paths (hom a b).

Definition is3graph_paths (A : Type) `{Hom A} `{!Is2Graph A} : Is3Graph A
  := fun a b => is2graph_paths (hom a b).

Local Existing Instances hom_paths is2graph_paths is3graph_paths | 10.

#[export] Instance catid_paths (A : Type) : @CatId A (hom_paths A) := @idpath A.

#[export] Instance catcomp_paths (A : Type) : @CatComp A (hom_paths A)
  := fun a b c p q => p @ q.

#[export] Instance is0gpd_paths (A : Type) : @Is0Gpd A (hom_paths A) _ _
  := fun a b p => p^.

Example cat_comp_paths {A : Type} {x y z : A} (p : x = y) (q : y = z)
  : @cat_comp A (hom_paths A) _ x y z p q = p @ q
  := idpath.

(** Composition with a fixed morphism acts on path 2-cells by [ap]. *)
#[export] Instance is0functor_postcomp_paths (A : Type) `{Hom A} `{!CatComp A}
  (a b c : A) (g : hom b c)
  : @Is0Functor (hom a b) (hom a c) (hom_paths _) (hom_paths _) (cat_postcomp a g)
  := fun f f' p => ap (cat_postcomp a g) p.

#[export] Instance is0functor_precomp_paths (A : Type) `{Hom A} `{!CatComp A}
  (a b c : A) (f : hom a b)
  : @Is0Functor (hom b c) (hom a c) (hom_paths _) (hom_paths _) (cat_precomp c f)
  := fun g g' p => ap (cat_precomp c f) p.

(** * 2. The path groupoid *)

#[export] Instance is1cat_paths (A : Type) : @Is1Cat A (hom_paths A) _ _ _.
Proof.
  snapply Build_Is1Cat; try exact _.
  - intros a b c d f g h; exact (concat_p_pp f g h).
  - intros a b c d f g h; exact (concat_pp_p f g h).
  - intros a b f; exact (concat_1p f).
  - intros a b f; exact (concat_p1 f).
Defined. (* data: a wild-category structure or cell, computed with *)

#[export] Instance is1gpd_paths (A : Type) : @Is1Gpd A (hom_paths A) _ _ _ _ _.
Proof.
  snapply Build_Is1Gpd.
  - intros a b f; exact (concat_pV f).
  - intros a b f; exact (concat_Vp f).
Defined. (* data: a wild-category structure or cell, computed with *)

(** In the path 2-graph, the 2-cell of a path of morphisms is that path. *)
Definition hom_path_paths {A : Type} `{Hom A} {a b : A} {f g : hom a b} (p : f = g)
  : @Hom_path (hom a b) (hom_paths _) (catid_paths _) f g p = p
  := match p with idpath => idpath end.

#[export] Instance hasmorext_paths (A : Type) : @HasMorExt A (hom_paths A) _ _ _ _.
Proof.
  intros a b f g.
  exact (isequiv_homotopic idmap (fun p => (hom_path_paths p)^)).
Defined. (* data: a wild-category structure or cell, computed with *)

Example gpd_rev_paths {A : Type} {x y : A} (p : x = y)
  : @gpd_rev A (hom_paths A) _ _ _ x y p = p^
  := idpath.
