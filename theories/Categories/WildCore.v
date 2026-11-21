(** Wild categories graded by classes. The objects carry section 7's
    operation classes [Hom], [CatId] and [CatComp], so a wild
    (0,1)-category is a type with those two operations and nothing
    more; a 2-graph puts a [Hom] on every hom-type, whose elements are
    the 2-cells. A wild 0-groupoid reverses morphisms; a 0-functor acts
    on morphisms. A wild 1-category has hom-types that are wild
    0-groupoids, composition acting on 2-cells, and the unit and
    associativity laws as 2-cells. A 1-functor acts on 2-cells and
    preserves identities and composites up to a 2-cell.

    Composition is section 7's diagrammatic [cat_comp f g], f then g,
    where Coq-HoTT writes [g $o f]; every law is restated in that order,
    and the whiskering notations name the side of the composite the
    fixed morphism stands on: [p $@R h] whiskers [p] by [h] on the
    right, [cat_comp f h $== cat_comp g h].

    Re-proved from Coq-HoTT WildCat.Core ([IsGraph], [Is01Cat], [Is0Gpd],
    [Is0Functor], [Is2Graph], [Is3Graph], [Is1Cat], [Is1Functor],
    [Faithful]; the module names no author). [IsGraph] and [Is01Cat]
    are Quince's [Hom], [CatId] and [CatComp]. The rest of the module
    is in [WildStrong] (strong 1-categories, morphism extensionality),
    [WildGroupoid] (wild 1-groupoids, epimorphisms and monomorphisms),
    [WildInitialTerminal] and [WildBasepointFunctor].

    Contents:
    1. 2-graphs, wild 0-groupoids and 0-functors
    2. Wild 1-categories and whiskering
    3. 1-functors: identities, constants, composites

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Core (graphs through
    1-functors); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 723 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category.

Declare Scope wild_scope.
Delimit Scope wild_scope with wild.
Local Open Scope wild_scope.

(** * 1. 2-graphs, wild 0-groupoids and 0-functors *)

Notation "a $-> b" := (hom a b) : wild_scope.

(** A 2-graph: every hom-type is itself a graph, of 2-cells. *)
Class Is2Graph (A : Type) `{Hom A} := is2graph_hom : forall a b : A, Hom (hom a b).
Existing Instance is2graph_hom | 20.
#[global] Typeclasses Transparent Is2Graph.

Class Is3Graph (A : Type) `{Hom A} `{!Is2Graph A}
  := is3graph_hom : forall a b : A, Is2Graph (hom a b).
Existing Instance is3graph_hom | 30.
#[global] Typeclasses Transparent Is3Graph.

(** The fibre of a map into a graph, up to morphisms. *)
Definition graph_hfiber {B C : Type} `{Hom C} (F : B -> C) (c : C) : Type
  := {b : B & hom (F b) c}.

(** Postcomposition with [g] and precomposition with [f], as maps of
    hom-types. *)
Definition cat_postcomp {A : Type} `{CatComp A} (a : A) {b c : A} (g : hom b c)
  : hom a b -> hom a c
  := fun f => cat_comp f g.

Definition cat_precomp {A : Type} `{CatComp A} {a b : A} (c : A) (f : hom a b)
  : hom b c -> hom a c
  := fun g => cat_comp f g.

(** A wild 0-groupoid, also called a setoid: morphisms reverse. *)
Class Is0Gpd (A : Type) `{Hom A} `{!CatId A, !CatComp A}
  := gpd_rev : forall {a b : A}, hom a b -> hom b a.
Arguments gpd_rev {A _ _ _ _ a b} f.

(** A 2-cell, or a morphism of a 0-groupoid. It is a notation, not a
    definition: [hom] is a definitional class, and a defined name in
    its place would be taken as the graph of the hom-type. *)
Notation "a $== b" := (hom a b) : wild_scope.
Notation "p ^$" := (gpd_rev p) : wild_scope.

Definition gpd_comp {A : Type} `{CatComp A} {a b c : A}
  : a $== b -> b $== c -> a $== c
  := fun p q => cat_comp p q.
Infix "$@" := gpd_comp : wild_scope.

Global Instance reflexive_hom {A : Type} `{CatId A} : Reflexive (@hom A _)
  := fun a => cat_id a.

Global Instance transitive_hom {A : Type} `{CatComp A} : Transitive (@hom A _)
  := fun a b c p q => p $@ q.

Global Instance symmetric_hom {A : Type} `{Is0Gpd A} : Symmetric (@hom A _)
  := fun a b p => p^$.

(** The morphism of a path, for any graph with identities. *)
Definition Hom_path {A : Type} `{CatId A} {a b : A} (p : a = b) : hom a b
  := match p with idpath => cat_id a end.

Example Hom_path_idpath {A : Type} `{CatId A} (a : A) : Hom_path (idpath a) = cat_id a
  := idpath.

(** A 0-functor acts on morphisms and satisfies no law. *)
Class Is0Functor {A B : Type} `{Hom A} `{Hom B} (F : A -> B)
  := fmap : forall {a b : A}, hom a b -> hom (F a) (F b).
Arguments fmap {A B _ _} F {_ a b} f.

(** * 2. Wild 1-categories and whiskering *)

Class Is1Cat (A : Type) `{Hom A} `{!Is2Graph A, !CatId A, !CatComp A} := {
  is1cat_hom_id :: forall a b : A, CatId (hom a b) ;
  is1cat_hom_comp :: forall a b : A, CatComp (hom a b) ;
  is0gpd_hom :: forall a b : A, Is0Gpd (hom a b) ;
  is0functor_postcomp :: forall (a b c : A) (g : hom b c), Is0Functor (cat_postcomp a g) ;
  is0functor_precomp :: forall (a b c : A) (f : hom a b), Is0Functor (cat_precomp c f) ;
  cat_assoc : forall (a b c d : A) (f : hom a b) (g : hom b c) (h : hom c d),
    cat_comp f (cat_comp g h) $== cat_comp (cat_comp f g) h ;
  cat_assoc_opp : forall (a b c d : A) (f : hom a b) (g : hom b c) (h : hom c d),
    cat_comp (cat_comp f g) h $== cat_comp f (cat_comp g h) ;
  cat_idl : forall (a b : A) (f : hom a b), cat_comp (cat_id a) f $== f ;
  cat_idr : forall (a b : A) (f : hom a b), cat_comp f (cat_id b) $== f }.

Arguments cat_assoc {A _ _ _ _ _ a b c d} f g h.
Arguments cat_assoc_opp {A _ _ _ _ _ a b c d} f g h.
Arguments cat_idl {A _ _ _ _ _ a b} f.
Arguments cat_idr {A _ _ _ _ _ a b} f.

(** A constructor that derives [cat_assoc_opp], for examples. *)
Definition Build_Is1Cat' (A : Type) `{Hom A} `{!Is2Graph A, !CatId A, !CatComp A}
  (hid : forall a b : A, CatId (hom a b))
  (hcomp : forall a b : A, CatComp (hom a b))
  (hgpd : forall a b : A, Is0Gpd (hom a b))
  (hpost : forall (a b c : A) (g : hom b c), Is0Functor (cat_postcomp a g))
  (hpre : forall (a b c : A) (f : hom a b), Is0Functor (cat_precomp c f))
  (hassoc : forall (a b c d : A) (f : hom a b) (g : hom b c) (h : hom c d),
    cat_comp f (cat_comp g h) $== cat_comp (cat_comp f g) h)
  (hidl : forall (a b : A) (f : hom a b), cat_comp (cat_id a) f $== f)
  (hidr : forall (a b : A) (f : hom a b), cat_comp f (cat_id b) $== f)
  : Is1Cat A
  := Build_Is1Cat A _ _ _ _ hid hcomp hgpd hpost hpre hassoc
       (fun a b c d f g h => (hassoc a b c d f g h)^$) hidl hidr.

Section Whiskering.

  Context {A : Type} `{Is1Cat A}.

  (** Whiskering a 2-cell by a morphism on the right of the composite,
      and on the left. *)
  Definition cat_postwhisker {a b c : A} {f g : hom a b} (h : hom b c) (p : f $== g)
    : cat_comp f h $== cat_comp g h
    := fmap (cat_postcomp a h) p.

  Definition cat_prewhisker {a b c : A} {f g : hom b c} (h : hom a b) (p : f $== g)
    : cat_comp h f $== cat_comp h g
    := fmap (cat_precomp c h) p.

End Whiskering.

Notation "p $@R h" := (cat_postwhisker h p) : wild_scope.
Notation "h $@L p" := (cat_prewhisker h p) : wild_scope.

(** Horizontal composition of 2-cells. *)
Definition cat_comp2 {A : Type} `{Is1Cat A} {a b c : A}
  {f g : hom a b} {h k : hom b c} (p : f $== g) (q : h $== k)
  : cat_comp f h $== cat_comp g k
  := (p $@R h) $@ (g $@L q).
Notation "p $@@ q" := (cat_comp2 p q) : wild_scope.

(** * 3. 1-functors: identities, constants, composites *)

Class Is1Functor {A B : Type} `{Is1Cat A} `{Is1Cat B} (F : A -> B) `{!Is0Functor F} := {
  fmap2 : forall (a b : A) (f g : hom a b), f $== g -> fmap F f $== fmap F g ;
  fmap_id : forall a : A, fmap F (cat_id a) $== cat_id (F a) ;
  fmap_comp : forall (a b c : A) (f : hom a b) (g : hom b c),
    fmap F (cat_comp f g) $== cat_comp (fmap F f) (fmap F g) }.

Arguments fmap2 {A B _ _ _ _ _ _ _ _ _ _} F {_ _ a b f g} p.
Arguments fmap_id {A B _ _ _ _ _ _ _ _ _ _} F {_ _} a.
Arguments fmap_comp {A B _ _ _ _ _ _ _ _ _ _} F {_ _ a b c} f g.

Class Faithful {A B : Type} (F : A -> B) `{Is1Functor A B F}
  := faithful : forall (x y : A) (f g : hom x y), fmap F f $== fmap F g -> f $== g.

Global Instance is0functor_idmap {A : Type} `{Hom A} : Is0Functor (fun x : A => x)
  := fun a b f => f.

Global Instance is1functor_idmap {A : Type} `{Is1Cat A} : Is1Functor (fun x : A => x).
Proof.
  snapply Build_Is1Functor.
  - intros a b f g p; exact p.
  - intro a; reflexivity.
  - intros a b c f g; reflexivity.
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance faithful_idmap {A : Type} `{Is1Cat A} : Faithful (fun x : A => x)
  := fun x y f g p => p.

Global Instance is0functor_const {A B : Type} `{Hom A} `{CatId B} (x : B)
  : Is0Functor (fun _ : A => x)
  := fun a b f => cat_id x.

Global Instance is1functor_const {A B : Type} `{Is1Cat A} `{Is1Cat B} (x : B)
  : Is1Functor (fun _ : A => x).
Proof.
  snapply Build_Is1Functor.
  - intros a b f g p; reflexivity.
  - intro a; reflexivity.
  - intros a b c f g; exact (cat_idl (cat_id x))^$.
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0functor_compose {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B) `{!Is0Functor F} (G : B -> C) `{!Is0Functor G}
  : Is0Functor (G o F)
  := fun a b f => fmap G (fmap F f).

Global Instance is1functor_compose {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B) `{!Is0Functor F, !Is1Functor F}
  (G : B -> C) `{!Is0Functor G, !Is1Functor G}
  : Is1Functor (G o F).
Proof.
  snapply Build_Is1Functor.
  - intros a b f g p; exact (fmap2 G (fmap2 F p)).
  - intro a; exact (fmap2 G (fmap_id F a) $@ fmap_id G (F a)).
  - intros a b c f g.
    exact (fmap2 G (fmap_comp F f g) $@ fmap_comp G (fmap F f) (fmap F g)).
Defined. (* data: a wild-category structure or cell, computed with *)

Example fmap_compose {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  (F : A -> B) `{!Is0Functor F} (G : B -> C) `{!Is0Functor G} {a b : A} (f : hom a b)
  : fmap (G o F) f = fmap G (fmap F f)
  := idpath.
