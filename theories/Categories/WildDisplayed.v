(** Displayed wild categories. A displayed graph over a graph [A] is a
    family [D : A -> Type] with, over each morphism [f : a $-> b], a type
    [DHom f a' b'] of morphisms from [a' : D a] to [b' : D b]. A
    displayed (0,1)-category has identities over identities and
    composites over composites; a displayed 0-groupoid reverses
    morphisms over reversed ones; a displayed 0-functor over a 0-functor
    [F] acts on morphisms over [fmap F]. A displayed 2-graph displays a
    graph over every hom-type, and a displayed wild 1-category has
    displayed 0-groupoids of 2-cells, composition acting on displayed
    2-cells, and the unit and associativity laws as displayed 2-cells
    over the base's. Whiskering and horizontal composition, and
    displayed monic and epic morphisms over monic and epic ones.

    Composition is diagrammatic, as in [WildCore]: [dcat_comp f' g'] is
    [f'] then [g'], over [cat_comp f g], where Coq-HoTT writes
    [g' $o' f'] over [g $o f]. The whiskering notations name the side
    as [WildCore]'s do: [p' $@R' h'] lies over [p $@R h]. Coq-HoTT's
    [DGpdHom], the displayed morphisms over a 2-cell read in a
    0-groupoid, is [DHom] itself here, since [$==] is a notation for
    [hom], and its [DGpdHom_path] is [DHom_path].

    Re-proved from Coq-HoTT WildCat.Displayed ([IsDGraph], [IsD01Cat],
    [dcat_postcomp], [dcat_precomp], [IsD0Gpd], [dgpd_comp],
    [DHom_path], [reflexive_DHom], [IsD0Functor], [IsD2Graph],
    [IsD1Cat], [dcat_postwhisker], [dcat_prewhisker], [dcat_comp2],
    [DMonic], [DEpic]; the module names no author). The total category,
    strong displayed categories, displayed 1-functors and products are
    in [WildDisplayedTotal] and [WildDisplayedFunctor].

    Contents:
    1. Displayed graphs, (0,1)-categories and 0-groupoids
    2. Displayed 0-functors and 2-graphs
    3. Displayed wild 1-categories and whiskering
    4. Displayed monic and epic morphisms

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Displayed (displayed graphs
    through displayed wild 1-categories, whiskering, `DMonic`, `DEpic`);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 517 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildGroupoid.

Local Open Scope wild_scope.

(** * 1. Displayed graphs, (0,1)-categories and 0-groupoids *)

(** Over each morphism [f : a $-> b], the displayed morphisms from
    [a' : D a] to [b' : D b]. *)
Class IsDGraph {A : Type} `{Hom A} (D : A -> Type)
  := DHom : forall {a b : A}, hom a b -> D a -> D b -> Type.

Class IsD01Cat {A : Type} `{Hom A} `{!CatId A, !CatComp A} (D : A -> Type) `{!IsDGraph D} := {
  DId : forall {a : A} (a' : D a), DHom (cat_id a) a' a' ;
  dcat_comp : forall {a b c : A} {f : hom a b} {g : hom b c} {a' : D a} {b' : D b} {c' : D c},
    DHom f a' b' -> DHom g b' c' -> DHom (cat_comp f g) a' c' }.

(** Postcomposition with [g'] and precomposition with [f'], over
    [cat_postcomp] and [cat_precomp]. *)
Definition dcat_postcomp {A : Type} {D : A -> Type} `{IsD01Cat A D} {a b c : A}
  {g : hom b c} {a' : D a} {b' : D b} {c' : D c} (g' : DHom g b' c')
  : forall f : hom a b, DHom f a' b' -> DHom (cat_postcomp a g f) a' c'
  := fun f f' => dcat_comp f' g'.

Definition dcat_precomp {A : Type} {D : A -> Type} `{IsD01Cat A D} {a b c : A}
  {f : hom a b} {a' : D a} {b' : D b} {c' : D c} (f' : DHom f a' b')
  : forall g : hom b c, DHom g b' c' -> DHom (cat_precomp c f g) a' c'
  := fun g g' => dcat_comp f' g'.

Example dcat_postcomp_comp {A : Type} {D : A -> Type} `{IsD01Cat A D} {a b c : A}
  {f : hom a b} {g : hom b c} {a' : D a} {b' : D b} {c' : D c}
  (f' : DHom f a' b') (g' : DHom g b' c')
  : dcat_postcomp g' f f' = dcat_comp f' g'
  := idpath.

Class IsD0Gpd {A : Type} `{Is0Gpd A} (D : A -> Type) `{!IsDGraph D, !IsD01Cat D}
  := dgpd_rev : forall {a b : A} {f : hom a b} {a' : D a} {b' : D b},
       DHom f a' b' -> DHom (f^$) b' a'.

Notation "p ^$'" := (dgpd_rev p) : wild_scope.

(** Composition of displayed 2-cells, in the order of [gpd_comp]. *)
Definition dgpd_comp {A : Type} {D : A -> Type} `{IsD01Cat A D} {a b c : A}
  {f : hom a b} {g : hom b c} {a' : D a} {b' : D b} {c' : D c}
  : DHom f a' b' -> DHom g b' c' -> DHom (f $@ g) a' c'
  := fun f' g' => dcat_comp f' g'.

Notation "p $@' q" := (dgpd_comp p q) : wild_scope.

(** The displayed morphism of a path over the path's morphism. *)
Definition DHom_path {A : Type} {D : A -> Type} `{IsD01Cat A D} {a b : A}
  (p : a = b) {a' : D a} {b' : D b} (p' : transport D p a' = b')
  : DHom (Hom_path p) a' b'.
Proof. destruct p, p'. apply DId. Defined. (* data: a displayed morphism, computed with *)

Example DHom_path_idpath {A : Type} {D : A -> Type} `{IsD01Cat A D} {a : A} (a' : D a)
  : DHom_path (idpath a) (idpath a') = DId a'
  := idpath.

Global Instance reflexive_DHom {A : Type} {D : A -> Type} `{IsD01Cat A D} {a : A}
  : Reflexive (DHom (cat_id a))
  := fun a' => DId a'.

(** * 2. Displayed 0-functors and 2-graphs *)

(** A displayed 0-functor over [F] acts on displayed objects and
    morphisms, with no laws. *)
Class IsD0Functor {A B : Type} {DA : A -> Type} `{IsDGraph A DA} {DB : B -> Type}
  `{IsDGraph B DB} (F : A -> B) `{!Is0Functor F} (F' : forall a : A, DA a -> DB (F a))
  := dfmap : forall {a b : A} {f : hom a b} {a' : DA a} {b' : DA b},
       DHom f a' b' -> DHom (fmap F f) (F' a a') (F' b b').

Arguments dfmap {A B DA _ _ DB _ _} F {_} F' {_ a b f a' b'} f'.

(** A displayed 2-graph: over every hom-type, a displayed graph of
    2-cells. *)
Class IsD2Graph {A : Type} `{Is2Graph A} (D : A -> Type) `{!IsDGraph D}
  := isdgraph_hom : forall {a b : A} {a' : D a} {b' : D b},
       IsDGraph (fun f : hom a b => DHom f a' b').
Existing Instance isdgraph_hom | 20.
#[global] Typeclasses Transparent IsD2Graph.

(** * 3. Displayed wild 1-categories and whiskering *)

Class IsD1Cat {A : Type} `{Is1Cat A} (D : A -> Type)
  `{!IsDGraph D, !IsD2Graph D, !IsD01Cat D} := {
  isd01cat_hom :: forall {a b : A} {a' : D a} {b' : D b},
    IsD01Cat (fun f : hom a b => DHom f a' b') ;
  isd0gpd_hom :: forall {a b : A} {a' : D a} {b' : D b},
    IsD0Gpd (fun f : hom a b => DHom f a' b') ;
  isd0functor_postcomp :: forall {a b c : A} {g : hom b c} {a' : D a} {b' : D b} {c' : D c}
    (g' : DHom g b' c'),
    IsD0Functor (DA := fun f : hom a b => DHom f a' b') (DB := fun f : hom a c => DHom f a' c')
      (cat_postcomp a g) (dcat_postcomp g') ;
  isd0functor_precomp :: forall {a b c : A} {f : hom a b} {a' : D a} {b' : D b} {c' : D c}
    (f' : DHom f a' b'),
    IsD0Functor (DA := fun g : hom b c => DHom g b' c') (DB := fun g : hom a c => DHom g a' c')
      (cat_precomp c f) (dcat_precomp f') ;
  dcat_assoc : forall {a b c d : A} {f : hom a b} {g : hom b c} {h : hom c d}
    {a' : D a} {b' : D b} {c' : D c} {d' : D d}
    (f' : DHom f a' b') (g' : DHom g b' c') (h' : DHom h c' d'),
    DHom (D := fun k : hom a d => DHom k a' d') (cat_assoc f g h) (dcat_comp f' (dcat_comp g' h')) (dcat_comp (dcat_comp f' g') h') ;
  dcat_assoc_opp : forall {a b c d : A} {f : hom a b} {g : hom b c} {h : hom c d}
    {a' : D a} {b' : D b} {c' : D c} {d' : D d}
    (f' : DHom f a' b') (g' : DHom g b' c') (h' : DHom h c' d'),
    DHom (D := fun k : hom a d => DHom k a' d') (cat_assoc_opp f g h) (dcat_comp (dcat_comp f' g') h') (dcat_comp f' (dcat_comp g' h')) ;
  dcat_idl : forall {a b : A} {f : hom a b} {a' : D a} {b' : D b} (f' : DHom f a' b'),
    DHom (D := fun k : hom a b => DHom k a' b') (cat_idl f) (dcat_comp (DId a') f') f' ;
  dcat_idr : forall {a b : A} {f : hom a b} {a' : D a} {b' : D b} (f' : DHom f a' b'),
    DHom (D := fun k : hom a b => DHom k a' b') (cat_idr f) (dcat_comp f' (DId b')) f' }.

Section Whiskering.

  Context {A : Type} {D : A -> Type} `{IsD1Cat A D}.

  (** Whiskering a displayed 2-cell by a displayed morphism on the right
      of the composite, and on the left. *)
  Definition dcat_postwhisker {a b c : A} {f g : hom a b} {h : hom b c} {p : f $== g}
    {a' : D a} {b' : D b} {c' : D c} {f' : DHom f a' b'} {g' : DHom g a' b'}
    (h' : DHom h b' c') (p' : DHom (A := hom a b) p f' g')
    : DHom (A := hom a c) (p $@R h) (dcat_comp f' h') (dcat_comp g' h')
    := dfmap (cat_postcomp a h) (dcat_postcomp h') p'.

  Definition dcat_prewhisker {a b c : A} {f g : hom b c} {h : hom a b} {p : f $== g}
    {a' : D a} {b' : D b} {c' : D c} {f' : DHom f b' c'} {g' : DHom g b' c'}
    (h' : DHom h a' b') (p' : DHom (A := hom b c) p f' g')
    : DHom (A := hom a c) (h $@L p) (dcat_comp h' f') (dcat_comp h' g')
    := dfmap (cat_precomp c h) (dcat_precomp h') p'.

End Whiskering.

Notation "p $@R' h" := (dcat_postwhisker h p) : wild_scope.
Notation "h $@L' p" := (dcat_prewhisker h p) : wild_scope.

(** Horizontal composition of displayed 2-cells, over [cat_comp2]. *)
Definition dcat_comp2 {A : Type} {D : A -> Type} `{IsD1Cat A D} {a b c : A}
  {f g : hom a b} {h k : hom b c} {p : f $== g} {q : h $== k}
  {a' : D a} {b' : D b} {c' : D c} {f' : DHom f a' b'} {g' : DHom g a' b'}
  {h' : DHom h b' c'} {k' : DHom k b' c'} (p' : DHom (A := hom a b) p f' g')
  (q' : DHom (A := hom b c) q h' k')
  : DHom (A := hom a c) (p $@@ q) (dcat_comp f' h') (dcat_comp g' k')
  := (p' $@R' h') $@' (g' $@L' q').

Notation "p $@@' q" := (dcat_comp2 p q) : wild_scope.

(** * 4. Displayed monic and epic morphisms *)

(** Over a monic [f], [f'] is monic when it cancels on the right of
    displayed composites over every cancellation of [f]. *)
Definition DMonic {A : Type} {D : A -> Type} `{IsD1Cat A D} {b c : A}
  {f : hom b c} {mon : Monic f} {b' : D b} {c' : D c} (f' : DHom f b' c') : Type
  := forall (a : A) (g h : hom a b) (p : cat_comp g f $== cat_comp h f) (a' : D a)
       (g' : DHom g a' b') (h' : DHom h a' b'),
       DHom (A := hom a c) p (dcat_comp g' f') (dcat_comp h' f') -> DHom (A := hom a b) (mon a g h p) g' h'.

Definition DEpic {A : Type} {D : A -> Type} `{IsD1Cat A D} {a b : A}
  {f : hom a b} {epi : Epic f} {a' : D a} {b' : D b} (f' : DHom f a' b') : Type
  := forall (c : A) (g h : hom b c) (p : cat_comp f g $== cat_comp f h) (c' : D c)
       (g' : DHom g b' c') (h' : DHom h b' c'),
       DHom (A := hom a c) p (dcat_comp f' g') (dcat_comp f' h') -> DHom (A := hom b c) (epi c g h p) g' h'.
