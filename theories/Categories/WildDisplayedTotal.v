(** The total wild category of a displayed one, and strong displayed
    wild 1-categories. The objects of the total category of
    [D : A -> Type] are the pairs [(a; a')], its morphisms the pairs of
    a morphism [f] and a displayed morphism over [f], and so on up: the
    total category of a displayed graph, (0,1)-category, 0-groupoid,
    2-graph or wild 1-category is one of the same kind, and the first
    projection a 1-functor to the base. A displayed 0-functor [F'] over
    [F] gives the 0-functor [functor_sigma F F'] of total categories. A
    strong displayed wild 1-category has its laws as paths over the
    base's paths; it is a displayed wild 1-category, and its total
    category is strong.

    Composition is diagrammatic, as in [WildDisplayed].

    Re-proved from Coq-HoTT WildCat.Displayed ([isgraph_total],
    [is01cat_total], [is0gpd_total], [is0functor_total_pr1],
    [is2graph_total], [is0functor_total], [is1cat_total],
    [is1functor_pr1], [IsD1Cat_Strong], [isd1cat_isd1catstrong],
    [is1catstrong_total]; the module names no author). Coq-HoTT's
    [isgraph_total] and [is01cat_total] are [hom_total], [catid_total]
    and [catcomp_total] here, as [IsGraph] and [Is01Cat] are section 7's
    [Hom], [CatId] and [CatComp].

    Contents:
    1. The total category
    2. Strong displayed wild 1-categories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Displayed (the total category,
    `IsD1Cat_Strong`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 517
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildDisplayed.

Local Open Scope wild_scope.

(** * 1. The total category *)

Global Instance hom_total {A : Type} `{Hom A} (D : A -> Type) `{!IsDGraph D} : Hom (sig D)
  := fun x y => {f : hom x.1 y.1 & DHom f x.2 y.2}.

Global Instance catid_total {A : Type} (D : A -> Type) `{IsD01Cat A D} : CatId (sig D)
  := fun x => exist (fun f : hom x.1 x.1 => DHom f x.2 x.2) (cat_id x.1) (DId x.2).

Global Instance catcomp_total {A : Type} (D : A -> Type) `{IsD01Cat A D} : CatComp (sig D)
  := fun x y z f g => exist (fun h : hom x.1 z.1 => DHom h x.2 z.2) (cat_comp f.1 g.1) (dcat_comp f.2 g.2).

Example catcomp_total_pr1 {A : Type} (D : A -> Type) `{IsD01Cat A D} {x y z : sig D}
  (f : hom x y) (g : hom y z)
  : (cat_comp f g).1 = cat_comp f.1 g.1
  := idpath.

Global Instance is0gpd_total {A : Type} (D : A -> Type) `{IsD0Gpd A D} : Is0Gpd (sig D)
  := fun x y f => exist (fun g : hom y.1 x.1 => DHom g y.2 x.2) f.1^$ f.2^$'.

Global Instance is0functor_total_pr1 {A : Type} `{Hom A} (D : A -> Type) `{!IsDGraph D}
  : Is0Functor (pr1 : sig D -> A)
  := fun x y f => f.1.

Global Instance is2graph_total {A : Type} `{Is2Graph A} (D : A -> Type) `{!IsDGraph D, !IsD2Graph D}
  : Is2Graph (sig D)
  := fun x y f g => {p : f.1 $== g.1 & DHom (D := fun k : hom x.1 y.1 => DHom k x.2 y.2) p f.2 g.2}.

(** A displayed 0-functor gives a 0-functor of total categories. *)
Global Instance is0functor_total {A B : Type} (DA : A -> Type) `{IsD01Cat A DA}
  (DB : B -> Type) `{IsD01Cat B DB} (F : A -> B) `{!Is0Functor F}
  (F' : forall a : A, DA a -> DB (F a)) `{!IsD0Functor F F'}
  : Is0Functor (functor_sigma F F')
  := fun x y f => exist (fun g : hom (F x.1) (F y.1) => DHom g (F' x.1 x.2) (F' y.1 y.2))
       (fmap F f.1) (dfmap F F' f.2).

Global Instance is1cat_total {A : Type} (D : A -> Type) `{IsD1Cat A D} : Is1Cat (sig D).
Proof.
  snapply Build_Is1Cat.
  - intros x y. exact (catid_total (fun f : hom x.1 y.1 => DHom f x.2 y.2)).
  - intros x y. exact (catcomp_total (fun f : hom x.1 y.1 => DHom f x.2 y.2)).
  - intros x y. exact (is0gpd_total (fun f : hom x.1 y.1 => DHom f x.2 y.2)).
  - intros x y z g f f' p. exact (p.1 $@R g.1; p.2 $@R' g.2).
  - intros x y z f g g' p. exact (f.1 $@L p.1; f.2 $@L' p.2).
  - intros x y z w f g h. exact (cat_assoc f.1 g.1 h.1; dcat_assoc f.2 g.2 h.2).
  - intros x y z w f g h. exact (cat_assoc_opp f.1 g.1 h.1; dcat_assoc_opp f.2 g.2 h.2).
  - intros x y f. exact (cat_idl f.1; dcat_idl f.2).
  - intros x y f. exact (cat_idr f.1; dcat_idr f.2).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1functor_pr1 {A : Type} (D : A -> Type) `{IsD1Cat A D}
  : Is1Functor (pr1 : sig D -> A).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p. exact p.1.
  - intros x. exact (cat_id _).
  - intros x y z f g. exact (cat_id _).
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 2. Strong displayed wild 1-categories *)

(** The laws hold as paths over the base's paths. *)
Class IsD1Cat_Strong {A : Type} `{Is1Cat_Strong A} (D : A -> Type)
  `{!IsDGraph D, !IsD2Graph D, !IsD01Cat D} := {
  isd01cat_hom_strong : forall {a b : A} {a' : D a} {b' : D b},
    IsD01Cat (fun f : hom a b => DHom f a' b') ;
  isd0gpd_hom_strong : forall {a b : A} {a' : D a} {b' : D b},
    IsD0Gpd (fun f : hom a b => DHom f a' b') ;
  isd0functor_postcomp_strong : forall {a b c : A} {g : hom b c} {a' : D a} {b' : D b}
    {c' : D c} (g' : DHom g b' c'),
    IsD0Functor (DA := fun f : hom a b => DHom f a' b') (DB := fun f : hom a c => DHom f a' c')
      (cat_postcomp a g) (dcat_postcomp g') ;
  isd0functor_precomp_strong : forall {a b c : A} {f : hom a b} {a' : D a} {b' : D b}
    {c' : D c} (f' : DHom f a' b'),
    IsD0Functor (DA := fun g : hom b c => DHom g b' c') (DB := fun g : hom a c => DHom g a' c')
      (cat_precomp c f) (dcat_precomp f') ;
  dcat_assoc_strong : forall {a b c d : A} {f : hom a b} {g : hom b c} {h : hom c d}
    {a' : D a} {b' : D b} {c' : D c} {d' : D d}
    (f' : DHom f a' b') (g' : DHom g b' c') (h' : DHom h c' d'),
    transport (fun k => DHom k a' d') (cat_assoc_strong f g h) (dcat_comp f' (dcat_comp g' h'))
    = dcat_comp (dcat_comp f' g') h' ;
  dcat_assoc_opp_strong : forall {a b c d : A} {f : hom a b} {g : hom b c} {h : hom c d}
    {a' : D a} {b' : D b} {c' : D c} {d' : D d}
    (f' : DHom f a' b') (g' : DHom g b' c') (h' : DHom h c' d'),
    transport (fun k => DHom k a' d') (cat_assoc_opp_strong f g h) (dcat_comp (dcat_comp f' g') h')
    = dcat_comp f' (dcat_comp g' h') ;
  dcat_idl_strong : forall {a b : A} {f : hom a b} {a' : D a} {b' : D b} (f' : DHom f a' b'),
    transport (fun k => DHom k a' b') (cat_idl_strong f) (dcat_comp (DId a') f') = f' ;
  dcat_idr_strong : forall {a b : A} {f : hom a b} {a' : D a} {b' : D b} (f' : DHom f a' b'),
    transport (fun k => DHom k a' b') (cat_idr_strong f) (dcat_comp f' (DId b')) = f' }.

Global Instance isd1cat_isd1cat_strong {A : Type} (D : A -> Type) `{IsD1Cat_Strong A D}
  : IsD1Cat D.
Proof.
  snapply Build_IsD1Cat.
  - intros; apply isd01cat_hom_strong.
  - intros; apply isd0gpd_hom_strong.
  - intros; apply isd0functor_postcomp_strong.
  - intros; apply isd0functor_precomp_strong.
  - intros a b c d f g h a' b' c' d' f' g' h'.
    exact (DHom_path (D := fun k : hom a d => DHom k a' d') (H0 := isd01cat_hom_strong) _ (dcat_assoc_strong f' g' h')).
  - intros a b c d f g h a' b' c' d' f' g' h'.
    exact (DHom_path (D := fun k : hom a d => DHom k a' d') (H0 := isd01cat_hom_strong) _ (dcat_assoc_opp_strong f' g' h')).
  - intros a b f a' b' f'.
    exact (DHom_path (D := fun k : hom a b => DHom k a' b') (H0 := isd01cat_hom_strong) _ (dcat_idl_strong f')).
  - intros a b f a' b' f'.
    exact (DHom_path (D := fun k : hom a b => DHom k a' b') (H0 := isd01cat_hom_strong) _ (dcat_idr_strong f')).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1cat_strong_total {A : Type} (D : A -> Type) `{IsD1Cat_Strong A D}
  : Is1Cat_Strong (sig D).
Proof.
  snapply Build_Is1Cat_Strong.
  1-5: exact _.
  - intros x y z w f g h. exact (path_sigma' _ (cat_assoc_strong f.1 g.1 h.1) (dcat_assoc_strong f.2 g.2 h.2)).
  - intros x y z w f g h.
    exact (path_sigma' _ (cat_assoc_opp_strong f.1 g.1 h.1) (dcat_assoc_opp_strong f.2 g.2 h.2)).
  - intros x y f. exact (path_sigma' _ (cat_idl_strong f.1) (dcat_idl_strong f.2)).
  - intros x y f. exact (path_sigma' _ (cat_idr_strong f.1) (dcat_idr_strong f.2)).
Defined. (* data: a wild-category structure or cell, computed with *)
