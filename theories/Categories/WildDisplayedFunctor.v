(** Displayed 1-functors and products of displayed wild categories. A
    displayed 1-functor over a 1-functor [F] acts on displayed 2-cells
    over [fmap2 F] and preserves identities and composites up to
    displayed 2-cells over [fmap_id F] and [fmap_comp F]; it gives a
    1-functor of total categories. The identity, a constant and a
    composite of displayed 1-functors are displayed 1-functors. Two
    displayed wild categories over [A] and [B] give one over [A * B],
    pointwise.

    Composition is diagrammatic, as in [WildDisplayed]; the composite of
    [F'] then [G'] lies over [G o F], as in [WildCore].

    Re-proved from Coq-HoTT WildCat.Displayed ([IsD1Functor],
    [is1functor_total], [isd0functor_idmap], [isd1functor_idmap],
    [isd0functor_const], [isd1functor_const], [isd0functor_compose],
    [isd1functor_compose], [pointwise_prod], [isdgraph_prod],
    [isd01cat_prod], [isd0gpd_prod], [isd2graph_prod], [isd1cat_prod];
    the module names no author). Coq-HoTT's [pointwise_prod] is local
    to its module; here it is a definition, as the instances name it.

    Contents:
    1. Displayed 1-functors and their total functors
    2. Identity, constant and composite displayed functors
    3. Products

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Displayed (`IsD1Functor`, the
    total functor, identity, constant and composite displayed functors,
    products); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 517 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildProd WildDisplayed
  WildDisplayedTotal.

Local Open Scope wild_scope.

(** * 1. Displayed 1-functors and their total functors *)

Class IsD1Functor {A B : Type} {DA : A -> Type} `{IsD1Cat A DA} {DB : B -> Type}
  `{IsD1Cat B DB} (F : A -> B) `{!Is0Functor F, !Is1Functor F}
  (F' : forall a : A, DA a -> DB (F a)) `{!IsD0Functor F F'} := {
  dfmap2 : forall {a b : A} {f g : hom a b} {p : f $== g} {a' : DA a} {b' : DA b}
    (f' : DHom f a' b') (g' : DHom g a' b'),
    DHom (D := fun k : hom a b => DHom k a' b') p f' g'
    -> DHom (D := fun k : hom (F a) (F b) => DHom k (F' a a') (F' b b')) (fmap2 F p)
         (dfmap F F' f') (dfmap F F' g') ;
  dfmap_id : forall {a : A} (a' : DA a),
    DHom (D := fun k : hom (F a) (F a) => DHom k (F' a a') (F' a a')) (fmap_id F a)
      (dfmap F F' (DId a')) (DId (F' a a')) ;
  dfmap_comp : forall {a b c : A} {f : hom a b} {g : hom b c} {a' : DA a} {b' : DA b}
    {c' : DA c} (f' : DHom f a' b') (g' : DHom g b' c'),
    DHom (D := fun k : hom (F a) (F c) => DHom k (F' a a') (F' c c')) (fmap_comp F f g)
      (dfmap F F' (dcat_comp f' g')) (dcat_comp (dfmap F F' f') (dfmap F F' g')) }.

Arguments dfmap2 {A B DA _ _ _ _ _ _ _ _ _ DB _ _ _ _ _ _ _ _ _} F {_ _} F' {_ _ a b f g p a' b'}
  f' g' p'.
Arguments dfmap_id {A B DA _ _ _ _ _ _ _ _ _ DB _ _ _ _ _ _ _ _ _} F {_ _} F' {_ _ a} a'.
Arguments dfmap_comp {A B DA _ _ _ _ _ _ _ _ _ DB _ _ _ _ _ _ _ _ _} F {_ _} F' {_ _ a b c f g a' b' c'}
  f' g'.

Global Instance is1functor_total {A B : Type} (DA : A -> Type) (DB : B -> Type)
  (F : A -> B) (F' : forall a : A, DA a -> DB (F a)) `{IsD1Functor A B DA DB F F'}
  : Is1Functor (functor_sigma F F').
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p. exists (fmap2 F p.1). exact (dfmap2 F F' f.2 g.2 p.2).
  - intros x. exists (fmap_id F x.1). exact (dfmap_id F F' x.2).
  - intros x y z f g. exists (fmap_comp F f.1 g.1). exact (dfmap_comp F F' f.2 g.2).
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 2. Identity, constant and composite displayed functors *)

Global Instance isd0functor_idmap {A : Type} `{Hom A} (DA : A -> Type) `{!IsDGraph DA}
  : IsD0Functor (fun x : A => x) (fun a a' => a')
  := fun a b f a' b' f' => f'.

Example dfmap_idmap {A : Type} `{Hom A} (DA : A -> Type) `{!IsDGraph DA} {a b : A}
  {f : hom a b} {a' : DA a} {b' : DA b} (f' : DHom f a' b')
  : dfmap (fun x : A => x) (fun a a' => a') f' = f'
  := idpath.

Global Instance isd1functor_idmap {A : Type} (DA : A -> Type) `{IsD1Cat A DA}
  : IsD1Functor (fun x : A => x) (fun a a' => a').
Proof.
  snapply Build_IsD1Functor.
  - intros a b f g p a' b' f' g' p'. exact p'.
  - intros a a'. exact (DId (D := fun k : hom a a => DHom k a' a') (DId a')).
  - intros a b c f g a' b' c' f' g'.
    exact (DId (D := fun k : hom a c => DHom k a' c') (dcat_comp f' g')).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance isd0functor_const {A B : Type} `{Hom A} `{Hom B} `{!CatId B, !CatComp B}
  (DA : A -> Type) `{!IsDGraph DA} (DB : B -> Type) `{!IsDGraph DB, !IsD01Cat DB}
  (x : B) (x' : DB x)
  : IsD0Functor (fun _ : A => x) (fun _ _ => x')
  := fun a b f a' b' f' => DId x'.

Global Instance isd1functor_const {A B : Type} (DA : A -> Type) `{IsD1Cat A DA}
  (DB : B -> Type) `{IsD1Cat B DB} (x : B) (x' : DB x)
  : IsD1Functor (fun _ : A => x) (fun _ _ => x').
Proof.
  snapply Build_IsD1Functor.
  - intros a b f g p a' b' f' g' p'. exact (DId (D := fun k : hom x x => DHom k x' x') (DId x')).
  - intros a a'. exact (DId (D := fun k : hom x x => DHom k x' x') (DId x')).
  - intros a b c f g a' b' c' f' g'.
    apply dgpd_rev. exact (dcat_idl (DId x')).
Defined. (* data: a wild-category structure or cell, computed with *)

Section CompositeFunctor.

  Context {A B C : Type} {DA : A -> Type} {DB : B -> Type} {DC : C -> Type}
    (F : A -> B) (G : B -> C) (F' : forall a : A, DA a -> DB (F a))
    (G' : forall b : B, DB b -> DC (G b)).

  Global Instance isd0functor_compose `{IsDGraph A DA} `{IsDGraph B DB} `{IsDGraph C DC}
    `{!Is0Functor F, !Is0Functor G} `{!IsD0Functor F F', !IsD0Functor G G'}
    : IsD0Functor (G o F) (fun a a' => G' (F a) (F' a a'))
    := fun a b f a' b' f' => dfmap G G' (dfmap F F' f').

  Global Instance isd1functor_compose `{IsD1Cat A DA} `{IsD1Cat B DB} `{IsD1Cat C DC}
    `{!Is0Functor F, !Is1Functor F} `{!Is0Functor G, !Is1Functor G}
    `{!IsD0Functor F F', !IsD1Functor F F'} `{!IsD0Functor G G', !IsD1Functor G G'}
    : IsD1Functor (G o F) (fun a a' => G' (F a) (F' a a')).
  Proof.
    snapply Build_IsD1Functor.
    - intros a b f g p a' b' f' g' p'. exact (dfmap2 G G' _ _ (dfmap2 F F' f' g' p')).
    - intros a a'. exact (dfmap2 G G' _ _ (dfmap_id F F' a') $@' dfmap_id G G' (F' a a')).
    - intros a b c f g a' b' c' f' g'.
      exact (dfmap2 G G' _ _ (dfmap_comp F F' f' g') $@' dfmap_comp G G' (dfmap F F' f') (dfmap F F' g')).
  Defined. (* data: a wild-category structure or cell, computed with *)

End CompositeFunctor.

(** * 3. Products *)

(** Over [(a, b)], the pairs of an object over [a] and one over [b]. *)
Definition pointwise_prod {A B : Type} (DA : A -> Type) (DB : B -> Type) (x : A * B) : Type
  := DA (fst x) * DB (snd x).

Global Instance isdgraph_prod {A B : Type} `{Hom A} `{Hom B} (DA : A -> Type) `{!IsDGraph DA}
  (DB : B -> Type) `{!IsDGraph DB}
  : IsDGraph (pointwise_prod DA DB)
  := fun x y f x' y' => DHom (fst f) (fst x') (fst y') * DHom (snd f) (snd x') (snd y').

Global Instance isd01cat_prod {A B : Type} (DA : A -> Type) `{IsD01Cat A DA}
  (DB : B -> Type) `{IsD01Cat B DB}
  : IsD01Cat (pointwise_prod DA DB).
Proof.
  snapply Build_IsD01Cat.
  - intros x x'. exact (DId (fst x'), DId (snd x')).
  - intros x y z f g x' y' z' f' g'.
    exact (dcat_comp (fst f') (fst g'), dcat_comp (snd f') (snd g')).
Defined. (* data: a wild-category structure or cell, computed with *)

Example did_prod {A B : Type} (DA : A -> Type) `{IsD01Cat A DA}
  (DB : B -> Type) `{IsD01Cat B DB} {x : A * B} (x' : pointwise_prod DA DB x)
  : DId x' = (DId (fst x'), DId (snd x'))
  := idpath.

Global Instance isd0gpd_prod {A B : Type} (DA : A -> Type) `{IsD0Gpd A DA}
  (DB : B -> Type) `{IsD0Gpd B DB}
  : IsD0Gpd (pointwise_prod DA DB)
  := fun x y f x' y' f' => ((fst f')^$', (snd f')^$').

Global Instance isd2graph_prod {A B : Type} `{Is2Graph A} `{Is2Graph B} (DA : A -> Type)
  `{!IsDGraph DA, !IsD2Graph DA} (DB : B -> Type) `{!IsDGraph DB, !IsD2Graph DB}
  : IsD2Graph (pointwise_prod DA DB)
  := fun x y x' y' => isdgraph_prod (fun f => DHom f (fst x') (fst y'))
                        (fun g => DHom g (snd x') (snd y')).

Global Instance isd1cat_prod {A B : Type} (DA : A -> Type) `{IsD1Cat A DA}
  (DB : B -> Type) `{IsD1Cat B DB}
  : IsD1Cat (pointwise_prod DA DB).
Proof.
  snapply Build_IsD1Cat.
  - intros x y x' y'. exact (isd01cat_prod (fun f => DHom f (fst x') (fst y'))
                               (fun g => DHom g (snd x') (snd y'))).
  - intros x y x' y'. exact (isd0gpd_prod (fun f => DHom f (fst x') (fst y'))
                               (fun g => DHom g (snd x') (snd y'))).
  - intros x y z g x' y' z' g' f h p f' h' p'. exact (fst p' $@R' fst g', snd p' $@R' snd g').
  - intros x y z f x' y' z' f' g h p g' h' p'. exact (fst f' $@L' fst p', snd f' $@L' snd p').
  - intros x y z w f g h x' y' z' w' f' g' h'.
    exact (dcat_assoc (fst f') (fst g') (fst h'), dcat_assoc (snd f') (snd g') (snd h')).
  - intros x y z w f g h x' y' z' w' f' g' h'.
    exact (dcat_assoc_opp (fst f') (fst g') (fst h'), dcat_assoc_opp (snd f') (snd g') (snd h')).
  - intros x y f x' y' f'. exact (dcat_idl (fst f'), dcat_idl (snd f')).
  - intros x y f x' y' f'. exact (dcat_idr (fst f'), dcat_idr (snd f')).
Defined. (* data: a wild-category structure or cell, computed with *)
