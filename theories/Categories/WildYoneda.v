(** The Yoneda lemma for wild categories, with values in types. The
    hom-types of a wild category form a functor of two variables, from
    the opposite times the category into the universe; it is a
    1-functor, and a 1-bifunctor, when the category has morphism
    extensionality. The covariant representable functor [opyon a]
    sends [b] to [hom a b]. An element of [F a], for a 0-functor [F]
    into types, gives a transformation from [opyon a] to [F], natural
    when [F] is a 1-functor; evaluating a transformation at the
    identity goes back, inverse to it on one side always and on the
    other for a natural transformation when the laws of the category
    hold as paths. So [opyon] is faithful, a transformation between
    representables comes from a morphism between the representing
    objects, and equivalent representables have equivalent
    representing objects. The contravariant forms, [yon], are those of
    the opposite category.

    Composition is diagrammatic: [opyon a] sends [f] to
    postcomposition, [fun g => cat_comp g f], and the composite of two
    maps of types in the wild category of types is [g o f].

    Re-proved from Coq-HoTT WildCat.Yoneda (the two-variable
    hom-functor, [fun01_hom], [opyon] through [natequiv_opyon_equiv],
    [equiv_postcompose_cat_equiv] and its three companions, and their
    contravariant forms [yon] through [natequiv_yon_equiv]; the module
    names no author). The 0-groupoid forms are in [WildYonedaZeroGpd].

    Contents:
    1. The two-variable hom-functor
    2. Covariant representable functors
    3. The covariant Yoneda lemma
    4. The contravariant Yoneda lemma

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildOpposite, WildProd, WildEquiv, WildEquivFunctor, WildEquivCore,
    WildEquivInstances, WildUniverse, WildNatTrans, WildNatEquiv,
    WildFunctorCat, WildBifunctor; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildOpposite WildProd
  WildEquiv WildEquivFunctor WildEquivCore WildEquivInstances WildUniverse WildNatTrans WildNatEquiv
  WildFunctorCat WildBifunctor.

Local Open Scope wild_scope.

(** * 1. The two-variable hom-functor *)

(** [(f1, f2)] sends [g] to [f1] then [g] then [f2]. *)
Global Instance is0functor_hom {A : Type} `{Hom A} `{!CatComp A}
  : Is0Functor (A := wild_op A * A) (B := Type) (uncurry (@hom A _)).
Proof.
  intros [a1 a2] [b1 b2] [f1 f2] g; cbn in *.
  exact (@cat_comp A _ _ b1 a1 b2 f1 (cat_comp g f2)).
Defined. (* data: a 0-functor, computed with *)

Global Instance is1functor_hom {A : Type} `{HasMorExt A}
  : Is1Functor (A := wild_op A * A) (B := Type) (uncurry (@hom A _)).
Proof.
  snapply Build_Is1Functor.
  - intros [a1 a2] [b1 b2] [f1 f2] [g1 g2] [p1 p2] q; cbn in *; unfold wild_op in *.
    change (hom b1 a1) in f1, g1; change (@hom (hom b1 a1) _ f1 g1) in p1.
    exact (path_mor ((p1 $@R _) $@ (g1 $@L (q $@L p2)))).
  - intros [a1 a2] f; cbn in *; unfold wild_op in *.
    apply path_mor.
    exact (cat_idl _ $@ cat_idr f).
  - intros [a1 a2] [b1 b2] [c1 c2] [f1 f2] [g1 g2] h; cbn in *; unfold wild_op in *.
    change (hom b1 a1) in f1; change (hom c1 b1) in g1.
    change (cat_comp (cat_comp g1 f1) (cat_comp h (cat_comp f2 g2))
      = cat_comp g1 (cat_comp (cat_comp f1 (cat_comp h f2)) g2)).
    exact (path_mor (cat_assoc_opp g1 f1 _
             $@ (g1 $@L ((f1 $@L cat_assoc h f2 g2) $@ cat_assoc f1 _ g2)))).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0bifunctor_hom {A : Type} `{Hom A} `{!CatId A, !CatComp A}
  : Is0Bifunctor (A := wild_op A) (B := A) (C := Type) (@hom A _)
  := @Build_Is0Bifunctor' (wild_op A) A Type _ _ _ _ _ (@hom A _) is0functor_hom.

Global Instance is1bifunctor_hom {A : Type} `{HasMorExt A}
  : Is1Bifunctor (A := wild_op A) (B := A) (C := Type) (@hom A _)
  := @Build_Is1Bifunctor' (wild_op A) A Type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@hom A _) is0functor_hom is1functor_hom.

Definition fun01_hom {A : Type} `{Hom A} `{!CatComp A} : Fun01 (wild_op A * A) Type
  := @Build_Fun01 (wild_op A * A) Type _ _ (uncurry (@hom A _)) is0functor_hom.

Example fmap_hom {A : Type} `{Hom A} `{!CatComp A} {a1 a2 b1 b2 : A}
  (f1 : hom b1 a1) (f2 : hom a2 b2) (g : hom a1 a2)
  : fmap (A := wild_op A * A) (B := Type) (uncurry (@hom A _)) (a := (a1, a2)) (b := (b1, b2))
      (f1, f2) g
    = cat_comp f1 (cat_comp g f2)
  := idpath.

(** * 2. Covariant representable functors *)

Definition opyon {A : Type} `{Hom A} (a : A) : A -> Type := fun b => hom a b.

Global Instance is0functor_opyon {A : Type} `{Hom A} `{!CatComp A} (a : A)
  : Is0Functor (opyon a)
  := fun b c f g => cat_comp g f.

Global Instance is1functor_opyon {A : Type} `{HasMorExt A} (a : A)
  : Is1Functor (opyon a).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p h; exact (path_mor (h $@L p)).
  - intros x h; exact (path_mor (cat_idr h)).
  - intros x y z f g h; exact (path_mor (cat_assoc h f g)).
Defined. (* data: a wild-category structure or cell, computed with *)

Example fmap_opyon {A : Type} `{Hom A} `{!CatComp A} (a : A) {b c : A}
  (f : hom b c) (g : hom a b)
  : fmap (opyon a) f g = cat_comp g f
  := idpath.

Definition opyon1 {A : Type} `{Hom A} `{!CatComp A} (a : A) : Fun01 A Type
  := Build_Fun01 (opyon a).

Definition opyon11 {A : Type} `{HasMorExt A} (a : A) : Fun11 A Type
  := Build_Fun11 _ _ (opyon a).

(** Composing with an equivalence is an equivalence of hom-types. *)
Definition equiv_postcompose_cat_equiv {A : Type} `{HasEquivs A} `{!HasMorExt A}
  {x y z : A} (f : y $<~> z)
  : hom x y <~> hom x z
  := emap (opyon x) f.

Definition equiv_precompose_cat_equiv {A : Type} `{HasEquivs A} `{!HasMorExt A}
  {x y z : A} (f : x $<~> y)
  : hom y z <~> hom x z
  := @equiv_postcompose_cat_equiv (wild_op A) _ _ _ _ _ _ _ z y x f.

(** In the core, for which morphism extensionality is an assumption of
    its own: being an equivalence need not be a proposition. *)
Definition equiv_postcompose_core_cat_equiv {A : Type} `{HasEquivs A}
  `{!HasMorExt (core A)} {x y z : A} (f : y $<~> z)
  : (x $<~> y) <~> (x $<~> z)
  := @equiv_postcompose_cat_equiv (core A) _ _ _ _ _ _ _
       (Build_core x) (Build_core y) (Build_core z) f.

Definition equiv_precompose_core_cat_equiv {A : Type} `{HasEquivs A}
  `{!HasMorExt (core A)} {x y z : A} (f : x $<~> y)
  : (y $<~> z) <~> (x $<~> z)
  := @equiv_precompose_cat_equiv (core A) _ _ _ _ _ _ _
       (Build_core x) (Build_core y) (Build_core z) f.

(** * 3. The covariant Yoneda lemma *)

Definition opyoneda {A : Type} `{Hom A} `{!CatComp A} (a : A)
  (F : A -> Type) `{!Is0Functor F}
  : F a -> (opyon a $=> F)
  := fun x b f => fmap F f x.

Definition un_opyoneda {A : Type} `{Hom A} `{!CatId A, !CatComp A} (a : A)
  (F : A -> Type) `{!Is0Functor F}
  : (opyon a $=> F) -> F a
  := fun alpha => alpha a (cat_id a).

Example un_opyoneda_opyoneda {A : Type} `{Hom A} `{!CatId A, !CatComp A} (a : A)
  (F : A -> Type) `{!Is0Functor F} (x : F a)
  : un_opyoneda a F (opyoneda a F x) = fmap F (cat_id a) x
  := idpath.

Global Instance is1natural_opyoneda {A : Type} `{Is1Cat A} (a : A)
  (F : A -> Type) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : Is1Natural (opyon a) F (opyoneda a F x)
  := Build_Is1Natural (opyoneda a F x) (fun b c f g => fmap_comp F g f x).

(** [opyoneda] is injective. *)
Definition opyoneda_isinj {A : Type} `{Is1Cat A} (a : A)
  (F : A -> Type) `{!Is0Functor F, !Is1Functor F}
  (x x' : F a) (p : forall b, opyoneda a F x b == opyoneda a F x' b)
  : x = x'
  := (fmap_id F a x)^ @ p a (cat_id a) @ fmap_id F a x'.

(** [opyon] is faithful; the direct proof needs only the laws as
    paths, not a 1-functor. *)
Definition opyon_faithful {A : Type} `{Is1Cat_Strong A} (a b : A) (f g : hom b a)
  (p : forall (c : A) (h : hom a c), cat_comp f h = cat_comp g h)
  : f = g
  := (cat_idr_strong f)^ @ p a (cat_id a) @ cat_idr_strong g.

Definition opyoneda_issect {A : Type} `{Is1Cat A} (a : A)
  (F : A -> Type) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : un_opyoneda a F (opyoneda a F x) = x
  := fmap_id F a x.

(** The other composite, for a natural transformation and laws holding
    as paths; the naturality witness itself is not recovered. *)
Definition opyoneda_isretr {A : Type} `{Is1Cat_Strong A} (a : A)
  (F : A -> Type) `{!Is0Functor F, !Is1Functor F}
  (alpha : opyon a $=> F) {alnat : Is1Natural (opyon a) F alpha} (b : A)
  : opyoneda a F (un_opyoneda a F alpha) b $== alpha b
  := fun f => (@isnat _ _ _ _ _ _ _ _ _ _ _ _ alpha alnat _ _ f (cat_id a))^
                @ ap (alpha b) (cat_idl_strong f).

(** A transformation between representables gives a morphism between
    the representing objects. *)
Definition opyon_cancel {A : Type} `{Hom A} `{!CatId A, !CatComp A} (a b : A)
  : (opyon a $=> opyon b) -> hom b a
  := un_opyoneda a (opyon b).

(** Equivalent representables have equivalent representing objects. *)
Definition opyon_equiv {A : Type} `{HasEquivs A} `{!Is1Cat_Strong A} {a b : A}
  : (opyon1 a $<~> opyon1 b) -> (b $<~> a).
Proof.
  intros f.
  refine (cate_adjointify (cate_fun (f a) (cat_id a)) (cate_fun (f^-1$ b) (cat_id b)) _ _).
  - refine (@Hom_path (hom a a) _ (is1cat_hom_id a a) _ _ _).
    refine ((isnat_natequiv (f^-1$) (cate_fun (f a) (cat_id a)) (cat_id b))^ @ _).
    exact (ap (cate_fun (f^-1$ a)) (cat_idl_strong _) @ cate_issect (f a) (cat_id a)).
  - refine (@Hom_path (hom b b) _ (is1cat_hom_id b b) _ _ _).
    refine ((isnat_natequiv f (cate_fun (f^-1$ b) (cat_id b)) (cat_id a))^ @ _).
    exact (ap (cate_fun (f b)) (cat_idl_strong _) @ cate_isretr (f b) (cat_id b)).
Defined. (* data: an equivalence in a wild category, computed with *)

Definition natequiv_opyon_equiv {A : Type} `{HasEquivs A} `{!HasMorExt A} {a b : A}
  : (b $<~> a) -> (opyon1 a $<~> opyon1 b)
  := fun e => Build_NatEquiv (opyon a) (opyon b) (fun c => equiv_precompose_cat_equiv e)
                (is1natural_natequiv := is1natural_opyoneda _ _ _).

(** * 4. The contravariant Yoneda lemma *)

Definition yon {A : Type} `{Hom A} (a : A) : wild_op A -> Type
  := opyon (A := wild_op A) a.

Global Instance is0functor_yon {A : Type} `{Hom A} `{!CatComp A} (a : A)
  : Is0Functor (yon a)
  := is0functor_opyon (A := wild_op A) a.

Global Instance is1functor_yon {A : Type} `{HasMorExt A} (a : A)
  : Is1Functor (yon a)
  := is1functor_opyon (A := wild_op A) a.

Example fmap_yon {A : Type} `{Hom A} `{!CatComp A} (a : A) {b c : A}
  (f : hom c b) (g : hom b a)
  : fmap (yon a) (a := b) (b := c) f g = cat_comp f g
  := idpath.

Definition yoneda {A : Type} `{Hom A} `{!CatComp A} (a : A)
  (F : wild_op A -> Type) `{!Is0Functor F}
  : F a -> (yon a $=> F)
  := opyoneda (A := wild_op A) a F.

Definition un_yoneda {A : Type} `{Hom A} `{!CatId A, !CatComp A} (a : A)
  (F : wild_op A -> Type) `{!Is0Functor F}
  : (yon a $=> F) -> F a
  := un_opyoneda (A := wild_op A) a F.

Global Instance is1natural_yoneda {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> Type) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : Is1Natural (yon a) F (yoneda a F x)
  := is1natural_opyoneda (A := wild_op A) a F x.

Definition yoneda_isinj {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> Type) `{!Is0Functor F, !Is1Functor F}
  (x x' : F a) (p : forall b, yoneda a F x b == yoneda a F x' b)
  : x = x'
  := @opyoneda_isinj (wild_op A) _ (is2graph_op (A := A)) (catid_op (A := A))
       (catcomp_op (A := A)) (is1cat_op (A := A)) a F _ _ x x' p.

Definition yon_faithful {A : Type} `{Is1Cat_Strong A} (a b : A) (f g : hom b a)
  (p : forall (c : A) (h : hom c b), cat_comp h f = cat_comp h g)
  : f = g
  := opyon_faithful (A := wild_op A) b a f g p.

Definition yoneda_issect {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> Type) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : un_yoneda a F (yoneda a F x) = x
  := opyoneda_issect (A := wild_op A) a F x.

(** The 1-functor instance is stated over the opposite's strong
    structure, which instance search would otherwise reach the other
    way round. *)
Definition yoneda_isretr {A : Type} `{Is1Cat_Strong A} (a : A)
  (F : wild_op A -> Type) `{!Is0Functor F}
  `{!@Is1Functor _ _ _ _ _ _ (is1cat_is1cat_strong (wild_op A)) _ _ _ _ _ F _}
  (alpha : yon a $=> F) {alnat : Is1Natural (yon a) F alpha} (b : A)
  : yoneda a F (un_yoneda a F alpha) b $== alpha b
  := opyoneda_isretr (A := wild_op A) a F alpha b.

Definition yon_cancel {A : Type} `{Hom A} `{!CatId A, !CatComp A} (a b : A)
  : (yon a $=> yon b) -> hom a b
  := un_yoneda a (yon b).

Definition yon1 {A : Type} `{Hom A} `{!CatComp A} (a : A) : Fun01 (wild_op A) Type
  := opyon1 (A := wild_op A) a.

Definition yon11 {A : Type} `{HasMorExt A} (a : A) : Fun11 (wild_op A) Type
  := opyon11 (A := wild_op A) a.

Definition yon_equiv {A : Type} `{HasEquivs A} `{!Is1Cat_Strong A} (a b : A)
  : (yon1 a $<~> yon1 b) -> (a $<~> b)
  := opyon_equiv (A := wild_op A).

Definition natequiv_yon_equiv {A : Type} `{HasEquivs A} `{!HasMorExt A} (a b : A)
  : (a $<~> b) -> (yon1 a $<~> yon1 b)
  := natequiv_opyon_equiv (A := wild_op A).
