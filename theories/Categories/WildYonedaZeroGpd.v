(** The Yoneda lemma for wild categories, with values in 0-groupoids.
    The hom-type [hom a b] of a wild 1-category is a 0-groupoid, with
    the 2-cells as morphisms, so the hom-functors land in the wild
    category of 0-groupoids of [WildZeroGpd]. Read this way they are
    1-functors and 1-bifunctors with no morphism extensionality, the
    Yoneda maps are inverse up to 2-cells for any wild 1-category, and
    an equivalence of representables in [Fun11 A ZeroGpd] gives an
    equivalence of the representing objects, and conversely; so none of
    the results needs [Funext] or laws holding as paths. The
    contravariant forms are those of the opposite category.

    Composition is diagrammatic: [opyon_0gpd a] sends [f] to
    postcomposition, [cat_postcomp a f].

    Re-proved from Coq-HoTT WildCat.Yoneda (the two-variable hom-functor
    into [ZeroGpd], [opyon_0gpd] through [natequiv_opyon_equiv_0gpd], and
    [yon_0gpd] through [natequiv_yon_equiv_0gpd]; the module names no
    author).

    Contents:
    1. The two-variable hom-functor into 0-groupoids
    2. The covariant Yoneda lemma
    3. The contravariant Yoneda lemma

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite, WildProd,
    WildEquiv, WildEquivFunctor, WildEquivCore, WildEquivInstances,
    WildNatTrans, WildNatEquiv, WildFunctorCat, WildBifunctor,
    WildZeroGpd; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildProd WildEquiv
  WildEquivFunctor WildEquivCore WildEquivInstances WildNatTrans WildNatEquiv WildFunctorCat
  WildBifunctor WildZeroGpd.

Local Open Scope wild_scope.

(** * 1. The two-variable hom-functor into 0-groupoids *)

Definition opyon_0gpd {A : Type} `{Is1Cat A} (a : A) : A -> ZeroGpd
  := fun b => Build_ZeroGpd (hom a b) _ _ _ _.

Global Instance is0functor_hom_0gpd {A : Type} `{Is1Cat A}
  : Is0Functor (A := wild_op A * A) (B := ZeroGpd) (uncurry (opyon_0gpd (A := A))).
Proof.
  intros [a1 a2] [b1 b2] [f1 f2]; cbn in *; unfold wild_op in *.
  change (hom b1 a1) in f1.
  exact (Build_Fun01' (A := opyon_0gpd a1 a2) (B := opyon_0gpd b1 b2)
           (fun g => cat_comp f1 (cat_comp g f2)) (fun g h p => f1 $@L (p $@R f2))).
Defined. (* data: a 0-functor, computed with *)

Global Instance is1functor_hom_0gpd {A : Type} `{Is1Cat A}
  : Is1Functor (A := wild_op A * A) (B := ZeroGpd) (uncurry (opyon_0gpd (A := A))).
Proof.
  snapply Build_Is1Functor.
  - intros [a1 a2] [b1 b2] [f1 f2] [g1 g2] [p1 p2] q; cbn in *; unfold wild_op in *.
    change (hom b1 a1) in f1, g1; change (@hom (hom b1 a1) _ f1 g1) in p1.
    exact ((p1 $@R _) $@ (g1 $@L (q $@L p2))).
  - intros [a1 a2] f; cbn in *; unfold wild_op in *.
    exact (cat_idl _ $@ cat_idr f).
  - intros [a1 a2] [b1 b2] [c1 c2] [f1 f2] [g1 g2] h; cbn in *; unfold wild_op in *.
    change (hom b1 a1) in f1; change (hom c1 b1) in g1.
    exact (cat_assoc_opp g1 f1 _
             $@ (g1 $@L ((f1 $@L cat_assoc h f2 g2) $@ cat_assoc f1 _ g2))).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is0bifunctor_hom_0gpd {A : Type} `{Is1Cat A}
  : Is0Bifunctor (A := wild_op A) (B := A) (C := ZeroGpd) (opyon_0gpd (A := A))
  := @Build_Is0Bifunctor' (wild_op A) A ZeroGpd _ _ _ _ _ (opyon_0gpd (A := A))
       is0functor_hom_0gpd.

Global Instance is1bifunctor_hom_0gpd {A : Type} `{Is1Cat A}
  : Is1Bifunctor (A := wild_op A) (B := A) (C := ZeroGpd) (opyon_0gpd (A := A))
  := @Build_Is1Bifunctor' (wild_op A) A ZeroGpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (opyon_0gpd (A := A)) is0functor_hom_0gpd is1functor_hom_0gpd.

(** * 2. The covariant Yoneda lemma *)

Global Instance is0functor_opyon_0gpd {A : Type} `{Is1Cat A} (a : A)
  : Is0Functor (opyon_0gpd a)
  := fun b c f => Build_Fun01 (A := opyon_0gpd a b) (B := opyon_0gpd a c) (cat_postcomp a f).

Global Instance is1functor_opyon_0gpd {A : Type} `{Is1Cat A} (a : A)
  : Is1Functor (opyon_0gpd a).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p h; exact (h $@L p).
  - intros x h; exact (cat_idr h).
  - intros x y z f g h; exact (cat_assoc h f g).
Defined. (* data: a wild-category structure or cell, computed with *)

Example fmap_opyon_0gpd {A : Type} `{Is1Cat A} (a : A) {b c : A} (f : hom b c) (g : hom a b)
  : fmap (opyon_0gpd a) f g = cat_comp g f
  := idpath.

Definition opyoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F}
  : F a -> (opyon_0gpd a $=> F)
  := fun x b => Build_Fun01' (A := opyon_0gpd a b) (B := F b) (fun f => fmap F f x)
                  (fun f1 f2 h => fmap2 F h x).

Definition un_opyoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F}
  : (opyon_0gpd a $=> F) -> F a
  := fun alpha => alpha a (cat_id a).

Example un_opyoneda_0gpd_opyoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : un_opyoneda_0gpd a F (opyoneda_0gpd a F x) = fmap F (cat_id a) x
  := idpath.

Global Instance is1natural_opyoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : Is1Natural (opyon_0gpd a) F (opyoneda_0gpd a F x)
  := Build_Is1Natural (opyoneda_0gpd a F x) (fun b c f g => fmap_comp F g f x).

Definition opyoneda_isinj_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F}
  (x x' : F a) (p : forall b : A, opyoneda_0gpd a F x b $== opyoneda_0gpd a F x' b)
  : x $== x'
  := gpd_comp (A := F a) (gpd_comp (A := F a) (fmap_id F a x)^$ (p a (cat_id a)))
       (fmap_id F a x').

(** [opyon_0gpd] is faithful. *)
Definition opyon_faithful_0gpd {A : Type} `{Is1Cat A} (a b : A) (f g : hom b a)
  (p : forall (c : A) (h : hom a c), cat_comp f h $== cat_comp g h)
  : f $== g
  := opyoneda_isinj_0gpd a (opyon_0gpd b) f g p.

Definition opyoneda_issect_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : un_opyoneda_0gpd a F (opyoneda_0gpd a F x) $== x
  := fmap_id F a x.

(** The other composite, for a natural transformation; its naturality
    witness is not recovered. *)
Definition opyoneda_isretr_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F}
  (alpha : opyon_0gpd a $=> F) {alnat : Is1Natural (opyon_0gpd a) F alpha} (b : A)
  : opyoneda_0gpd a F (un_opyoneda_0gpd a F alpha) b $== alpha b
  := fun f => gpd_comp (A := F b)
       (@isnat _ _ _ _ _ _ _ _ _ _ _ _ alpha alnat _ _ f (cat_id a))^$
       (fmap (alpha b) (cat_idl f)).

Definition opyon_cancel_0gpd {A : Type} `{Is1Cat A} (a b : A)
  : (opyon_0gpd a $=> opyon_0gpd b) -> hom b a
  := un_opyoneda_0gpd a (opyon_0gpd b).

Definition opyon1_0gpd {A : Type} `{Is1Cat A} (a : A) : Fun11 A ZeroGpd
  := Build_Fun11 _ _ (opyon_0gpd a).

(** Equivalent representables have equivalent representing objects;
    each component need only be an equivalence of 0-groupoids. *)
Definition opyon_equiv_0gpd {A : Type} `{HasEquivs A} {a b : A}
  (f : opyon1_0gpd a $<~> opyon1_0gpd b)
  : b $<~> a.
Proof.
  refine (cate_adjointify (cate_fun (f a) (cat_id a)) (cate_fun (f^-1$ b) (cat_id b)) _ _).
  - exact (opyoneda_isretr_0gpd _ _ (cate_fun f^-1$) a _ $@ cate_issect (f a) (cat_id a)).
  - exact (opyoneda_isretr_0gpd _ _ (cate_fun f) b _ $@ cate_isretr (f b) (cat_id b)).
Defined. (* data: an equivalence in a wild category, computed with *)

Definition equiv_postcompose_cat_equiv_0gpd {A : Type} `{HasEquivs A} {x y z : A}
  (f : y $<~> z)
  : opyon_0gpd x y $<~> opyon_0gpd x z
  := emap (opyon_0gpd x) f.

Definition equiv_precompose_cat_equiv_0gpd {A : Type} `{HasEquivs A} {x y z : A}
  (f : x $<~> y)
  : opyon_0gpd y z $<~> opyon_0gpd x z
  := @equiv_postcompose_cat_equiv_0gpd (wild_op A) _ (is2graph_op (A := A))
       (catid_op (A := A)) (catcomp_op (A := A)) (is1cat_op (A := A))
       (hasequivs_op (A := A)) z y x f.

Definition natequiv_opyon_equiv_0gpd {A : Type} `{HasEquivs A} {a b : A} (e : b $<~> a)
  : opyon1_0gpd a $<~> opyon1_0gpd b
  := Build_NatEquiv (opyon_0gpd a) (opyon_0gpd b)
       (fun c => equiv_precompose_cat_equiv_0gpd e)
       (is1natural_natequiv := is1natural_opyoneda_0gpd a (opyon_0gpd b) (cate_fun e)).

(** * 3. The contravariant Yoneda lemma *)

Definition yon_0gpd {A : Type} `{Is1Cat A} (a : A) : wild_op A -> ZeroGpd
  := opyon_0gpd (A := wild_op A) a.

Global Instance is0functor_yon_0gpd {A : Type} `{Is1Cat A} (a : A)
  : Is0Functor (yon_0gpd a)
  := is0functor_opyon_0gpd (A := wild_op A) a.

Global Instance is1functor_yon_0gpd {A : Type} `{Is1Cat A} (a : A)
  : Is1Functor (yon_0gpd a)
  := is1functor_opyon_0gpd (A := wild_op A) a.

Example fmap_yon_0gpd {A : Type} `{Is1Cat A} (a : A) {b c : A} (f : hom c b) (g : hom b a)
  : fmap (yon_0gpd a) (a := b) (b := c) f g = cat_comp f g
  := idpath.

Definition yoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F}
  : F a -> (yon_0gpd a $=> F)
  := opyoneda_0gpd (A := wild_op A) a F.

Definition un_yoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> ZeroGpd) `{!Is0Functor F}
  : (yon_0gpd a $=> F) -> F a
  := un_opyoneda_0gpd (A := wild_op A) a F.

Global Instance is1natural_yoneda_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : Is1Natural (yon_0gpd a) F (yoneda_0gpd a F x)
  := is1natural_opyoneda_0gpd (A := wild_op A) a F x.

Definition yoneda_isinj_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F}
  (x x' : F a) (p : forall b : A, yoneda_0gpd a F x b $== yoneda_0gpd a F x' b)
  : x $== x'
  := @opyoneda_isinj_0gpd (wild_op A) _ (is2graph_op (A := A)) (catid_op (A := A))
       (catcomp_op (A := A)) (is1cat_op (A := A)) a F _ _ x x' p.

Definition yon_faithful_0gpd {A : Type} `{Is1Cat A} (a b : A) (f g : hom b a)
  (p : forall (c : A) (h : hom c b), cat_comp h f $== cat_comp h g)
  : f $== g
  := @opyon_faithful_0gpd (wild_op A) _ (is2graph_op (A := A)) (catid_op (A := A))
       (catcomp_op (A := A)) (is1cat_op (A := A)) b a f g p.

Definition yoneda_issect_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F} (x : F a)
  : un_yoneda_0gpd a F (yoneda_0gpd a F x) $== x
  := opyoneda_issect_0gpd (A := wild_op A) a F x.

Definition yoneda_isretr_0gpd {A : Type} `{Is1Cat A} (a : A)
  (F : wild_op A -> ZeroGpd) `{!Is0Functor F, !Is1Functor F}
  (alpha : yon_0gpd a $=> F) {alnat : Is1Natural (yon_0gpd a) F alpha} (b : A)
  : yoneda_0gpd a F (un_yoneda_0gpd a F alpha) b $== alpha b
  := opyoneda_isretr_0gpd (A := wild_op A) a F alpha b.

Definition yon_cancel_0gpd {A : Type} `{Is1Cat A} (a b : A)
  : (yon_0gpd a $=> yon_0gpd b) -> hom a b
  := opyon_cancel_0gpd (A := wild_op A) a b.

Definition yon1_0gpd {A : Type} `{Is1Cat A} (a : A) : Fun11 (wild_op A) ZeroGpd
  := opyon1_0gpd (A := wild_op A) a.

Definition yon_equiv_0gpd {A : Type} `{HasEquivs A} {a b : A}
  (f : yon1_0gpd a $<~> yon1_0gpd b)
  : a $<~> b
  := opyon_equiv_0gpd (A := wild_op A) f.

Definition natequiv_yon_equiv_0gpd {A : Type} `{HasEquivs A} {a b : A} (e : a $<~> b)
  : yon1_0gpd a $<~> yon1_0gpd b
  := @natequiv_opyon_equiv_0gpd (wild_op A) _ (is2graph_op (A := A))
       (catid_op (A := A)) (catcomp_op (A := A)) (is1cat_op (A := A))
       (hasequivs_op (A := A)) a b e.
