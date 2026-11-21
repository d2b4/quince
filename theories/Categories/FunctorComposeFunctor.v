(** Composition of functors is itself a functor
    [[C, D] × [D, E] → [C, E]], acting on natural transformations by
    horizontal composition, and in curried form a functor
    [[C, D] → [[D, E], [C, E]]]; precomposition with an essentially
    surjective functor is faithful (The Univalent Foundations Program,
    Homotopy Type Theory, first edition, current online build,
    Lemma 9.9.1, p. 332); and the functor precategory is a functor
    [Catᵒᵖ × Cat → Cat] on the precategory of precategories satisfying a
    family closed under functor precategories.

    Re-proved from Coq-HoTT Categories.Functor.Composition.Functorial.Core
    ([compose_functor], [compose_functor_uncurried]),
    .Functorial.Attributes
    ([isfaithful_precomposition_essentially_surjective]),
    Categories.NaturalTransformation.Composition.Functorial
    ([whiskerL_functor], [whiskerR_functor]) and
    Categories.FunctorCategory.Functorial ([functor_uncurried],
    [functor]); Jason Gross. Coq-HoTT's [Functor.Prod.Functorial] is
    [ExponentialLaws.exp_prod_inv] and its whiskering functors are
    [FunctorPointwise.functor_postcompose] and [functor_precompose];
    the curried composition is [ExponentialCurry.exp_curry_ob] of the
    uncurried one; faithfulness is stated as injectivity of
    [pre_whisker] on natural transformations.

    Contents:
    1. Composition as a functor
    2. Precomposition with an essentially surjective functor is faithful
    3. The functor precategory as a functor

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.Functor.Composition.Functorial.Core, .Attributes,
    Functor.Prod.Functorial, NaturalTransformation.Composition.Functorial,
    FunctorCategory.Functorial; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 242 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory Iso
  FullyFaithful ProdCategory CatPrecategory FunctorPointwise ExponentialCurry.

(** * 1. Composition as a functor *)

Section Compose.

  Context `{Funext} (C D E : PreCategory).

  Local Notation "[ X , Y ]" := (functor_precategory X Y).

  (** The horizontal composite of [T : F ⇒ F'] and [U : G ⇒ G'],
      [G (T a)] followed by [U (F' a)]. *)
  Definition nattrans_hcomp {F F' : Functor C D} {G G' : Functor D E}
    (T : NatTrans F F') (U : NatTrans G G')
    : NatTrans (functor_compose F G) (functor_compose F' G').
  Proof.
    snapply Build_NatTrans.
    - intro a. exact (cat_comp (fmor G (T a)) (U (F' a))).
    - intros a b f; cbn.
      refine (assoc _ _ _ @ _).
      refine (ap (fun w => cat_comp w _) ((fmor_comp G _ _)^ @ ap (fmor G) (nt_natural T f)
                                          @ fmor_comp G _ _) @ _).
      refine (assoc' _ _ _ @ _ @ assoc _ _ _). apply ap. exact (nt_natural U (fmor F' f)).
  Defined. (* data: its value is computed with *)

  Example nattrans_hcomp_component {F F' : Functor C D} {G G' : Functor D E}
    (T : NatTrans F F') (U : NatTrans G G') (a : C)
    : nattrans_hcomp T U a = cat_comp (fmor G (T a)) (U (F' a)) := idpath.

  Definition functor_compose_functor : Functor (prod_precategory [C, D] [D, E]) [C, E].
  Proof.
    srefine (Build_Functor (prod_precategory [C, D] [D, E]) [C, E]
               (fun x => functor_compose (fst x) (snd x))
               (fun x y h => nattrans_hcomp (fst h) (snd h)) _ _).
    - intro x. apply path_nattrans. intro a. cbn.
      exact (ap (fun w => cat_comp w _) (fmor_id (snd x) _) @ id_left _).
    - intros x y z h k. apply path_nattrans. intro a. cbn.
      refine (ap (fun w => cat_comp w _) (fmor_comp (snd x) _ _) @ _).
      refine (assoc' _ _ _ @ _ @ assoc _ _ _). apply ap.
      refine (assoc _ _ _ @ _ @ assoc' _ _ _). apply (ap (fun w => cat_comp w _)).
      exact (nt_natural (snd h) (fst k a)).
  Defined. (* data: its value is computed with *)

  (** Curried: [F ↦ (G ↦ F ; G)]. *)
  Definition compose_functor : Functor [C, D] [[D, E], [C, E]]
    := exp_curry_ob [C, D] [D, E] [C, E] functor_compose_functor.

  Example compose_functor_fobj (F : Functor C D) (G : Functor D E) (a : C)
    : compose_functor F G a = G (F a) := idpath.

End Compose.

(** * 2. Precomposition with an essentially surjective functor is faithful *)

Lemma pre_whisker_faithful `{Funext} {A B C : PreCategory} (K : Functor A B)
  (HK : essentially_surjective K) {F G : Functor B C} (T U : NatTrans F G)
  : pre_whisker K T = pre_whisker K U -> T = U.
Proof.
  intro e. apply path_nattrans. intro b.
  pose (e' := fun a => ap (fun V => nt_component V a) e : T (K a) = U (K a)).
  generalize (HK b). apply Trunc_rec. intros [a s].
  (* [T b] is read off [T (K a)] through the isomorphism [s : K a ≅ b]. *)
  assert (r : forall V : NatTrans F G,
             V b = cat_comp (fmor F (iso_inv (iso_is_iso s))) (cat_comp (V (K a)) (fmor G (iso_mor s)))).
  { intro V. rewrite <- (nt_natural V (iso_mor s)), assoc, <- (fmor_comp F).
    rewrite (iso_retr (iso_is_iso s)), (fmor_id F). exact (id_left _)^. }
  rewrite (r T), (r U). exact (ap (fun w => cat_comp _ (cat_comp w _)) (e' a)).
Qed.

(** * 3. The functor precategory as a functor *)

Section FunctorCategoryFunctor.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D))
    (HP : forall C D : PreCategory, P C -> P D -> P (functor_precategory C D)).

  Local Notation Cat := (cat_precategory P HF).

  (** [(C, D) ↦ [C, D]], contravariant in [C]. *)
  Definition functor_category_functor : Functor (prod_precategory (opposite Cat) Cat) Cat.
  Proof.
    srefine (Build_Functor (prod_precategory (opposite Cat) Cat) Cat
               (fun x => (functor_precategory (fst x).1 (snd x).1;
                          HP _ _ (fst x).2 (snd x).2))
               (fun x y h => functor_pointwise (fst h) (snd h)) _ _).
    - intro x. exact (functor_pointwise_id _ _).
    - intros x y z h k. exact (functor_pointwise_compose _ _ _ _).
  Defined. (* data: its value is computed with *)

  Example functor_category_functor_fobj (C D : Cat)
    : (functor_category_functor (C, D)).1 = functor_precategory C.1 D.1 := idpath.

End FunctorCategoryFunctor.
