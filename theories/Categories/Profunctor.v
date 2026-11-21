(** Profunctors: a profunctor from [C] to [D] is a functor
    [Dᵒᵖ × C → Set]. The hom profunctor [hom : Cᵒᵖ × C → Set] is the
    identity profunctor; restricting a profunctor along a functor on
    each side gives another, and restricting the hom profunctor gives
    the representable profunctor [D(1, F)] and the corepresentable one
    [D(F, 1)] of a functor [F : C → D]. A natural transformation
    [F ⇒ G] induces morphisms of profunctors [D(1, F) ⇒ D(1, G)] and
    [D(G, 1) ⇒ D(F, 1)].

    Re-proved from Coq-HoTT Categories.Profunctor.Core ([Profunctor]),
    Categories.Profunctor.Identity ([identity]),
    Categories.Profunctor.Representable ([representable],
    [corepresentable]) and Categories.HomFunctor ([hom_functor],
    [contravariant_hom_functor]); Jason Gross. Composition is
    diagrammatic, so the hom profunctor sends [(f, g)] to
    [h ↦ f ; h ; g]. Restriction, the hom profunctor's agreement with
    [Yoneda.yoneda_obj] and the induced morphisms are added here;
    Coq-HoTT's notations [x -|-> y], [x ⇸ y] and [1] are not kept.

    Contents:
    1. Profunctors and the hom profunctor
    2. Restriction along functors
    3. Representable and corepresentable profunctors
    4. Morphisms induced by natural transformations

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Profunctor, Profunctor.Core,
    Profunctor.Identity, Profunctor.Representable, Profunctor.Notations,
    Profunctor.Utf8; HomFunctor (`hom_functor`, `contravariant_hom_functor`);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 164 upstream lines;
    reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorPath
  ProdCategory Yoneda.

(** * 1. Profunctors and the hom profunctor *)

Definition Profunctor `{Funext} (C D : PreCategory) : Type
  := Functor (prod_precategory (opposite D) C) hset_precategory.

Section HomProfunctor.

  Context `{Funext} (C : PreCategory).

  Local Lemma hom_profunctor_comp_law {a b c d e k : C} (g1 : hom a b) (f1 : hom b c)
    (h : hom c d) (f2 : hom d e) (g2 : hom e k)
    : cat_comp (cat_comp g1 f1) (cat_comp h (cat_comp f2 g2))
      = cat_comp g1 (cat_comp (cat_comp f1 (cat_comp h f2)) g2).
  Proof. exact ((assoc _ _ _)^ @ ap (cat_comp g1) (ap (cat_comp f1) (assoc _ _ _) @ assoc _ _ _)). Qed.

  (** [hom (a, b) = hom a b], and [(f, g) : (a, b) → (a', b')], with
      [f : a' → a] and [g : b → b'], acts by [h ↦ f ; h ; g]. *)
  Definition hom_profunctor : Profunctor C C.
  Proof.
    snapply (Build_Functor (prod_precategory (opposite C) C) hset_precategory
               (fun x => hom_set C (fst x) (snd x))
               (fun x y (f : hom x y) (h : @hom C _ (fst x) (snd x))
                  => @cat_comp C (cat_hom C) (cat_compm C) (fst y) (fst x) (snd y) (fst f)
                    (@cat_comp C (cat_hom C) (cat_compm C) (fst x) (snd x) (snd y) h (snd f)))).
    - intro x. apply path_forall. intro h.
      exact (id_left _ @ id_right h).
    - intros x y z f g. apply path_forall. intro h.
      exact (hom_profunctor_comp_law (fst g) (fst f) h (snd f) (snd g)).
  Defined. (* data: its value is computed with *)

  Example hom_profunctor_fmor {a a' b b' : C} (f : hom a' a) (g : hom b b') (h : hom a b)
    : @fmor _ _ hom_profunctor (a, b) (a', b') (f, g) h = cat_comp f (cat_comp h g)
    := idpath.

  (** Fixing the second variable gives the representable presheaf. *)
  Lemma hom_profunctor_fix_snd (a : C)
    : functor_fix_snd hom_profunctor a = yoneda_obj C a.
  Proof.
    path_functor_refl. apply path_forall. intro h. exact (ap _ (id_right h)).
  Qed.

End HomProfunctor.

(** * 2. Restriction along functors *)

(** [P(G, F) : C' ⇸ D'], the profunctor [(d, c) ↦ P(G d, F c)]. *)
Definition profunctor_restrict `{Funext} {C C' D D' : PreCategory} (P : Profunctor C D)
  (G : Functor D' D) (F : Functor C' C) : Profunctor C' D'
  := functor_compose (functor_product (functor_opp G) F) P.

Example profunctor_restrict_fobj `{Funext} {C C' D D' : PreCategory} (P : Profunctor C D)
  (G : Functor D' D) (F : Functor C' C) (d : D') (c : C')
  : profunctor_restrict P G F (d, c) = P (G d, F c) := idpath.

Lemma profunctor_restrict_id `{Funext} {C D : PreCategory} (P : Profunctor C D)
  : profunctor_restrict P (functor_identity D) (functor_identity C) = P.
Proof. path_functor_refl. reflexivity. Qed.

Lemma profunctor_restrict_compose `{Funext} {C C' C'' D D' D'' : PreCategory}
  (P : Profunctor C D) (G : Functor D' D) (F : Functor C' C)
  (G' : Functor D'' D') (F' : Functor C'' C')
  : profunctor_restrict (profunctor_restrict P G F) G' F'
    = profunctor_restrict P (functor_compose G' G) (functor_compose F' F).
Proof. path_functor_refl. reflexivity. Qed.

(** * 3. Representable and corepresentable profunctors *)

Section Representable.

  Context `{Funext} {C D : PreCategory} (F : Functor C D).

  (** [D(1, F) : C ⇸ D], [(d, c) ↦ hom d (F c)]. *)
  Definition representable : Profunctor C D
    := profunctor_restrict (hom_profunctor D) (functor_identity D) F.

  Example representable_fmor {d d' : D} {c c' : C} (f : hom d' d) (g : hom c c')
    (h : hom d (F c))
    : @fmor _ _ representable (d, c) (d', c') (f, g) h = cat_comp f (cat_comp h (fmor F g))
    := idpath.

  (** [D(F, 1) : D ⇸ C], [(c, d) ↦ hom (F c) d]. *)
  Definition corepresentable : Profunctor D C
    := profunctor_restrict (hom_profunctor D) F (functor_identity D).

  Example corepresentable_fmor {c c' : C} {d d' : D} (f : hom c' c) (g : hom d d')
    (h : hom (F c) d)
    : @fmor _ _ corepresentable (c, d) (c', d') (f, g) h = cat_comp (fmor F f) (cat_comp h g)
    := idpath.

End Representable.

(** The identity functor represents the hom profunctor, on both sides. *)
Lemma representable_identity `{Funext} (C : PreCategory)
  : representable (functor_identity C) = hom_profunctor C.
Proof. exact (profunctor_restrict_id (hom_profunctor C)). Qed.

Lemma corepresentable_identity `{Funext} (C : PreCategory)
  : corepresentable (functor_identity C) = hom_profunctor C.
Proof. exact (profunctor_restrict_id (hom_profunctor C)). Qed.

(** * 4. Morphisms induced by natural transformations *)

Section Induced.

  Context `{Funext} {C D : PreCategory} {F G : Functor C D} (s : NatTrans F G).

  Local Lemma representable_natural_law {a b : D} {c c' : C} (f : hom a b) (h : hom b (F c))
    (g : hom c c')
    : cat_comp (cat_comp f (cat_comp h (fmor F g))) (s c')
      = cat_comp f (cat_comp (cat_comp h (s c)) (fmor G g)).
  Proof.
    refine ((assoc _ _ _)^ @ ap (cat_comp f) _).
    exact ((assoc _ _ _)^ @ ap (cat_comp h) (nt_natural s g) @ assoc _ _ _).
  Qed.

  Local Lemma corepresentable_natural_law {c c' : C} {d d' : D} (f : hom c' c) (h : hom (G c) d)
    (g : hom d d')
    : cat_comp (s c') (cat_comp (fmor G f) (cat_comp h g))
      = cat_comp (fmor F f) (cat_comp (cat_comp (s c) h) g).
  Proof.
    refine (assoc _ _ _ @ ap (fun k => cat_comp k (cat_comp h g)) (nt_natural s f)^ @ _).
    exact ((assoc _ _ _)^ @ ap (cat_comp (fmor F f)) (assoc _ _ _)).
  Qed.

  (** [D(1, F) ⇒ D(1, G)], postcomposition with [s]. *)
  Definition representable_nattrans : NatTrans (representable F) (representable G).
  Proof.
    snapply Build_NatTrans.
    - intros x h. exact (cat_comp h (s (snd x))).
    - intros x y f. apply path_forall. intro h.
      exact (representable_natural_law (fst f) h (snd f)).
  Defined. (* data: its value is computed with *)

  Example representable_nattrans_component {d : D} {c : C} (h : hom d (F c))
    : representable_nattrans (d, c) h = cat_comp h (s c) := idpath.

  (** [D(G, 1) ⇒ D(F, 1)], precomposition with [s]. *)
  Definition corepresentable_nattrans : NatTrans (corepresentable G) (corepresentable F).
  Proof.
    snapply Build_NatTrans.
    - intros x h. exact (cat_comp (s (fst x)) h).
    - intros x y f. apply path_forall. intro h.
      exact (corepresentable_natural_law (fst f) h (snd f)).
  Defined. (* data: its value is computed with *)

  Example corepresentable_nattrans_component {c : C} {d : D} (h : hom (G c) d)
    : corepresentable_nattrans (c, d) h = cat_comp (s c) h := idpath.

End Induced.
