(** Coreflections along a functor, the dual of reflections. A
    coreflection of [d] along [F : C -> D] is an object [c] with
    [ε : F c -> d] through which every [f : F c' -> d] factors as
    [F g · ε] for a unique [g]; it is a universal arrow from [F] to
    [d]. Two coreflections of [d] have isomorphic objects. The counit of
    an adjunction [F ⊣ G] is a coreflection of each [d], and conversely
    coreflections of every object assemble into a functor [D -> C]
    right adjoint to [F], with the coreflection arrows as counit.
    A coreflection along [F] is a reflection along the opposite of
    [F], and the lemmas of sections 1 and 2 are those of [Reflection]
    there.

    Translated from UniMath CategoryTheory.Adjunctions.Coreflections
    ([coreflection], [coreflection_arrow], [coreflection_uniqueness_iso],
    [right_adjoint_to_coreflection], [coreflections_to_is_left_adjoint];
    the module names no author) into the Coq-HoTT foundation; the
    universal property as [Contr] of the factorisations.

    Contents:
    1. Coreflections and their factorisations
    2. Uniqueness up to isomorphism
    3. Coreflections and right adjoints

    Layer: Categories.
    Dependencies: Category, Iso, Functor, NaturalTransformation,
    Adjunction, Reflection; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Functor NaturalTransformation Adjunction
  Reflection.

Section Coreflections.

  Context {C D : PreCategory} (F : Functor C D).

  (** * 1. Coreflections and their factorisations *)

  Definition IsCoreflection {d : D} {c : C} (eps : hom (F c) d) : Type
    := forall (c' : C) (f : hom (F c') d), Contr {g : hom c' c & cat_comp (fmor F g) eps = f}.

  Example iscoreflection_opposite {d : D} {c : C} (eps : hom (F c) d)
    : IsCoreflection eps = IsReflection (functor_opp F) (d := d) (c := c) eps := idpath.

  Record Coreflection (d : D) := {
    coref_ob : C ;
    coref_arrow : hom (F coref_ob) d ;
    coref_is : IsCoreflection coref_arrow }.

  Arguments coref_ob {d} _.
  Arguments coref_arrow {d} _.
  Arguments coref_is {d} _.

  Context {d : D} (R : Coreflection d).

  (** A coreflection of [d] along [F] is a reflection of [d] along the
      opposite of [F]; its lemmas are those of [Reflection] there. *)
  Definition coreflection_opposite : Reflection (functor_opp F) d
    := Build_Reflection (functor_opp F) d (coref_ob R) (coref_arrow R) (coref_is R).

  Definition coref_map {c' : C} (f : hom (F c') d) : hom c' (coref_ob R)
    := (@center _ (coref_is R c' f)).1.

  Example coref_map_unfold {c' : C} (f : hom (F c') d)
    : coref_map f = (@center _ (coref_is R c' f)).1 := idpath.

  Example coref_map_opposite {c' : C} (f : hom (F c') d)
    : coref_map f = refl_map coreflection_opposite f := idpath.

  Lemma coref_beta {c' : C} (f : hom (F c') d)
    : cat_comp (fmor F (coref_map f)) (coref_arrow R) = f.
  Proof. exact (refl_beta coreflection_opposite f). Qed.

  Lemma coref_unique {c' : C} (g : hom c' (coref_ob R)) (f : hom (F c') d)
    : cat_comp (fmor F g) (coref_arrow R) = f -> g = coref_map f.
  Proof. exact (refl_unique coreflection_opposite g f). Qed.

  Lemma coref_map_arrow : coref_map (coref_arrow R) = cat_id (coref_ob R).
  Proof. exact (refl_map_arrow coreflection_opposite). Qed.

  Lemma coref_map_natural {c' c'' : C} (g : hom c'' c') (f : hom (F c') d)
    : cat_comp g (coref_map f) = coref_map (cat_comp (fmor F g) f).
  Proof. exact (refl_map_natural coreflection_opposite f g). Qed.

End Coreflections.

Arguments coref_ob {C D F d} _.
Arguments coref_arrow {C D F d} _.
Arguments coref_is {C D F d} _.
Arguments coreflection_opposite {C D F d} R.
Arguments coref_map {C D F d} R {c'} f.
Arguments coref_beta {C D F d} R {c'} f.
Arguments coref_unique {C D F d} R {c'} g f _.
Arguments coref_map_arrow {C D F d} R.
Arguments coref_map_natural {C D F d} R {c' c''} g f.

(** * 2. Uniqueness up to isomorphism *)

Definition iso_coreflection {C D : PreCategory} {F : Functor C D} {d : D}
  (R R' : Coreflection F d) : Iso (coref_ob R) (coref_ob R')
  := iso_of_opposite (iso_reflection (coreflection_opposite R') (coreflection_opposite R)).

Example iso_coreflection_mor {C D : PreCategory} {F : Functor C D} {d : D}
  (R R' : Coreflection F d) : iso_mor (iso_coreflection R R') = coref_map R' (coref_arrow R)
  := idpath.

(** * 3. Coreflections and right adjoints *)

Definition coreflection_of_adjunction {C D : PreCategory} {F : Functor C D} {G : Functor D C}
  (A : Adjunction F G) (d : D) : Coreflection F d
  := Build_Coreflection F d (G d) (adj_counit A d)
       (fun c' f => @contr_map_isequiv _ _ (adj_left A)
                      (isequiv_inverse (adj_hom_equiv A c' d)) f).

Example coreflection_of_adjunction_ob {C D : PreCategory} {F : Functor C D} {G : Functor D C}
  (A : Adjunction F G) (d : D) : coref_ob (coreflection_of_adjunction A d) = G d := idpath.

Section FromCoreflections.

  Context {C D : PreCategory} {F : Functor C D} (R : forall d : D, Coreflection F d).

  Definition coref_fmor {d d' : D} (h : hom d d') : hom (coref_ob (R d)) (coref_ob (R d'))
    := coref_map (R d') (cat_comp (coref_arrow (R d)) h).

  Example coref_fmor_unfold {d d' : D} (h : hom d d')
    : coref_fmor h = coref_map (R d') (cat_comp (coref_arrow (R d)) h) := idpath.

  Definition coreflections_functor : Functor D C.
  Proof.
    snapply (Build_Functor D C (fun d => coref_ob (R d)) (fun d d' h => coref_fmor h)).
    - intro d. exact (ap (coref_map _) (id_right _) @ coref_map_arrow _).
    - intros d d' d'' h h'.
      change (coref_map (R d'') (cat_comp (coref_arrow (R d)) (cat_comp h h'))
              = cat_comp (coref_fmor h) (coref_map (R d'') (cat_comp (coref_arrow (R d')) h'))).
      refine (_ @ (coref_map_natural _ _ _)^). apply ap.
      refine (assoc _ _ _ @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w h') (coref_beta (R d') (cat_comp (coref_arrow (R d)) h))^).
  Defined. (* data: its value is computed with *)

  Definition coreflections_counit
    : NatTrans (functor_compose coreflections_functor F) (functor_identity D)
    := Build_NatTrans D D (functor_compose coreflections_functor F) (functor_identity D)
         (fun d => coref_arrow (R d)) (fun d d' h => coref_beta (R d') _).

  Definition coreflections_unit
    : NatTrans (functor_identity C) (functor_compose F coreflections_functor).
  Proof.
    snapply (Build_NatTrans C C (functor_identity C) (functor_compose F coreflections_functor)
               (fun c => coref_map (R (F c)) (@cat_id D _ (cat_idm D) (F c)))).
    intros c c' g.
    change (cat_comp g (coref_map (R (F c')) (cat_id (F c')))
            = cat_comp (coref_map (R (F c)) (cat_id (F c))) (coref_fmor (fmor F g))).
    refine (coref_map_natural _ _ _ @ _ @ (coref_map_natural _ _ _)^). apply ap.
    refine (id_right _ @ (id_left _)^ @ _ @ assoc' _ _ _).
    exact (ap (fun w => cat_comp w _) (coref_beta (R (F c)) (cat_id (F c)))^).
  Defined. (* data: its value is computed with *)

  Definition coreflections_adjunction : Adjunction F coreflections_functor.
  Proof.
    snapply (Build_Adjunction C D _ _ coreflections_unit coreflections_counit).
    - intro c. exact (coref_beta (R (F c)) _).
    - intro d.
      change (cat_comp (coref_map (R (F (coref_ob (R d)))) (cat_id _)) (coref_fmor (coref_arrow (R d)))
              = cat_id (coref_ob (R d))).
      refine (coref_map_natural _ _ _ @ _ @ coref_map_arrow (R d)). apply ap.
      exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (coref_beta _ _) @ id_left _).
  Defined. (* data: its value is computed with *)

  Example coreflections_adjunction_counit (d : D)
    : adj_counit coreflections_adjunction d = coref_arrow (R d) := idpath.

End FromCoreflections.
