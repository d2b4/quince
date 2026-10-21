(** Reflections along a functor. A reflection of [d] along
    [G : C -> D] is an object [c] with [η : d -> G c] through which
    every [f : d -> G c'] factors as [η · G g] for a unique [g]; it is
    a universal arrow from [d] to [G]. Two reflections of [d] have
    isomorphic objects. The unit of an adjunction [F ⊣ G] is a
    reflection of each [d], and conversely reflections of every object
    assemble into a functor [D -> C] left adjoint to [G], with the
    reflection arrows as unit.

    Translated from UniMath CategoryTheory.Adjunctions.Reflections
    ([reflection], [reflection_arrow], [reflection_uniqueness_iso],
    [left_adjoint_to_reflection], [reflections_to_is_right_adjoint];
    the module names no author) into the Coq-HoTT foundation; the
    universal property as [Contr] of the factorisations.

    Contents:
    1. Reflections and their factorisations
    2. Uniqueness up to isomorphism
    3. Reflections and left adjoints

    Layer: Categories.
    Dependencies: Category, Iso, Functor, NaturalTransformation,
    Adjunction; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Functor NaturalTransformation Adjunction.

Section Reflections.

  Context {C D : PreCategory} (G : Functor C D).

  (** * 1. Reflections and their factorisations *)

  Definition IsReflection {d : D} {c : C} (eta : hom d (G c)) : Type
    := forall (c' : C) (f : hom d (G c')), Contr {g : hom c c' & cat_comp eta (fmor G g) = f}.

  Record Reflection (d : D) := {
    refl_ob : C ;
    refl_arrow : hom d (G refl_ob) ;
    refl_is : IsReflection refl_arrow }.

  Arguments refl_ob {d} _.
  Arguments refl_arrow {d} _.
  Arguments refl_is {d} _.

  Context {d : D} (R : Reflection d).

  Definition refl_map {c' : C} (f : hom d (G c')) : hom (refl_ob R) c'
    := (@center _ (refl_is R c' f)).1.

  Example refl_map_unfold {c' : C} (f : hom d (G c'))
    : refl_map f = (@center _ (refl_is R c' f)).1 := idpath.

  Lemma refl_beta {c' : C} (f : hom d (G c')) : cat_comp (refl_arrow R) (fmor G (refl_map f)) = f.
  Proof. exact (@center _ (refl_is R c' f)).2. Qed.

  Lemma refl_unique {c' : C} (g : hom (refl_ob R) c') (f : hom d (G c'))
    : cat_comp (refl_arrow R) (fmor G g) = f -> g = refl_map f.
  Proof. intro e. exact (ap pr1 (@path_contr _ (refl_is R c' f) (g; e) _)). Qed.

  Lemma refl_map_arrow : refl_map (refl_arrow R) = cat_id (refl_ob R).
  Proof.
    symmetry. apply refl_unique. exact (ap (cat_comp _) (fmor_id G _) @ id_right _).
  Qed.

  Lemma refl_map_natural {c' c'' : C} (f : hom d (G c')) (g : hom c' c'')
    : cat_comp (refl_map f) g = refl_map (cat_comp f (fmor G g)).
  Proof.
    apply refl_unique.
    refine (ap (cat_comp _) (fmor_comp G _ _) @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (refl_beta f)).
  Qed.

End Reflections.

Arguments refl_ob {C D G d} _.
Arguments refl_arrow {C D G d} _.
Arguments refl_is {C D G d} _.
Arguments refl_map {C D G d} R {c'} f.
Arguments refl_beta {C D G d} R {c'} f.
Arguments refl_unique {C D G d} R {c'} g f _.
Arguments refl_map_arrow {C D G d} R.
Arguments refl_map_natural {C D G d} R {c' c''} f g.

(** * 2. Uniqueness up to isomorphism *)

Definition iso_reflection {C D : PreCategory} {G : Functor C D} {d : D} (R R' : Reflection G d)
  : Iso (refl_ob R) (refl_ob R').
Proof.
  refine (Build_Iso C _ _ (refl_map R (refl_arrow R'))
            (Build_IsIso C _ _ _ (refl_map R' (refl_arrow R)) _ _)).
  - exact (refl_map_natural R _ _ @ ap (refl_map R) (refl_beta R' _) @ refl_map_arrow R).
  - exact (refl_map_natural R' _ _ @ ap (refl_map R') (refl_beta R _) @ refl_map_arrow R').
Defined. (* data: its value is computed with *)

Example iso_reflection_mor {C D : PreCategory} {G : Functor C D} {d : D} (R R' : Reflection G d)
  : iso_mor (iso_reflection R R') = refl_map R (refl_arrow R') := idpath.

(** * 3. Reflections and left adjoints *)

Definition reflection_of_adjunction {C D : PreCategory} {F : Functor D C} {G : Functor C D}
  (A : Adjunction F G) (d : D) : Reflection G d
  := Build_Reflection G d (F d) (adj_unit A d)
       (fun c' f => @contr_map_isequiv _ _ (adj_right A) (equiv_isequiv (adj_hom_equiv A d c')) f).

Example reflection_of_adjunction_ob {C D : PreCategory} {F : Functor D C} {G : Functor C D}
  (A : Adjunction F G) (d : D) : refl_ob (reflection_of_adjunction A d) = F d := idpath.

Section FromReflections.

  Context {C D : PreCategory} {G : Functor C D} (R : forall d : D, Reflection G d).

  Definition refl_fmor {d d' : D} (h : hom d d') : hom (refl_ob (R d)) (refl_ob (R d'))
    := refl_map (R d) (cat_comp h (refl_arrow (R d'))).

  Example refl_fmor_unfold {d d' : D} (h : hom d d')
    : refl_fmor h = refl_map (R d) (cat_comp h (refl_arrow (R d'))) := idpath.

  Definition reflections_functor : Functor D C.
  Proof.
    snapply (Build_Functor D C (fun d => refl_ob (R d)) (fun d d' h => refl_fmor h)).
    - intro d. exact (ap (refl_map _) (id_left _) @ refl_map_arrow _).
    - intros d d' d'' h h'.
      change (refl_map (R d) (cat_comp (cat_comp h h') (refl_arrow (R d'')))
              = cat_comp (refl_fmor h) (refl_map (R d') (cat_comp h' (refl_arrow (R d''))))).
      refine (_ @ (refl_map_natural _ _ _)^). apply ap.
      exact (assoc' _ _ _ @ ap (cat_comp h) (refl_beta _ _)^ @ assoc _ _ _).
  Defined. (* data: its value is computed with *)

  Definition reflections_unit
    : NatTrans (functor_identity D) (functor_compose reflections_functor G)
    := Build_NatTrans D D (functor_identity D) (functor_compose reflections_functor G)
         (fun d => refl_arrow (R d)) (fun d d' h => (refl_beta (R d) _)^).

  Definition reflections_counit
    : NatTrans (functor_compose G reflections_functor) (functor_identity C).
  Proof.
    snapply (Build_NatTrans C C (functor_compose G reflections_functor) (functor_identity C)
               (fun c => refl_map (R (G c)) (@cat_id D _ (cat_idm D) (G c)))).
    intros c c' g.
    change (cat_comp (refl_fmor (fmor G g)) (refl_map (R (G c')) (cat_id (G c')))
            = cat_comp (refl_map (R (G c)) (cat_id (G c))) g).
    refine (refl_map_natural _ _ _ @ _ @ (refl_map_natural _ _ _)^). apply ap.
    refine (assoc' _ _ _ @ ap (cat_comp _) (refl_beta _ _) @ _).
    exact (id_right _ @ (id_left _)^).
  Defined. (* data: its value is computed with *)

  Definition reflections_adjunction : Adjunction reflections_functor G.
  Proof.
    snapply (Build_Adjunction D C _ _ reflections_unit reflections_counit).
    - intro d.
      change (cat_comp (refl_fmor (refl_arrow (R d))) (refl_map (R (G (refl_ob (R d)))) (cat_id _))
              = cat_id (refl_ob (R d))).
      refine (refl_map_natural _ _ _ @ _ @ refl_map_arrow (R d)). apply ap.
      exact (assoc' _ _ _ @ ap (cat_comp _) (refl_beta _ _) @ id_right _).
    - intro c. exact (refl_beta (R (G c)) _).
  Defined. (* data: its value is computed with *)

  Example reflections_adjunction_unit (d : D)
    : adj_unit reflections_adjunction d = refl_arrow (R d) := idpath.

End FromReflections.
