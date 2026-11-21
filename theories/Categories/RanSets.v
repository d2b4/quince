(** The pointwise right Kan extension of a set-valued functor. Under
    Funext, for [P : C₁ -> C₂] and [F : C₁ -> Set], the value of the
    extension at [x] is the limit of [F] over the comma category
    [x ↓ P]: families [σ c f : F c] indexed by [f : x -> P c],
    compatible in that [F g (σ c f) = σ c' (f · P g)] for
    [g : c -> c']. A morphism [h : x -> x'] acts by precomposition, and
    evaluation at the identity of [P c] is the counit. Every
    [s : G P => F] factors through it by [y ↦ (c, f) ↦ s_c (G f y)],
    and uniquely, so this is a right Kan extension.

    Translated from UniMath CategoryTheory.RightKanExtension
    ([RightKanExtension_from_limits]; Benedikt Ahrens, Ralph Matthes,
    Anders Mörtberg) into the Coq-HoTT foundation; reproved for sets
    with the limit written out as compatible families, not taken from
    a general limit construction. Upstream's lemma builds the
    coreflection of every functor and assembles them into a right
    adjoint to precomposition; here the coreflection of one functor,
    which [global_ran_adjunction] in KanExtension assembles.

    Contents:
    1. The extension at an object, and its functoriality
    2. The counit
    3. The universal property

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.RightKanExtension;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 226 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Coreflection KanExtension.

Section RanSets.

  Context `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (F : Functor C1 hset_precategory).

  (** * 1. The extension at an object, and its functoriality *)

  Definition ran_compatible {x : C2} (s : forall (c : C1) (f : hom x (P c)), F c) : Type
    := forall (c c' : C1) (g : hom c c') (f : hom x (P c)),
       fmor F g (s c f) = s c' (cat_comp f (fmor P g)).

  Definition ran_ob (x : C2) : HSet
    := Build_HSet {s : forall (c : C1) (f : hom x (P c)), F c & ran_compatible s}.

  Lemma path_ran_ob {x : C2} (s t : ran_ob x) : (forall c f, s.1 c f = t.1 c f) -> s = t.
  Proof.
    intro e. apply path_sigma_hprop. apply path_forall. intro c. apply path_forall. exact (e c).
  Qed.

  Definition ran_fmor {x x' : C2} (h : hom x x') (s : ran_ob x) : ran_ob x'
    := (fun c f => s.1 c (cat_comp h f);
        fun c c' g f => s.2 c c' g (cat_comp h f) @ ap (s.1 c') (assoc' _ _ _)).

  Example ran_fmor_unfold {x x' : C2} (h : hom x x') (s : ran_ob x) (c : C1) (f : hom x' (P c))
    : (ran_fmor h s).1 c f = s.1 c (cat_comp h f) := idpath.

  Definition ran_sets_functor : Functor C2 hset_precategory.
  Proof.
    snapply (Build_Functor C2 hset_precategory ran_ob (fun x x' h => ran_fmor h)).
    - intro x. apply path_forall. intro s. apply path_ran_ob. intros c f.
      exact (ap (s.1 c) (id_left f)).
    - intros x x' x'' h h'. apply path_forall. intro s. apply path_ran_ob. intros c f.
      exact (ap (s.1 c) (assoc' h h' f)).
  Defined. (* data: its value is computed with *)

  (** * 2. The counit *)

  Definition ran_sets_counit : NatTrans (functor_compose P ran_sets_functor) F.
  Proof.
    snapply (Build_NatTrans C1 hset_precategory (functor_compose P ran_sets_functor) F
               (fun c (s : ran_ob (P c)) => s.1 c (@cat_id C2 _ (cat_idm C2) (P c)))).
    intros c c' g. apply path_forall. intro s.
    exact (ap (s.1 c') (id_right _ @ (id_left _)^) @ (s.2 c c' g (cat_id _))^).
  Defined. (* data: its value is computed with *)

  Example ran_sets_counit_component (c : C1) (s : ran_ob (P c))
    : ran_sets_counit c s = s.1 c (cat_id (P c)) := idpath.

  (** * 3. The universal property *)

  Section Factor.

    Context {G : Functor C2 hset_precategory} (s : NatTrans (functor_compose P G) F).

    Definition ran_sets_factor_ob (x : C2) (y : G x) : ran_ob x
      := (fun c f => s c (fmor G f y);
          fun c c' g f => (ap10 (nt_natural s g) (fmor G f y))^
                          @ ap (s c') (ap10 (fmor_comp G f (fmor P g)) y)^).

    Definition ran_sets_factor : NatTrans G ran_sets_functor.
    Proof.
      snapply (Build_NatTrans C2 hset_precategory G ran_sets_functor ran_sets_factor_ob).
      intros x x' h. apply path_forall. intro y. apply path_ran_ob. intros c f.
      exact (ap (s c) (ap10 (fmor_comp G h f) y)^).
    Defined. (* data: its value is computed with *)

    Lemma ran_sets_factor_beta
      : cat_comp (A := functor_precategory C1 hset_precategory)
          (fmor (precompose P hset_precategory) ran_sets_factor) ran_sets_counit = s.
    Proof.
      apply path_nattrans. intro c. apply path_forall. intro y.
      exact (ap (s c) (ap10 (fmor_id G (P c)) y)).
    Qed.

    Lemma ran_sets_factor_unique (t : NatTrans G ran_sets_functor)
      (e : cat_comp (A := functor_precategory C1 hset_precategory)
             (fmor (precompose P hset_precategory) t) ran_sets_counit = s)
      : t = ran_sets_factor.
    Proof.
      apply path_nattrans. intro x. apply path_forall. intro y. apply path_ran_ob. intros c f.
      refine (ap ((t x y).1 c) (id_right f)^ @ _).
      refine (ap (fun r : ran_ob (P c) => r.1 c (cat_id (P c))) (ap10 (nt_natural t f) y)^ @ _).
      exact (ap10 (ap (fun n : NatTrans (functor_compose P G) F => nt_component n c) e)
               (fmor G f y)).
    Qed.

  End Factor.

  Definition ran_sets : RightKan P hset_precategory F.
  Proof.
    snrefine (Build_Coreflection (precompose P hset_precategory) F ran_sets_functor ran_sets_counit _).
    intros G s. snrefine (Build_Contr _ (ran_sets_factor s; ran_sets_factor_beta s) _).
    intros [t e]. apply path_sigma_hprop. exact (ran_sets_factor_unique s t e)^.
  Defined. (* data: its value is computed with *)

  Example ran_sets_functor_ob (x : C2)
    : ran_functor P hset_precategory ran_sets x = ran_ob x := idpath.

End RanSets.
