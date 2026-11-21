(** The hom-set form of an adjunction: equivalences
    [hom (F c) d ≃ hom c (G d)] natural in [c] and [d]. An adjunction
    gives one, one gives an adjunction (unit the image of the identity,
    counit the preimage of the identity), and under Funext the two forms
    are equivalent.

    Re-proved from Coq-HoTT Categories.Adjoint.Hom ([AdjunctionHom]) and
    Categories.Adjoint.HomCoercions ([adjunction_naturality],
    [adjunction_unit__of__adjunction_hom],
    [adjunction_hom__of__adjunction_unit],
    [equiv_hom_set_adjunction]); Jason Gross. Naturality is stated
    elementwise, for [f : c' → c], [g : F c → d] and [h : d → d'], where
    Coq-HoTT asks for a natural isomorphism of hom functors into sets;
    Coq-HoTT goes from the hom-set form through the unit and its
    universal property, here straight to the unit-counit form of
    [Adjunction.Adjunction], whose [adj_hom_equiv] gives the converse.
    Coq-HoTT's [equiv_hom_set_adjunction] is that converse for one [c]
    and [d], [hom c (G d) ≃ hom (F c) d] built from a unit with its
    universal property; here it is [adj_hom_equiv] inverted. Coq-HoTT
    gives maps between the two forms but does not prove them inverse;
    [equiv_adjunction_hom] is added here. [adjhom_post] and
    [adjhom_pre] are Coq-HoTT's [adjunction_naturality] and
    [adjunction_naturality'].

    Contents:
    1. The hom-set form
    2. From an adjunction
    3. To an adjunction
    4. The two forms are equivalent

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Adjoint.Hom,
    Adjoint.HomCoercions; commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 319
    upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction
  AdjunctionPath.

(** * 1. The hom-set form *)

Record AdjunctionHom {C D : PreCategory} (F : Functor C D) (G : Functor D C) := {
  adjhom_equiv : forall (c : C) (d : D), hom (F c) d <~> hom c (G d) ;
  adjhom_natural : forall (c' c : C) (d d' : D) (f : hom c' c) (g : hom (F c) d) (h : hom d d'),
    adjhom_equiv c' d' (cat_comp (fmor F f) (cat_comp g h))
    = cat_comp f (cat_comp (adjhom_equiv c d g) (fmor G h)) }.

Arguments adjhom_equiv {C D F G} _ _ _.
Arguments adjhom_natural {C D F G} _ {c' c d d'} f g h.

Section Inverse.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (P : AdjunctionHom F G).

  (** Naturality of the inverse equivalence. *)
  Lemma adjhom_natural_inv {c' c : C} {d d' : D} (f : hom c' c) (g : hom c (G d))
    (h : hom d d')
    : (adjhom_equiv P c' d')^-1 (cat_comp f (cat_comp g (fmor G h)))
      = cat_comp (fmor F f) (cat_comp ((adjhom_equiv P c d)^-1 g) h).
  Proof.
    apply (equiv_inj (adjhom_equiv P c' d')). rewrite eisretr, adjhom_natural, eisretr.
    reflexivity.
  Qed.

  Lemma adjhom_pre {c' c : C} {d : D} (f : hom c' c) (g : hom (F c) d)
    : adjhom_equiv P c' d (cat_comp (fmor F f) g) = cat_comp f (adjhom_equiv P c d g).
  Proof.
    refine (ap (adjhom_equiv P c' d) (ap (cat_comp (fmor F f)) (id_right g))^ @ _).
    rewrite (adjhom_natural P f g (cat_id d)), (fmor_id G), id_right. reflexivity.
  Qed.

  Lemma adjhom_post {c : C} {d d' : D} (g : hom (F c) d) (h : hom d d')
    : adjhom_equiv P c d' (cat_comp g h) = cat_comp (adjhom_equiv P c d g) (fmor G h).
  Proof.
    rewrite <- (id_left (cat_comp g h)), <- (fmor_id F c), (adjhom_natural P (cat_id c) g h).
    exact (id_left _).
  Qed.

  Lemma adjhom_inv_pre {c' c : C} {d : D} (f : hom c' c) (g : hom c (G d))
    : (adjhom_equiv P c' d)^-1 (cat_comp f g) = cat_comp (fmor F f) ((adjhom_equiv P c d)^-1 g).
  Proof.
    apply (equiv_inj (adjhom_equiv P c' d)). rewrite eisretr, adjhom_pre, eisretr.
    reflexivity.
  Qed.

  Lemma adjhom_inv_post {c : C} {d d' : D} (g : hom c (G d)) (h : hom d d')
    : (adjhom_equiv P c d')^-1 (cat_comp g (fmor G h)) = cat_comp ((adjhom_equiv P c d)^-1 g) h.
  Proof.
    apply (equiv_inj (adjhom_equiv P c d')). rewrite eisretr, adjhom_post, eisretr.
    reflexivity.
  Qed.

End Inverse.

(** * 2. From an adjunction *)

Definition adjunction_hom_of_adjunction {C D : PreCategory} {F : Functor C D}
  {G : Functor D C} (A : Adjunction F G) : AdjunctionHom F G.
Proof.
  refine (Build_AdjunctionHom _ _ F G (adj_hom_equiv A) _).
  intros c' c d d' f g h; cbn. unfold adj_right.
  rewrite (fmor_comp G), (fmor_comp G), assoc.
  refine (ap (fun w => cat_comp w _) (nt_natural (adj_unit A) f)^ @ _); cbn.
  rewrite !assoc. reflexivity.
Defined. (* data: its value is computed with *)

Example adjunction_hom_of_adjunction_equiv {C D : PreCategory} {F : Functor C D}
  {G : Functor D C} (A : Adjunction F G) (c : C) (d : D) (g : hom (F c) d)
  : adjhom_equiv (adjunction_hom_of_adjunction A) c d g = cat_comp (adj_unit A c) (fmor G g)
  := idpath.

(** * 3. To an adjunction *)

Section ToAdjunction.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (P : AdjunctionHom F G).

  Local Notation phi := (adjhom_equiv P).

  Definition adjunction_of_adjunction_hom : Adjunction F G.
  Proof.
    snapply Build_Adjunction.
    - snapply Build_NatTrans.
      + intro c. exact (phi c (F c) (cat_id (F c))).
      + intros c c' f; cbn.
        rewrite <- (adjhom_pre P), <- (adjhom_post P), id_right, id_left. reflexivity.
    - snapply Build_NatTrans.
      + intro d. exact ((phi (G d) d)^-1 (cat_id (G d))).
      + intros d d' h; cbn.
        rewrite <- (adjhom_inv_pre P), <- (adjhom_inv_post P), id_right, id_left. reflexivity.
    - intro c; cbn. rewrite <- (adjhom_inv_pre P), id_right. exact (eissect _ _).
    - intro d; cbn. rewrite <- (adjhom_post P), id_left. exact (eisretr _ _).
  Defined. (* data: its value is computed with *)

  Example adjunction_of_adjunction_hom_unit (c : C)
    : adj_unit adjunction_of_adjunction_hom c = phi c (F c) (cat_id (F c)) := idpath.

End ToAdjunction.

(** * 4. The two forms are equivalent *)

Section Equivalence.

  Context `{Funext} {C D : PreCategory} {F : Functor C D} {G : Functor D C}.

  Lemma path_adjunction_hom (P P' : AdjunctionHom F G)
    : (forall c d g, adjhom_equiv P c d g = adjhom_equiv P' c d g) -> P = P'.
  Proof.
    intro e. destruct P as [phi nat], P' as [phi' nat']; cbn in *.
    assert (q : phi = phi').
    { apply path_forall; intro c; apply path_forall; intro d. apply path_equiv.
      apply path_forall; intro g. exact (e c d g). }
    destruct q. destruct (path_ishprop nat nat'). reflexivity.
  Qed.

  Theorem equiv_adjunction_hom : Adjunction F G <~> AdjunctionHom F G.
  Proof.
    snapply (equiv_adjointify adjunction_hom_of_adjunction adjunction_of_adjunction_hom).
    - intro P. apply path_adjunction_hom. intros c d g; cbn. unfold adj_right; cbn.
      exact ((adjhom_post P _ _)^ @ ap _ (id_left g)).
    - intro A. apply path_adjunction; intro; cbn; unfold adj_right, adj_left.
      + rewrite (fmor_id G). exact (id_right _).
      + rewrite (fmor_id F). exact (id_left _).
  Defined. (* data: its value is computed with *)

End Equivalence.
