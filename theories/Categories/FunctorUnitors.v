(** The unitors and associator of functor composition: the natural
    transformations with identity components between [1 ; F] or
    [F ; 1] and [F], and between [F ; (G ; K)] and [(F ; G) ; K], with
    the unitors as isomorphisms of the functor precategory; whiskering
    an isomorphism on the right; and the morphism of a concatenation of
    paths in any precategory. Composition is diagrammatic.

    Re-proved from Coq-HoTT
    Categories.NaturalTransformation.Composition.Laws
    ([associator_1], [left_identity_natural_transformation_1],
    [left_identity_natural_transformation_2],
    [right_identity_natural_transformation_1],
    [right_identity_natural_transformation_2]) and
    Categories.NaturalTransformation.Isomorphisms ([iso_whisker_l]); Jason
    Gross. Read diagrammatically, Coq-HoTT's left identity
    transformations, between [1 ∘ F] and [F], are [nattrans_id_right]
    and its inverse, and its right identity ones [nattrans_id_left] and
    its inverse; its [iso_whisker_l], the isomorphism [K ∘ s] for [s]
    an isomorphism and [K] a functor, is [iso_post_whisker], [s ; K]
    here. Coq-HoTT's [iso_whisker_r], whiskering by a functor applied
    first, is not stated here.

    Contents:
    1. Morphisms of concatenated paths
    2. The unitors and associator
    3. The unitors as isomorphisms; whiskering an isomorphism

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.NaturalTransformation.Composition.Laws (`associator_1`,
    the `left_identity_natural_transformation`s and
    `right_identity_natural_transformation`s),
    NaturalTransformation.Isomorphisms (`iso_whisker_l`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 347 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory Iso.

(** * 1. Morphisms of concatenated paths *)

(** A morphism of a concatenation of paths is the composite of their
    morphisms. *)
Lemma idtomor_pp {C : PreCategory} {a b c : C} (p : a = b) (q : b = c)
  : idtomor (p @ q) = cat_comp (idtomor p) (idtomor q).
Proof. destruct p, q. exact (id_left _)^. Qed.

(** * 2. The unitors and associator *)

Section Unitors.

  Context {C D : PreCategory}.

  (** Each has identity components. *)
  Definition nattrans_id_left (F : Functor C D)
    : NatTrans (functor_compose (functor_identity C) F) F.
  Proof.
    srapply (Build_NatTrans _ _ (functor_compose (functor_identity C) F) F (fun a => cat_id (F a))).
    intros a b f. exact (id_right _ @ (id_left _)^).
  Defined. (* data: its value is computed with *)

  Definition nattrans_id_left_inv (F : Functor C D)
    : NatTrans F (functor_compose (functor_identity C) F).
  Proof.
    srapply (Build_NatTrans _ _ F (functor_compose (functor_identity C) F) (fun a => cat_id (F a))).
    intros a b f. exact (id_right _ @ (id_left _)^).
  Defined. (* data: its value is computed with *)

  Definition nattrans_id_right (F : Functor C D)
    : NatTrans (functor_compose F (functor_identity D)) F.
  Proof.
    srapply (Build_NatTrans _ _ (functor_compose F (functor_identity D)) F (fun a => cat_id (F a))).
    intros a b f. exact (id_right _ @ (id_left _)^).
  Defined. (* data: its value is computed with *)

  Definition nattrans_id_right_inv (F : Functor C D)
    : NatTrans F (functor_compose F (functor_identity D)).
  Proof.
    srapply (Build_NatTrans _ _ F (functor_compose F (functor_identity D)) (fun a => cat_id (F a))).
    intros a b f. exact (id_right _ @ (id_left _)^).
  Defined. (* data: its value is computed with *)

  Example nattrans_id_left_component (F : Functor C D) (a : C)
    : nattrans_id_left F a = cat_id (F a) := idpath.

  Example nattrans_id_right_inv_component (F : Functor C D) (a : C)
    : nattrans_id_right_inv F a = cat_id (F a) := idpath.

End Unitors.

Definition nattrans_assoc {B C D E : PreCategory} (F : Functor B C) (G : Functor C D)
  (K : Functor D E)
  : NatTrans (functor_compose F (functor_compose G K)) (functor_compose (functor_compose F G) K).
Proof.
  srapply (Build_NatTrans _ _ (functor_compose F (functor_compose G K)) (functor_compose (functor_compose F G) K) (fun a => cat_id (K (G (F a))))).
  intros a b f. exact (id_right _ @ (id_left _)^).
Defined. (* data: its value is computed with *)

Definition nattrans_assoc_inv {B C D E : PreCategory} (F : Functor B C) (G : Functor C D)
  (K : Functor D E)
  : NatTrans (functor_compose (functor_compose F G) K) (functor_compose F (functor_compose G K)).
Proof.
  srapply (Build_NatTrans _ _ (functor_compose (functor_compose F G) K) (functor_compose F (functor_compose G K)) (fun a => cat_id (K (G (F a))))).
  intros a b f. exact (id_right _ @ (id_left _)^).
Defined. (* data: its value is computed with *)

Example nattrans_assoc_component {B C D E : PreCategory} (F : Functor B C) (G : Functor C D)
  (K : Functor D E) (a : B)
  : nattrans_assoc F G K a = cat_id (K (G (F a))) := idpath.

(** * 3. The unitors as isomorphisms; whiskering an isomorphism *)

Section UnitorIsos.

  Context `{Funext} {C D : PreCategory}.

  Local Notation FC := (functor_precategory C D).

  Definition iso_id_left (F : Functor C D)
    : @Iso FC (functor_compose (functor_identity C) F) F.
  Proof.
    snapply (Build_Iso FC _ _ (nattrans_id_left F)).
    snapply (Build_IsIso FC _ _ _ (nattrans_id_left_inv F));
      apply path_nattrans; intro a; exact (id_left _).
  Defined. (* data: its value is computed with *)

  Definition iso_id_right (F : Functor C D)
    : @Iso FC (functor_compose F (functor_identity D)) F.
  Proof.
    snapply (Build_Iso FC _ _ (nattrans_id_right F)).
    snapply (Build_IsIso FC _ _ _ (nattrans_id_right_inv F));
      apply path_nattrans; intro a; exact (id_left _).
  Defined. (* data: its value is computed with *)

  Example iso_id_left_inv (F : Functor C D)
    : iso_inv (iso_is_iso (iso_id_left F)) = nattrans_id_left_inv F := idpath.

  (** Whiskering an isomorphism on the right. *)
  Definition iso_post_whisker {E : PreCategory} {F G : Functor C D} (s : @Iso FC F G)
    (K : Functor D E)
    : @Iso (functor_precategory C E) (functor_compose F K) (functor_compose G K).
  Proof.
    snapply (Build_Iso (functor_precategory C E) _ _ (post_whisker (iso_mor s) K)).
    snapply (Build_IsIso (functor_precategory C E) _ _ _ (post_whisker (iso_inv (iso_is_iso s)) K));
      apply path_nattrans; intro a; cbn;
      refine ((fmor_comp K _ _)^ @ _ @ fmor_id K _).
    - exact (ap (fun t => fmor K (nt_component t a)) (iso_sect (iso_is_iso s))).
    - exact (ap (fun t => fmor K (nt_component t a)) (iso_retr (iso_is_iso s))).
  Defined. (* data: its value is computed with *)

  Example iso_post_whisker_mor {E : PreCategory} {F G : Functor C D} (s : @Iso FC F G)
    (K : Functor D E)
    : iso_mor (iso_post_whisker s K) = post_whisker (iso_mor s) K := idpath.

End UnitorIsos.
