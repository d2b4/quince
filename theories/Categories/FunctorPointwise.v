(** Functor precategories are functorial in both arguments: for
    [F : C' → C] and [G : D → D'], the pointwise functor
    [[C, D] → [C', D']] sending [H] to [F ; H ; G], with its special
    cases precomposition and postcomposition, and the natural
    transformations between pointwise functors induced by natural
    transformations of [F] and of [G]. The pointwise functor of
    identities is the identity, and pointwise functors compose.

    Re-proved from Coq-HoTT Categories.Functor.Pointwise.Core
    ([pointwise], [pointwise_whiskerL], [pointwise_whiskerR]),
    Categories.Functor.Pointwise.Properties ([identity_of],
    [composition_of]) and Categories.NaturalTransformation.Pointwise
    ([pointwise_l], [pointwise_r]); Jason Gross. Composition is
    diagrammatic; Coq-HoTT's [whiskerL] and [whiskerR] are
    [functor_postcompose] and [functor_precompose]. The laws are proved
    by [FunctorPath.path_functor] with the object paths themselves
    built by it, so their [idtomor] components are known.

    Contents:
    1. Pre- and postcomposition
    2. The pointwise functor
    3. Natural transformations between pointwise functors
    4. Identity and composition

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Functor.Pointwise.Core,
    Pointwise.Properties, NaturalTransformation.Pointwise; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 258 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPath.

(** * 1. Pre- and postcomposition *)

Section Compose.

  Context `{Funext}.

  (** [H ↦ F ; H], precomposition with [F : C' → C]. *)
  Definition functor_precompose {C' C : PreCategory} (D : PreCategory) (F : Functor C' C)
    : Functor (functor_precategory C D) (functor_precategory C' D).
  Proof.
    snapply (Build_Functor (functor_precategory C D) (functor_precategory C' D)
               (functor_compose F) (fun H K T => pre_whisker F T)).
    - intro H'. apply path_nattrans. intro a. reflexivity.
    - intros H1 H2 H3 T U. apply path_nattrans. intro a. reflexivity.
  Defined. (* data: its value is computed with *)

  (** [H ↦ H ; G], postcomposition with [G : D → D']. *)
  Definition functor_postcompose (C : PreCategory) {D D' : PreCategory} (G : Functor D D')
    : Functor (functor_precategory C D) (functor_precategory C D').
  Proof.
    snapply (Build_Functor (functor_precategory C D) (functor_precategory C D')
               (fun H => functor_compose H G) (fun H K T => post_whisker T G)).
    - intro H'. apply path_nattrans. intro a. exact (fmor_id G _).
    - intros H1 H2 H3 T U. apply path_nattrans. intro a. exact (fmor_comp G _ _).
  Defined. (* data: its value is computed with *)

  Example functor_precompose_fobj {C' C D : PreCategory} (F : Functor C' C)
    (H' : Functor C D) (a : C')
    : functor_precompose D F H' a = H' (F a) := idpath.

End Compose.

(** * 2. The pointwise functor *)

Section Pointwise.

  Context `{Funext} {C C' D D' : PreCategory}.

  (** [H ↦ F ; H ; G]. *)
  Definition functor_pointwise (F : Functor C' C) (G : Functor D D')
    : Functor (functor_precategory C D) (functor_precategory C' D')
    := functor_compose (functor_precompose D F) (functor_postcompose C' G).

  Example functor_pointwise_fobj (F : Functor C' C) (G : Functor D D')
    (H' : Functor C D) (a : C')
    : functor_pointwise F G H' a = G (H' (F a)) := idpath.

(** * 3. Natural transformations between pointwise functors *)

  (** [T : F ⇒ F'] gives [F ; - ; G ⇒ F' ; - ; G]. *)
  Definition nattrans_pointwise_l {F F' : Functor C' C} (T : NatTrans F F')
    (G : Functor D D')
    : NatTrans (functor_pointwise F G) (functor_pointwise F' G).
  Proof.
    snapply Build_NatTrans.
    - intro K. snapply Build_NatTrans.
      + intro a. exact (fmor G (fmor K (T a))).
      + intros a b f; cbn.
        refine ((fmor_comp G _ _)^ @ _ @ fmor_comp G _ _). apply (ap (fmor G)).
        refine ((fmor_comp K _ _)^ @ _ @ fmor_comp K _ _). apply (ap (fmor K)).
        exact (nt_natural T f).
    - intros K K' U. apply path_nattrans. intro a; cbn.
      refine ((fmor_comp G _ _)^ @ _ @ fmor_comp G _ _). apply (ap (fmor G)).
      exact (nt_natural U (T a))^.
  Defined. (* data: its value is computed with *)

  (** [U : G ⇒ G'] gives [F ; - ; G ⇒ F ; - ; G']. *)
  Definition nattrans_pointwise_r (F : Functor C' C) {G G' : Functor D D'}
    (U : NatTrans G G')
    : NatTrans (functor_pointwise F G) (functor_pointwise F G').
  Proof.
    snapply Build_NatTrans.
    - intro K. snapply Build_NatTrans.
      + intro a. exact (U (K (F a))).
      + intros a b f. exact (nt_natural U (fmor K (fmor F f))).
    - intros K K' V. apply path_nattrans. intro a. exact (nt_natural U (V (F a))).
  Defined. (* data: its value is computed with *)

  Example nattrans_pointwise_r_component (F : Functor C' C) {G G' : Functor D D'}
    (U : NatTrans G G') (K : Functor C D) (a : C')
    : nattrans_pointwise_r F U K a = U (K (F a)) := idpath.

End Pointwise.

(** * 4. Identity and composition *)

Section Laws.

  Context `{Funext}.

  Lemma functor_pointwise_id (C D : PreCategory)
    : functor_pointwise (functor_identity C) (functor_identity D)
      = functor_identity (functor_precategory C D).
  Proof.
    path_functor_by (fun K => path_functor
      (functor_pointwise (functor_identity C) (functor_identity D) K) K
      (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^)).
    intros K K' T. apply path_nattrans. intro a. cbn.
    rewrite !idtomor_path_functor. exact (id_right _ @ (id_left _)^).
  Qed.

  Lemma functor_pointwise_compose {C C' C'' D D' D'' : PreCategory}
    (F : Functor C' C) (F' : Functor C'' C') (G : Functor D D') (G' : Functor D' D'')
    : functor_pointwise (functor_compose F' F) (functor_compose G G')
      = functor_compose (functor_pointwise F G) (functor_pointwise F' G').
  Proof.
    path_functor_by (fun K => path_functor
      (functor_pointwise (functor_compose F' F) (functor_compose G G') K)
      (functor_compose (functor_pointwise F G) (functor_pointwise F' G') K)
      (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^)).
    intros K K' T. apply path_nattrans. intro a. cbn.
    rewrite !idtomor_path_functor. exact (id_right _ @ (id_left _)^).
  Qed.

End Laws.
