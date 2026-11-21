(** Conjugate transformations. For adjunctions [F ⊣ G] and [F' ⊣ G']
    between the same precategories, a transformation [G ⇒ G'] has a
    conjugate [F' ⇒ F], and conversely; these are the mates of
    [AdjunctionMate] along identity functors, with the same components,
    and are inverse. The conjugate of the identity is the identity, and
    conjugation reverses composition.

    Re-proved from Coq-HoTT Categories.Adjoint.Functorial.Parts
    ([left_morphism_of_nondep], [right_morphism_of_nondep]) and
    Categories.Adjoint.Functorial.Laws ([left_identity_of_nondep],
    [left_composition_of_nondep] and their [right_] forms); Jason
    Gross. Coq-HoTT's [left_identity_of], the identity law along
    identity functors, is [conjugate_left_id] up to conversion and is
    not stated apart; the composition laws are instances of
    [AdjunctionMate.mate_left_paste_component] by conversion. That
    conjugation is an equivalence ([equiv_conjugate]) is added.

    Contents:
    1. Transformations as squares along identities
    2. Conjugates and their equivalence
    3. Identity and composition

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Adjoint.Functorial.Parts,
    Functorial.Laws (the `_nondep` forms, `left_identity_of`,
    `right_identity_of`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 319
    upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction
  AdjunctionMate.

(** * 1. Transformations as squares along identities *)

(** A transformation between functors read as a square along identities,
    and back; the components are the same. *)
Local Definition square_of_r {C D : PreCategory} {G G' : Functor D C} (T : NatTrans G G')
  : NatTrans (functor_compose G (functor_identity C)) (functor_compose (functor_identity D) G')
  := Build_NatTrans _ _ (functor_compose G (functor_identity C))
       (functor_compose (functor_identity D) G') T (@nt_natural _ _ _ _ T).

Local Definition square_of_l {C D : PreCategory} {F' F : Functor C D} (U : NatTrans F' F)
  : NatTrans (functor_compose (functor_identity C) F') (functor_compose F (functor_identity D))
  := Build_NatTrans _ _ (functor_compose (functor_identity C) F')
       (functor_compose F (functor_identity D)) U (@nt_natural _ _ _ _ U).

Local Definition unsquare_r {C D : PreCategory} {G G' : Functor D C}
  (T : NatTrans (functor_compose G (functor_identity C)) (functor_compose (functor_identity D) G'))
  : NatTrans G G'
  := Build_NatTrans _ _ G G' T (@nt_natural _ _ _ _ T).

Local Definition unsquare_l {C D : PreCategory} {F' F : Functor C D}
  (U : NatTrans (functor_compose (functor_identity C) F') (functor_compose F (functor_identity D)))
  : NatTrans F' F
  := Build_NatTrans _ _ F' F U (@nt_natural _ _ _ _ U).

(** * 2. Conjugates and their equivalence *)

Section Conjugate.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
    {F' : Functor C D} {G' : Functor D C} (A' : Adjunction F' G').

  (** [T : G ⇒ G'] gives [F' ⇒ F], the left mate along identities. *)
  Definition conjugate_left (T : NatTrans G G') : NatTrans F' F
    := unsquare_l (mate_left (functor_identity C) (functor_identity D) A A' (square_of_r T)).

  (** [U : F' ⇒ F] gives [G ⇒ G'], the right mate along identities. *)
  Definition conjugate_right (U : NatTrans F' F) : NatTrans G G'
    := unsquare_r (mate_right (functor_identity C) (functor_identity D) A A' (square_of_l U)).

  Example conjugate_left_component (T : NatTrans G G') (c : C)
    : conjugate_left T c = adj_left A' (cat_comp (adj_unit A c) (T (F c))) := idpath.

  Context `{Funext}.

  Lemma conjugate_right_left (T : NatTrans G G') : conjugate_right (conjugate_left T) = T.
  Proof.
    apply path_nattrans. intro d.
    exact (ap (fun V => nt_component V d)
             (mate_right_left (functor_identity C) (functor_identity D) A A' (square_of_r T))).
  Qed.

  Lemma conjugate_left_right (U : NatTrans F' F) : conjugate_left (conjugate_right U) = U.
  Proof.
    apply path_nattrans. intro c.
    exact (ap (fun V => nt_component V c)
             (mate_left_right (functor_identity C) (functor_identity D) A A' (square_of_l U))).
  Qed.

  Definition equiv_conjugate : NatTrans G G' <~> NatTrans F' F
    := equiv_adjointify conjugate_left conjugate_right conjugate_left_right conjugate_right_left.

End Conjugate.

(** * 3. Identity and composition *)

Section ConjugateLaws.

  Context `{Funext} {C D : PreCategory}.

  Lemma conjugate_left_id {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
    : conjugate_left A A (nattrans_id G) = nattrans_id F.
  Proof.
    apply path_nattrans. intro c; cbn.
    rewrite id_right. exact (adj_triangle_l A c).
  Qed.

  Lemma conjugate_right_id {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
    : conjugate_right A A (nattrans_id F) = nattrans_id G.
  Proof.
    apply path_nattrans. intro d; cbn.
    rewrite id_left. exact (adj_triangle_r A d).
  Qed.

  Context {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
    {F' : Functor C D} {G' : Functor D C} (A' : Adjunction F' G')
    {F'' : Functor C D} {G'' : Functor D C} (A'' : Adjunction F'' G'').

  (** Conjugation reverses composition. *)
  Lemma conjugate_left_comp (T : NatTrans G G') (T' : NatTrans G' G'')
    : conjugate_left A A'' (nattrans_comp T T')
      = nattrans_comp (conjugate_left A' A'' T') (conjugate_left A A' T).
  Proof.
    apply path_nattrans. intro c.
    exact (mate_left_paste_component A A' A'' (square_of_r T) (square_of_r T') c).
  Qed.

End ConjugateLaws.

Lemma conjugate_right_comp `{Funext} {C D : PreCategory} {F : Functor C D} {G : Functor D C}
  (A : Adjunction F G) {F' : Functor C D} {G' : Functor D C} (A' : Adjunction F' G')
  {F'' : Functor C D} {G'' : Functor D C} (A'' : Adjunction F'' G'')
  (U : NatTrans F F') (U' : NatTrans F' F'')
  : conjugate_right A'' A (nattrans_comp U U')
    = nattrans_comp (conjugate_right A'' A' U') (conjugate_right A' A U).
Proof.
  refine (ap _ (ap011 nattrans_comp (conjugate_left_right A' A U)
                  (conjugate_left_right A'' A' U'))^ @ _).
  rewrite <- (conjugate_left_comp A'' A' A). exact (conjugate_right_left _ _ _).
Qed.
