(** Adjunctions between functor precategories, pointwise: an adjunction
    [F ⊣ G] with [F : C → D] gives, for every precategory [E],
    postcomposition with [F] left adjoint to postcomposition with [G],
    from [[E, C]] to [[E, D]], and precomposition with [G] left adjoint
    to precomposition with [F], from [[C, E]] to [[D, E]]. The units and
    counits are those of [F ⊣ G] at each object, and the triangle
    identities hold componentwise.

    Re-proved from Coq-HoTT Categories.Adjoint.Pointwise ([unit_l],
    [counit_l], [pointwise_l], [unit_r], [counit_r], [pointwise_r]);
    Jason Gross. Coq-HoTT builds the units from [pointwise] functors
    and transports along the paths [identity_of] and [composition_of];
    here the components are written directly, over
    [FunctorPointwise.functor_postcompose] and [functor_precompose],
    so the triangle identities are those of [F ⊣ G] at a component.

    Contents:
    1. Postcomposition
    2. Precomposition

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Adjoint.Pointwise; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 179 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPointwise Adjunction.

(** * 1. Postcomposition *)

Section Postcompose.

  Context `{Funext} {C D : PreCategory} {F : Functor C D} {G : Functor D C}
    (A : Adjunction F G) (E : PreCategory).

  Definition adjunction_postcompose_unit
    : NatTrans (functor_identity (functor_precategory E C))
        (functor_compose (functor_postcompose E F) (functor_postcompose E G)).
  Proof.
    snapply Build_NatTrans.
    - intro H'. snapply Build_NatTrans.
      + intro e. exact (adj_unit A (H' e)).
      + intros e e' f. exact (nt_natural (adj_unit A) (fmor H' f)).
    - intros H1 H2 V. apply path_nattrans. intro e. exact (nt_natural (adj_unit A) (V e)).
  Defined. (* data: the triangles compute with its components *)

  Definition adjunction_postcompose_counit
    : NatTrans (functor_compose (functor_postcompose E G) (functor_postcompose E F))
        (functor_identity (functor_precategory E D)).
  Proof.
    snapply Build_NatTrans.
    - intro K. snapply Build_NatTrans.
      + intro e. exact (adj_counit A (K e)).
      + intros e e' f. exact (nt_natural (adj_counit A) (fmor K f)).
    - intros K1 K2 V. apply path_nattrans. intro e. exact (nt_natural (adj_counit A) (V e)).
  Defined. (* data: the triangles compute with its components *)

  (** [F ∘ - ⊣ G ∘ -] on functors out of [E]. *)
  Definition adjunction_postcompose
    : Adjunction (functor_postcompose E F) (functor_postcompose E G).
  Proof.
    snapply (Build_Adjunction _ _ _ _ adjunction_postcompose_unit adjunction_postcompose_counit).
    - intro H'. apply path_nattrans. intro e. exact (adj_triangle_l A (H' e)).
    - intro K. apply path_nattrans. intro e. exact (adj_triangle_r A (K e)).
  Defined. (* data: its value is computed with *)

  Example adjunction_postcompose_unit_component (H' : Functor E C) (e : E)
    : adj_unit adjunction_postcompose H' e = adj_unit A (H' e) := idpath.

End Postcompose.

(** * 2. Precomposition *)

Section Precompose.

  Context `{Funext} {C D : PreCategory} {F : Functor C D} {G : Functor D C}
    (A : Adjunction F G) (E : PreCategory).

  Definition adjunction_precompose_unit
    : NatTrans (functor_identity (functor_precategory C E))
        (functor_compose (functor_precompose E G) (functor_precompose E F)).
  Proof.
    snapply Build_NatTrans.
    - intro H'. snapply Build_NatTrans.
      + intro c. exact (fmor H' (adj_unit A c)).
      + intros c c' f; cbn.
        refine ((fmor_comp H' _ _)^ @ _ @ fmor_comp H' _ _). apply (ap (fmor H')).
        exact (nt_natural (adj_unit A) f).
    - intros H1 H2 V. apply path_nattrans. intro c. exact (nt_natural V (adj_unit A c))^.
  Defined. (* data: the triangles compute with its components *)

  Definition adjunction_precompose_counit
    : NatTrans (functor_compose (functor_precompose E F) (functor_precompose E G))
        (functor_identity (functor_precategory D E)).
  Proof.
    snapply Build_NatTrans.
    - intro K. snapply Build_NatTrans.
      + intro d. exact (fmor K (adj_counit A d)).
      + intros d d' g; cbn.
        refine ((fmor_comp K _ _)^ @ _ @ fmor_comp K _ _). apply (ap (fmor K)).
        exact (nt_natural (adj_counit A) g).
    - intros K1 K2 V. apply path_nattrans. intro d. exact (nt_natural V (adj_counit A d))^.
  Defined. (* data: the triangles compute with its components *)

  (** [- ∘ G ⊣ - ∘ F] on functors into [E]. *)
  Definition adjunction_precompose
    : Adjunction (functor_precompose E G) (functor_precompose E F).
  Proof.
    snapply (Build_Adjunction _ _ _ _ adjunction_precompose_unit adjunction_precompose_counit).
    - intro H'. apply path_nattrans. intro d; cbn.
      refine ((fmor_comp H' _ _)^ @ ap (fmor H') (adj_triangle_r A d) @ fmor_id H' _).
    - intro K. apply path_nattrans. intro c; cbn.
      refine ((fmor_comp K _ _)^ @ ap (fmor K) (adj_triangle_l A c) @ fmor_id K _).
  Defined. (* data: its value is computed with *)

  Example adjunction_precompose_counit_component (K : Functor D E) (d : D)
    : adj_counit adjunction_precompose K d = fmor K (adj_counit A d) := idpath.

End Precompose.
