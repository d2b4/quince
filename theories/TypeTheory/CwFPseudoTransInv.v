(** Inverses of pseudo cwf-transformations. A natural transformation
    whose components are isomorphisms has an inverse
    ([nattrans_inv]), and a pseudo cwf-transformation [(φ, ψ) : F ⇒ G]
    whose [φ] is such a natural isomorphism has the inverse
    [pseudo_trans_inv : G ⇒ F], the pseudo cwf-transformation of
    [φ⁻¹] ([CwFPseudoTrans.pseudo_trans_of_natiso]). The two composites
    are the identities ([pseudo_trans_inv_l], [pseudo_trans_inv_r]),
    since [ψ] is fixed by [φ]. Over a base type, a 2-cell [r] is one of
    cwfs with a base type when [t] and [r · t] are
    ([pseudo_trans_base_cancel]); so the inverse of a 2-cell of cwfs
    with a base type is one ([pseudo_trans_inv_base]).

    Original, on Castellan, Clairambault and Dybjer, "Undecidability of
    equality in the free locally cartesian closed category (extended
    version)", Logical Methods in Computer Science 13(4), 2017, arXiv
    1504.03995v3, Definition 3.4 (page 7) and Definition 3.9 (page 11),
    as [CwFPseudoTrans] reads them; a step towards the 2-cell half of
    Theorem 10 of arXiv 1904.00827v2 (page 43), whose 2-cell between
    two pseudo morphisms from the term model is [t_Q⁻¹ · t_Q'].

    Contents:
    1. Inverse natural transformations
    2. The inverse of a pseudo cwf-transformation
    3. The base condition

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFTySubstLaws CwFPseudoMor
  CwFPseudoPreserves CwFPseudoTrans CwFPseudoTransComp CwFTyPaths.

(** * 1. Inverse natural transformations *)

Section NatInv.

  Context {C D : PreCategory} {F G : Functor C D} (φ : NatTrans F G)
    (h : forall a : C, IsIso (φ a)).

  (** [φ⁻¹], with components [φ_a⁻¹]. *)
  Definition nattrans_inv : NatTrans G F.
  Proof.
    srapply (Build_NatTrans C D G F (fun a => iso_inv (h a))).
    intros a b f.
    refine ((id_left _)^ @ _). rewrite <- (iso_retr (h a)). rewrite !assoc'. apply ap.
    rewrite assoc, <- (nt_natural φ f), assoc', (iso_sect (h b)). exact (id_right _).
  Defined. (* data: its value is computed with *)

  Example nattrans_inv_component (a : C) : nattrans_inv a = iso_inv (h a) := idpath.

  (** The components of [φ⁻¹] are isomorphisms, with inverses [φ_a]. *)
  Definition nattrans_inv_isiso (a : C) : IsIso (nattrans_inv a)
    := Build_IsIso D _ _ (nattrans_inv a) (φ a) (iso_retr (h a)) (iso_sect (h a)).

  Example nattrans_inv_isiso_inv (a : C) : iso_inv (nattrans_inv_isiso a) = φ a := idpath.

End NatInv.

(** * 2. The inverse of a pseudo cwf-transformation *)

Section Inv.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q : PseudoCwFData M N}
    (t : PseudoCwFTrans P Q) (h : forall Γ : C, IsIso (pt_phi t Γ)).

  (** The pseudo cwf-transformation of [φ⁻¹]. *)
  Definition pseudo_trans_inv : PseudoCwFTrans Q P
    := pseudo_trans_of_natiso Q P (nattrans_inv (pt_phi t) h) (nattrans_inv_isiso (pt_phi t) h).

  Example pseudo_trans_inv_phi (Γ : C) : pt_phi pseudo_trans_inv Γ = iso_inv (h Γ) := idpath.

  Lemma pseudo_trans_inv_l : pseudo_trans_comp t pseudo_trans_inv = pseudo_trans_id P.
  Proof. apply path_pseudo_trans, path_nattrans. intro Γ. exact (iso_sect (h Γ)). Qed.

  Lemma pseudo_trans_inv_r : pseudo_trans_comp pseudo_trans_inv t = pseudo_trans_id Q.
  Proof. apply path_pseudo_trans, path_nattrans. intro Γ. exact (iso_retr (h Γ)). Qed.

End Inv.

(** * 3. The base condition *)

Section InvBase.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q R : PseudoCwFData M N}
    (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N))
    (hP : PseudoPreservesBase P ob ob') (hQ : PseudoPreservesBase Q ob ob')
    (hR : PseudoPreservesBase R ob ob').

  (** [f · e = g · e'] gives [f = g · e''], for paths [e], [e'], [e''] of types. *)
  Lemma ty_comp_tymor_cancel {Γ : D} {A B B' E : cwf_ty N Γ} (f : ty_hom N Γ A B)
    (g : ty_hom N Γ A E) (X : B = B') (Y : E = B') (Z : E = B)
    : ty_comp N Γ f (iso_mor (idtoiso (C := ty_precategory N Γ) X))
      = ty_comp N Γ g (iso_mor (idtoiso (C := ty_precategory N Γ) Y))
      -> f = ty_comp N Γ g (iso_mor (idtoiso (C := ty_precategory N Γ) Z)).
  Proof.
    intro e. destruct X. rewrite tymor_1_r in e. rewrite e. apply ap. apply tymor_hset.
  Qed.

  (** If [t] and [r · t] are 2-cells of cwfs with a base type, so is [r]. *)
  Lemma pseudo_trans_base_cancel (r : PseudoCwFTrans P Q) (t : PseudoCwFTrans Q R)
    (bt : PseudoTransBase ob ob' hQ hR t)
    (brt : PseudoTransBase ob ob' hP hR (pseudo_trans_comp r t))
    : PseudoTransBase ob ob' hP hQ r.
  Proof.
    unfold PseudoTransBase in *. cbn [pt_psi pt_phi pseudo_trans_comp] in brt.
    rewrite ty_subst_hom_cat_comp in brt. unfold pseudo_trans_comp_psi in brt.
    change (iso_mor (iso_comp ?a ?b)) with (ty_comp N _ (iso_mor a) (iso_mor b)) in brt.
    rewrite !ty_assoc, tymor_pp_l, concat_Vp, tymor_1_l in brt.
    rewrite <- (ty_assoc N _ (ty_subst_hom N (pt_phi r (cwf_empty M))
                               (ty_subst_hom N (pt_phi t (cwf_empty M)) (iso_mor hR))) _) in brt.
    change (iso_mor (functor_on_iso (ty_subst_functor N (pt_phi r (cwf_empty M)))
                       (pt_psi t (cwf_empty M) ob)))
      with (ty_subst_hom N (pt_phi r (cwf_empty M)) (iso_mor (pt_psi t (cwf_empty M) ob))) in brt.
    rewrite <- ty_subst_hom_comp, bt, ty_subst_hom_comp, ty_assoc in brt.
    rewrite <- (ty_assoc N (iso_mor (pt_psi r (cwf_empty M) ob))) in brt.
    rewrite ty_subst_hom_tymor, tymor_pp in brt.
    exact (ty_comp_tymor_cancel _ _ _ _ _ brt).
  Qed.

End InvBase.

Section InvBaseInv.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q : PseudoCwFData M N}
    (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N))
    (hP : PseudoPreservesBase P ob ob') (hQ : PseudoPreservesBase Q ob ob').

  (** The inverse of a 2-cell of cwfs with a base type is one. *)
  Theorem pseudo_trans_inv_base (t : PseudoCwFTrans P Q) (h : forall Γ : C, IsIso (pt_phi t Γ))
    (bt : PseudoTransBase ob ob' hP hQ t)
    : PseudoTransBase ob ob' hQ hP (pseudo_trans_inv t h).
  Proof.
    apply (pseudo_trans_base_cancel ob ob' hQ hP hQ _ t bt).
    rewrite pseudo_trans_inv_r. exact (pseudo_trans_id_base Q ob ob' hQ).
  Qed.

End InvBaseInv.
