(** Pseudo cwf-transformations, the 2-cells between pseudo
    cwf-morphisms. For pseudo cwf-morphisms [F, G : M -> N], a pseudo
    cwf-transformation is a natural transformation [φ : F ⇒ G] with, for
    each type [A] over [Γ], a type isomorphism [ψ_A : FA ≅ GA[φ_Γ]] over
    [FΓ], such that [φ_{Γ.A} = ρ^G⁻¹ ∘ φ_Γ⁺ ∘ ψ_A ∘ ρ^F]. The coherence
    law fixes [ψ] from [φ]: [ψ_A] is the restriction along [φ_Γ⁺] of
    [ρ^F⁻¹ · φ_{Γ.A} · ρ^G] ([CwFTySubst]), so two transformations with
    the same [φ] are equal. A natural isomorphism [φ] gives a pseudo
    cwf-transformation with that [ψ], whose inverse is
    [φ_Γ⁺ · ρ^G⁻¹ · φ_{Γ.A}⁻¹ · ρ^F]; the identity is one. Over a base
    type [o] preserved by both, a 2-cell of cwfs with a base type is a
    transformation whose [ψ_o] carries the one preservation isomorphism
    to the other; the identity 2-cell meets it.

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3: Definition 3.4 (page 7), with the
    remark after it that "[ψ] is uniquely determined from [φ]", and
    Definition 3.9 (page 11), the 2-cells of [CwF^o], those with
    [ψ_{o} = α_G⁻¹ ∘ α_F]. Here the composites are written in
    diagrammatic order, as [cat_comp] is, and the base type is preserved
    as in [CwFPseudoPreserves], by [σo ≅ o'[!F⁻¹]] over [F1] rather than
    the paper's [α_F : F(o)[!F] ≅ o'] over [1]. This corrects
    Clairambault and Dybjer's earlier definition (arXiv 1112.3456v1,
    Definition 9, page 9), whose [ψ] is not tied to [φ] (the same,
    Appendix B, page 33).

    Contents:
    1. Pseudo cwf-transformations
    2. [ψ] is fixed by [φ]
    3. Natural isomorphisms and the identity
    4. The condition at the base type, met by the identity

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPseudoMor
  CwFPseudoPreserves.

(** * 1. Pseudo cwf-transformations *)

Section Trans.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P Q : PseudoCwFData M N).

  Local Notation TyIso Γ := (Iso (C := ty_precategory N Γ)).

  (** [ψ_A : FA ≅ GA[φ_Γ]] over [FΓ]. *)
  Definition TransPsi (φ : NatTrans (pm_fun P) (pm_fun Q)) : Type
    := forall (Γ : C) (A : cwf_ty M Γ),
       TyIso (pm_fun P Γ) (pm_ty P A) (ty_subst (cwf_ty N) (φ Γ) (pm_ty Q A)).

  (** [φ_{Γ.A} = ρ^F · ψ_A · φ_Γ⁺ · ρ^G⁻¹], in diagrammatic order. *)
  Definition TransCoh (φ : NatTrans (pm_fun P) (pm_fun Q)) (ψ : TransPsi φ) : Type
    := forall (Γ : C) (A : cwf_ty M Γ),
       φ (cwf_ext M Γ A)
       = cat_comp (cat_comp (cat_comp (iso_mor (pm_rho P Γ A)) (iso_mor (ψ Γ A)).1)
                    (cwf_weaken N (φ Γ) (pm_ty Q A)))
           (pm_rho_inv Q Γ A).

  Record PseudoCwFTrans := {
    pt_phi : NatTrans (pm_fun P) (pm_fun Q) ;
    pt_psi : TransPsi pt_phi ;
    pt_coh : TransCoh pt_phi pt_psi }.

  Definition issig_pseudo_trans
    : {φ : NatTrans (pm_fun P) (pm_fun Q) & {ψ : TransPsi φ & TransCoh φ ψ}} <~> PseudoCwFTrans
    := ltac:(issig).

  Global Instance ishprop_trans_coh (φ : NatTrans (pm_fun P) (pm_fun Q)) (ψ : TransPsi φ)
    : IsHProp (TransCoh φ ψ).
  Proof. unfold TransCoh. exact _. Qed.

  (** * 2. [ψ] is fixed by [φ] *)

  (** [ρ^F⁻¹ · φ_{Γ.A} · ρ^G], over [p · φ_Γ]. *)
  Definition nat_ext_over (φ : NatTrans (pm_fun P) (pm_fun Q)) (Γ : C) (A : cwf_ty M Γ)
    : ExtOver N (cat_comp (cwf_p N _ (pm_ty P A)) (φ Γ)) (pm_ty Q A).
  Proof.
    refine (cat_comp (cat_comp (pm_rho_inv P Γ A) (φ (cwf_ext M Γ A))) (iso_mor (pm_rho Q Γ A)); _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (pm_rho_p Q Γ A) @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (nt_natural φ (cwf_p M Γ A))^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (pm_rho_inv_p P Γ A)).
  Defined. (* data: its morphism is computed with *)

  Example nat_ext_over_mor (φ : NatTrans (pm_fun P) (pm_fun Q)) (Γ : C) (A : cwf_ty M Γ)
    : (nat_ext_over φ Γ A).1
      = cat_comp (cat_comp (pm_rho_inv P Γ A) (φ (cwf_ext M Γ A))) (iso_mor (pm_rho Q Γ A))
    := idpath.

  (** The [ψ_A] of [φ]: the restriction of [ρ^F⁻¹ · φ_{Γ.A} · ρ^G] along [φ_Γ⁺]. *)
  Definition psi_of_nat (φ : NatTrans (pm_fun P) (pm_fun Q)) (Γ : C) (A : cwf_ty M Γ)
    : ty_hom N (pm_fun P Γ) (pm_ty P A) (ty_subst (cwf_ty N) (φ Γ) (pm_ty Q A))
    := ext_over_restrict N (φ Γ) (pm_ty Q A) (nat_ext_over φ Γ A).

  Example psi_of_nat_def (φ : NatTrans (pm_fun P) (pm_fun Q)) (Γ : C) (A : cwf_ty M Γ)
    : psi_of_nat φ Γ A = ext_over_restrict N (φ Γ) (pm_ty Q A) (nat_ext_over φ Γ A)
    := idpath.

  (** [ψ_A · φ_Γ⁺ = ρ^F⁻¹ · φ_{Γ.A} · ρ^G]. *)
  Lemma psi_of_nat_weaken (φ : NatTrans (pm_fun P) (pm_fun Q)) (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (psi_of_nat φ Γ A).1 (cwf_weaken N (φ Γ) (pm_ty Q A))
      = cat_comp (cat_comp (pm_rho_inv P Γ A) (φ (cwf_ext M Γ A))) (iso_mor (pm_rho Q Γ A)).
  Proof. exact (ext_over_restrict_weaken N (φ Γ) (pm_ty Q A) _). Qed.

  (** [ρ^F · ψ_A · φ_Γ⁺ · ρ^G⁻¹ = φ_{Γ.A}] for the [ψ] of [φ]. *)
  Lemma psi_of_nat_coh (φ : NatTrans (pm_fun P) (pm_fun Q)) (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (cat_comp (cat_comp (iso_mor (pm_rho P Γ A)) (psi_of_nat φ Γ A).1)
                 (cwf_weaken N (φ Γ) (pm_ty Q A)))
        (pm_rho_inv Q Γ A)
      = φ (cwf_ext M Γ A).
  Proof.
    rewrite (assoc' (iso_mor (pm_rho P Γ A))), psi_of_nat_weaken.
    rewrite !assoc'.
    rewrite (iso_sect (iso_is_iso (pm_rho Q Γ A))), id_right.
    rewrite !assoc.
    unfold pm_rho_inv. rewrite (iso_sect (iso_is_iso (pm_rho P Γ A))). exact (id_left _).
  Qed.

  (** Under the coherence law, [ψ] is the [ψ] of [φ]. *)
  Lemma trans_coh_psi (φ : NatTrans (pm_fun P) (pm_fun Q)) (ψ : TransPsi φ) (c : TransCoh φ ψ)
    (Γ : C) (A : cwf_ty M Γ)
    : iso_mor (ψ Γ A) = psi_of_nat φ Γ A.
  Proof.
    apply ext_over_restrict_unique. cbn.
    rewrite (c Γ A). unfold pm_rho_inv.
    rewrite !assoc'.
    rewrite (iso_retr (iso_is_iso (pm_rho Q Γ A))), id_right.
    rewrite !assoc.
    rewrite (iso_retr (iso_is_iso (pm_rho P Γ A))), id_left. reflexivity.
  Qed.

  Lemma pt_psi_of_nat (t : PseudoCwFTrans) (Γ : C) (A : cwf_ty M Γ)
    : iso_mor (pt_psi t Γ A) = psi_of_nat (pt_phi t) Γ A.
  Proof. exact (trans_coh_psi _ _ (pt_coh t) Γ A). Qed.

  (** Two pseudo cwf-transformations with the same [φ] are equal. *)
  Lemma path_pseudo_trans (s t : PseudoCwFTrans) : pt_phi s = pt_phi t -> s = t.
  Proof.
    destruct s as [φ ψ c], t as [φ' ψ' c']. cbn. intro e. destruct e.
    assert (ep : ψ = ψ').
    { apply path_forall. intro Γ. apply path_forall. intro A. apply path_iso.
      exact (trans_coh_psi φ ψ c Γ A @ (trans_coh_psi φ ψ' c' Γ A)^). }
    destruct ep. apply ap. apply path_ishprop.
  Qed.

  Global Instance ishset_pseudo_trans : IsHSet PseudoCwFTrans.
  Proof. exact (istrunc_equiv_istrunc _ issig_pseudo_trans). Qed.

  (** * 3. Natural isomorphisms and the identity *)

  Section NatIso.

    Context (φ : NatTrans (pm_fun P) (pm_fun Q)) (hφ : forall Γ : C, IsIso (φ Γ)).

    Local Notation φinv Γ := (iso_inv (hφ Γ)).

    (** [φ_{Γ.A}⁻¹ · Fp = Gp · φ_Γ⁻¹]. *)
    Lemma nat_inv_p (Γ : C) (A : cwf_ty M Γ)
      : cat_comp (φinv (cwf_ext M Γ A)) (fmor (pm_fun P) (cwf_p M Γ A))
        = cat_comp (fmor (pm_fun Q) (cwf_p M Γ A)) (φinv Γ).
    Proof.
      refine ((id_right _)^ @ _).
      rewrite <- (iso_sect (hφ Γ)).
      rewrite !assoc.
      rewrite <- (assoc (φinv (cwf_ext M Γ A))), (nt_natural φ (cwf_p M Γ A)).
      rewrite !assoc. rewrite (iso_retr (hφ (cwf_ext M Γ A))), id_left. reflexivity.
    Qed.

    (** [φ_Γ⁺ · ρ^G⁻¹ · φ_{Γ.A}⁻¹ · ρ^F], over [FΓ]. *)
    Definition psi_inv (Γ : C) (A : cwf_ty M Γ)
      : ty_hom N (pm_fun P Γ) (ty_subst (cwf_ty N) (φ Γ) (pm_ty Q A)) (pm_ty P A).
    Proof.
      refine (cat_comp (cat_comp (cat_comp (cwf_weaken N (φ Γ) (pm_ty Q A)) (pm_rho_inv Q Γ A))
                          (φinv (cwf_ext M Γ A)))
                (iso_mor (pm_rho P Γ A)); _).
      rewrite !assoc'. rewrite (pm_rho_p P Γ A), nat_inv_p.
      rewrite !assoc. unfold pm_rho_inv. rewrite <- (assoc _ (iso_inv _)), (pm_rho_inv_p Q Γ A).
      rewrite (cwf_p_weaken N (φ Γ) (pm_ty Q A)), assoc', (iso_sect (hφ Γ)). exact (id_right _).
    Defined. (* data: its morphism is computed with *)

    Example psi_inv_mor (Γ : C) (A : cwf_ty M Γ)
      : (psi_inv Γ A).1
        = cat_comp (cat_comp (cat_comp (cwf_weaken N (φ Γ) (pm_ty Q A)) (pm_rho_inv Q Γ A))
                     (φinv (cwf_ext M Γ A)))
            (iso_mor (pm_rho P Γ A))
      := idpath.

    Definition psi_of_natiso (Γ : C) (A : cwf_ty M Γ)
      : TyIso (pm_fun P Γ) (pm_ty P A) (ty_subst (cwf_ty N) (φ Γ) (pm_ty Q A)).
    Proof.
      refine (Build_Iso (ty_precategory N _) _ _ (psi_of_nat φ Γ A)
                (Build_IsIso (ty_precategory N _) _ _ _ (psi_inv Γ A) _ _)).
      - apply path_ext_over.
        change (cat_comp (psi_of_nat φ Γ A).1
                  (cat_comp (cat_comp (cat_comp (cwf_weaken N (φ Γ) (pm_ty Q A)) (pm_rho_inv Q Γ A))
                     (φinv (cwf_ext M Γ A))) (iso_mor (pm_rho P Γ A)))
                = cat_id _).
        rewrite !assoc. rewrite psi_of_nat_weaken. unfold pm_rho_inv.
        rewrite <- (assoc _ (iso_mor (pm_rho Q Γ A))), (iso_sect (iso_is_iso (pm_rho Q Γ A))),
          id_right.
        rewrite <- (assoc _ (φ _)), (iso_sect (hφ _)), id_right.
        exact (iso_retr (iso_is_iso (pm_rho P Γ A))).
      - apply path_ext_over.
        change (cat_comp (cat_comp (cat_comp (cat_comp (cwf_weaken N (φ Γ) (pm_ty Q A))
                                                (pm_rho_inv Q Γ A))
                                     (φinv (cwf_ext M Γ A))) (iso_mor (pm_rho P Γ A)))
                  (psi_of_nat φ Γ A).1
                = cat_id _).
        apply (weaken_cancel N (φ Γ) (pm_ty Q A)).
        + rewrite assoc', (psi_of_nat φ Γ A).2, id_left. exact (psi_inv Γ A).2.
        + rewrite assoc', psi_of_nat_weaken, id_left.
          unfold pm_rho_inv. rewrite !assoc'.
          rewrite (assoc (iso_mor (pm_rho P Γ A))), (iso_sect (iso_is_iso (pm_rho P Γ A))), id_left.
          rewrite (assoc (φinv _)), (iso_retr (hφ _)), id_left.
          rewrite (iso_retr (iso_is_iso (pm_rho Q Γ A))). exact (id_right _).
    Defined. (* data: its morphism is [psi_of_nat] *)

    Example psi_of_natiso_mor (Γ : C) (A : cwf_ty M Γ)
      : iso_mor (psi_of_natiso Γ A) = psi_of_nat φ Γ A
      := idpath.

    (** A natural isomorphism is a pseudo cwf-transformation. *)
    Definition pseudo_trans_of_natiso : PseudoCwFTrans
      := {| pt_phi := φ ; pt_psi := psi_of_natiso ;
            pt_coh := fun Γ A => (psi_of_nat_coh φ Γ A)^ |}.

    Example pseudo_trans_of_natiso_phi : pt_phi pseudo_trans_of_natiso = φ := idpath.

  End NatIso.

End Trans.

Arguments pt_phi {_ C D M N P Q} t : rename.
Arguments pt_psi {_ C D M N P Q} t Γ A : rename.
Arguments pt_coh {_ C D M N P Q} t Γ A : rename.

(** The identity 2-cell. *)
Definition pseudo_trans_id `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D}
  (P : PseudoCwFData M N) : PseudoCwFTrans P P
  := pseudo_trans_of_natiso P P (nattrans_id (pm_fun P)) (fun Γ => iso_is_iso (iso_id _)).

Example pseudo_trans_id_phi `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D}
  (P : PseudoCwFData M N) (Γ : C)
  : pt_phi (pseudo_trans_id P) Γ = cat_id (pm_fun P Γ)
  := idpath.

(** * 4. The condition at the base type, met by the identity *)

Section Base.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q : PseudoCwFData M N}
    (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N)).

  (** [!F⁻¹ = φ_1 · !G⁻¹]: both are maps into the terminal context. *)
  Definition bang_inv_nat (φ : NatTrans (pm_fun P) (pm_fun Q))
    : pm_bang_inv P = cat_comp (φ (cwf_empty M)) (pm_bang_inv Q)
    := cwf_bang_unique N _ @ (cwf_bang_unique N _)^.

  (** [o'[!F⁻¹] = o'[!G⁻¹][φ_1]]. *)
  Definition base_subst_path (φ : NatTrans (pm_fun P) (pm_fun Q))
    : ty_subst (cwf_ty N) (pm_bang_inv P) ob'
      = ty_subst (cwf_ty N) (φ (cwf_empty M)) (ty_subst (cwf_ty N) (pm_bang_inv Q) ob')
    := ap (fun w => ty_subst (cwf_ty N) w ob') (bang_inv_nat φ)
       @ ty_subst_comp (cwf_ty N) (φ (cwf_empty M)) (pm_bang_inv Q) ob'.

  (** A 2-cell of cwfs with a base type: [ψ_o · β^G[φ_1] = β^F], with the
      preservation isomorphisms [β^F : σo ≅ o'[!F⁻¹]] and [β^G]. *)
  Definition PseudoTransBase (hP : PseudoPreservesBase P ob ob') (hQ : PseudoPreservesBase Q ob ob')
    (t : PseudoCwFTrans P Q) : Type
    := ty_comp N _ (iso_mor (pt_psi t (cwf_empty M) ob))
         (ty_subst_hom N (pt_phi t (cwf_empty M)) (iso_mor hQ))
       = ty_comp N _ (iso_mor hP)
           (iso_mor (idtoiso (C := ty_precategory N _) (base_subst_path (pt_phi t)))).

  Example pseudo_trans_base_def (hP : PseudoPreservesBase P ob ob')
    (hQ : PseudoPreservesBase Q ob ob') (t : PseudoCwFTrans P Q)
    : PseudoTransBase hP hQ t
      = (ty_comp N _ (iso_mor (pt_psi t (cwf_empty M) ob))
           (ty_subst_hom N (pt_phi t (cwf_empty M)) (iso_mor hQ))
         = ty_comp N _ (iso_mor hP)
             (iso_mor (idtoiso (C := ty_precategory N _) (base_subst_path (pt_phi t)))))
    := idpath.

  Global Instance ishprop_pseudo_trans_base (hP : PseudoPreservesBase P ob ob')
    (hQ : PseudoPreservesBase Q ob ob') (t : PseudoCwFTrans P Q)
    : IsHProp (PseudoTransBase hP hQ t).
  Proof. unfold PseudoTransBase. exact _. Qed.

End Base.

Section BaseId.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N)).

  (** A path [X = X[id]] of types, followed by [id⁺], is the identity of [Γ · X]. *)
  Lemma tymor_weaken_id {Γ : D} (X : cwf_ty N Γ) (e : X = ty_subst (cwf_ty N) (cat_id Γ) X)
    : cat_comp (iso_mor (idtoiso (C := ty_precategory N Γ) e)).1 (cwf_weaken N (cat_id Γ) X)
      = cat_id _.
  Proof.
    apply (path_cwf_ext N).
    - rewrite assoc', (cwf_p_weaken N), assoc, (iso_mor (idtoiso (C := ty_precategory N Γ) e)).2,
        id_right, id_left.
      reflexivity.
    - rewrite (cwf_ext_tm_weaken_comp N).
      generalize dependent (ty_subst (cwf_ty N) (cat_id Γ) X). intros Y e. destruct e. reflexivity.
  Qed.

  (** The identity 2-cell is one of cwfs with a base type. *)
  Lemma pseudo_trans_id_base (hP : PseudoPreservesBase P ob ob')
    : PseudoTransBase ob ob' hP hP (pseudo_trans_id P).
  Proof.
    unfold PseudoTransBase. set (t := pseudo_trans_id P). apply path_ext_over.
    apply (weaken_cancel N (pt_phi t (cwf_empty M)) (ty_subst (cwf_ty N) (pm_bang_inv P) ob')).
    - exact ((ty_comp N _ _ _).2 @ ((ty_comp N _ _ _).2)^).
    - change (cat_comp (cat_comp (iso_mor (pt_psi t (cwf_empty M) ob)).1
                         (ty_subst_hom N (pt_phi t (cwf_empty M)) (iso_mor hP)).1)
                (cwf_weaken N (pt_phi t (cwf_empty M)) (ty_subst (cwf_ty N) (pm_bang_inv P) ob'))
              = cat_comp (cat_comp (iso_mor hP).1
                            (iso_mor (idtoiso (C := ty_precategory N _)
                                        (base_subst_path ob' (pt_phi t)))).1)
                  (cwf_weaken N (pt_phi t (cwf_empty M))
                     (ty_subst (cwf_ty N) (pm_bang_inv P) ob'))).
      rewrite !assoc'. rewrite (ty_subst_hom_weaken N).
      rewrite tymor_weaken_id, id_right.
      rewrite assoc.
      change (iso_mor (pt_psi t (cwf_empty M) ob)).1
        with (psi_of_nat P P (nattrans_id (pm_fun P)) (cwf_empty M) ob).1.
      rewrite psi_of_nat_weaken.
      change (pt_phi t (cwf_ext M (cwf_empty M) ob))
        with (cat_id (pm_fun P (cwf_ext M (cwf_empty M) ob))).
      rewrite id_right. unfold pm_rho_inv. rewrite (iso_retr (iso_is_iso (pm_rho P _ ob))).
      exact (id_left _).
  Qed.

End BaseId.
