(** Composites of pseudo cwf-transformations. For pseudo
    cwf-transformations [(φ, ψ) : F ⇒ G] and [(φ', ψ') : G ⇒ H], the
    composite has [φ · φ'] ([nattrans_comp]) and
    [ψ_A · ψ'_A[φ_Γ] : FA ≅ GA[φ_Γ] ≅ HA[φ'_Γ][φ_Γ] = HA[φ_Γ · φ'_Γ]]
    ([pseudo_trans_comp]); its coherence comes from those of the two,
    since [ψ'[φ] · φ⁺ = φ⁺ · ψ'] and [(φ · φ')⁺] is [φ⁺ · φ'⁺] up to the
    path [HA[φ · φ'] = HA[φ'][φ]]. Composition is unital and associative,
    as [ψ] is fixed by [φ]. Over a base type, the composite of 2-cells
    of cwfs with a base type is one ([pseudo_trans_comp_base]).

    Original, on Castellan, Clairambault and Dybjer, "Undecidability of
    equality in the free locally cartesian closed category (extended
    version)", Logical Methods in Computer Science 13(4), 2017, arXiv
    1504.03995v3, Definition 3.4 (page 7) and Definition 3.9 (page 11),
    as [CwFPseudoTrans] reads them; a step towards the 2-cell half of
    Theorem 10 of arXiv 1904.00827v2 (page 43), whose 2-cell between
    two pseudo morphisms from the term model is built here as a composite.

    Contents:
    1. The composite
    2. Units and associativity
    3. The base condition

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFTySubstLaws CwFPseudoMor
  CwFPseudoPreserves CwFPseudoTrans CwFTyPaths.

(** * 1. The composite *)

Section Comp.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q R : PseudoCwFData M N}
    (s : PseudoCwFTrans P Q) (t : PseudoCwFTrans Q R).

  Local Notation φs := (pt_phi s).
  Local Notation φt := (pt_phi t).

  (** [φ · φ'] *)
  Definition pseudo_trans_comp_phi : NatTrans (pm_fun P) (pm_fun R) := nattrans_comp φs φt.

  Example pseudo_trans_comp_phi_app (Γ : C)
    : pseudo_trans_comp_phi Γ = cat_comp (φs Γ) (φt Γ) := idpath.

  (** [ψ_A · ψ'_A[φ_Γ]], followed by [HA[φ'][φ] = HA[φ · φ']]. *)
  Definition pseudo_trans_comp_psi : TransPsi P R pseudo_trans_comp_phi
    := fun Γ A => iso_comp (iso_comp (pt_psi s Γ A)
                              (functor_on_iso (ty_subst_functor N (φs Γ)) (pt_psi t Γ A)))
                    (idtoiso (C := ty_precategory N _)
                       (ty_subst_comp (cwf_ty N) (φs Γ) (φt Γ) (pm_ty R A))^).

  Example pseudo_trans_comp_psi_mor (Γ : C) (A : cwf_ty M Γ)
    : iso_mor (pseudo_trans_comp_psi Γ A)
      = ty_comp N _ (ty_comp N _ (iso_mor (pt_psi s Γ A))
                       (ty_subst_hom N (φs Γ) (iso_mor (pt_psi t Γ A))))
          (iso_mor (idtoiso (C := ty_precategory N _)
                      (ty_subst_comp (cwf_ty N) (φs Γ) (φt Γ) (pm_ty R A))^))
    := idpath.

  (** [φ_{Γ.A} · φ'_{Γ.A} = ρ^F · ψ''_A · (φ_Γ · φ'_Γ)⁺ · ρ^H⁻¹]. *)
  Lemma pseudo_trans_comp_coh : TransCoh P R pseudo_trans_comp_phi pseudo_trans_comp_psi.
  Proof.
    intros Γ A. unfold pseudo_trans_comp_phi. cbn [nattrans_comp nt_component].
    rewrite (pt_coh s Γ A), (pt_coh t Γ A). unfold pm_rho_inv.
    rewrite !assoc'. apply (ap (cat_comp _)).
    rewrite (assoc (iso_inv (iso_is_iso (pm_rho Q Γ A)))), (iso_retr (iso_is_iso (pm_rho Q Γ A))),
      id_left.
    rewrite !assoc. apply (ap (fun w => cat_comp w _)).
    rewrite <- (weaken_comp_tymor N (φs Γ) (φt Γ) _ (pm_ty R A) idpath
                 (ty_subst_comp (cwf_ty N) (φs Γ) (φt Γ) (pm_ty R A))).
    rewrite !assoc.
    set (e := ty_subst_comp (cwf_ty N) (φs Γ) (φt Γ) (pm_ty R A)).
    rewrite (assoc' _ (iso_mor (idtoiso (C := ty_precategory N _) e^)).1).
    rewrite <- (ty_comp_mor N _ (iso_mor (idtoiso (C := ty_precategory N _) e^))), (tymor_pp N), concat_Vp.
    cbn [idtoiso iso_mor idtomor proj1]. rewrite id_right.
    rewrite (assoc' (iso_mor (pt_psi s Γ A)).1).
    rewrite <- (ty_subst_hom_weaken N (φs Γ) (iso_mor (pt_psi t Γ A))).
    rewrite !assoc. reflexivity.
  Qed.

  Definition pseudo_trans_comp : PseudoCwFTrans P R
    := {| pt_phi := pseudo_trans_comp_phi; pt_psi := pseudo_trans_comp_psi;
          pt_coh := pseudo_trans_comp_coh |}.

  Example pseudo_trans_comp_phi_def : pt_phi pseudo_trans_comp = nattrans_comp φs φt := idpath.

End Comp.

(** * 2. Units and associativity *)

Section Laws.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q R S : PseudoCwFData M N}.

  Lemma pseudo_trans_comp_id_l (t : PseudoCwFTrans P Q)
    : pseudo_trans_comp (pseudo_trans_id P) t = t.
  Proof. apply path_pseudo_trans, path_nattrans. intro Γ. exact (id_left _). Qed.

  Lemma pseudo_trans_comp_id_r (t : PseudoCwFTrans P Q)
    : pseudo_trans_comp t (pseudo_trans_id Q) = t.
  Proof. apply path_pseudo_trans, path_nattrans. intro Γ. exact (id_right _). Qed.

  Lemma pseudo_trans_comp_assoc (r : PseudoCwFTrans P Q) (s : PseudoCwFTrans Q R)
    (t : PseudoCwFTrans R S)
    : pseudo_trans_comp (pseudo_trans_comp r s) t = pseudo_trans_comp r (pseudo_trans_comp s t).
  Proof. apply path_pseudo_trans, path_nattrans. intro Γ. exact (assoc' _ _ _). Qed.

End Laws.

(** * 3. The base condition *)

Section CompBase.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q R : PseudoCwFData M N}
    (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N))
    (hP : PseudoPreservesBase P ob ob') (hQ : PseudoPreservesBase Q ob ob')
    (hR : PseudoPreservesBase R ob ob') (s : PseudoCwFTrans P Q) (t : PseudoCwFTrans Q R)
    (bs : PseudoTransBase ob ob' hP hQ s) (bt : PseudoTransBase ob ob' hQ hR t).

  (** The composite of 2-cells of cwfs with a base type is one. *)
  Lemma pseudo_trans_comp_base : PseudoTransBase ob ob' hP hR (pseudo_trans_comp s t).
  Proof.
    unfold PseudoTransBase in *. cbn [pt_psi pt_phi pseudo_trans_comp].
    rewrite ty_subst_hom_cat_comp. unfold pseudo_trans_comp_psi.
    change (iso_mor (iso_comp ?a ?b)) with (ty_comp N _ (iso_mor a) (iso_mor b)).
    rewrite !ty_assoc, tymor_pp_l, concat_Vp, tymor_1_l.
    rewrite <- (ty_assoc N _ (ty_subst_hom N (pt_phi s (cwf_empty M))
                               (ty_subst_hom N (pt_phi t (cwf_empty M)) (iso_mor hR))) _).
    change (iso_mor (functor_on_iso (ty_subst_functor N (pt_phi s (cwf_empty M)))
                       (pt_psi t (cwf_empty M) ob)))
      with (ty_subst_hom N (pt_phi s (cwf_empty M)) (iso_mor (pt_psi t (cwf_empty M) ob))).
    rewrite <- ty_subst_hom_comp, bt, ty_subst_hom_comp, ty_assoc.
    rewrite <- (ty_assoc N (iso_mor (pt_psi s (cwf_empty M) ob))), bs, ty_subst_hom_tymor.
    rewrite !ty_assoc, tymor_pp_l, tymor_pp.
    apply (ap (ty_comp N _ _)). apply tymor_hset.
  Qed.

End CompBase.
