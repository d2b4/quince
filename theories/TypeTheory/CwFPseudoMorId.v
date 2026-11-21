(** The identity pseudo cwf-morphism. On a cwf [M] the identity functor
    with the identity maps on types and terms is a pseudo
    cwf-morphism: [θ] is the identity isomorphism, [⟨p, q⟩ = id] makes
    [ρ] the identity, so [σ_Γ] is the identity on morphisms of types,
    and the coherence laws reduce to the category laws of [Ty(Γ)],
    the paths of types being equal as paths in a set.

    Original, following Clairambault and Dybjer, "The biequivalence of
    locally cartesian closed categories and Martin-Löf type theories",
    arXiv 1112.3456v1, Definition 7 (page 8), as read in
    [CwFPseudoMor]; and Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 23 (page 34).

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFPseudoMor.

Section Identity.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  (** [⟨p, q⟩ = id]. *)
  Lemma cwf_pair_pq (Γ : C) (A : cwf_ty M Γ) : cwf_pair M (cwf_p M Γ A) (cwf_q M Γ A) = cat_id _.
  Proof.
    apply path_cwf_ext.
    - exact (cwf_p_pair M _ _ @ (id_left _)^).
    - exact (cwf_ext_tm_pair M _ _ @ (cwf_ext_tm_subst M _ @ total_tm_fmor_id M _ _)^).
  Qed.

  Lemma pseudo_id_rho (Γ : C) (A : cwf_ty M Γ)
    : cwf_pair M (fmor (functor_identity C) (cwf_p M Γ A))
        ((ty_iso_tm M _ (iso_id (C := ty_precategory M _) (ty_subst (cwf_ty M) (cwf_p M Γ A) A)))^-1
           (cwf_q M Γ A))
      = cat_id _.
  Proof. exact (ap (cwf_pair M _) (tm_along_id M _ _ _) @ cwf_pair_pq Γ A). Qed.

  Definition pseudo_cwf_data_id : PseudoCwFData M M
    := {| pm_fun := functor_identity C ;
          pm_ty := fun Γ A => A ;
          pm_tm := fun Γ A a => a ;
          pm_theta := fun Γ Δ s A => iso_id (C := ty_precategory M Δ) (ty_subst (cwf_ty M) s A) ;
          pm_tm_subst := fun Γ Δ s A a => tm_along_id M Δ _ _ ;
          pm_empty := cwf_empty_terminal M ;
          pm_ext := fun Γ A => transport IsIso (pseudo_id_rho Γ A)^ (iso_is_iso (iso_id _)) |}.

  Example pseudo_cwf_data_id_theta {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : iso_mor (pm_theta pseudo_cwf_data_id s A) = ty_id M Δ (ty_subst (cwf_ty M) s A)
    := idpath.

  Lemma pseudo_id_rho_inv (Γ : C) (A : cwf_ty M Γ)
    : iso_inv (iso_is_iso (pm_rho pseudo_cwf_data_id Γ A)) = cat_id _.
  Proof.
    refine ((id_left _)^ @ _). refine (ap (fun w => cat_comp w _) (pseudo_id_rho Γ A)^ @ _).
    exact (iso_sect (iso_is_iso (pm_rho pseudo_cwf_data_id Γ A))).
  Qed.

  Lemma pseudo_id_ty_hom {Γ : C} {A B : cwf_ty M Γ} (f : ty_hom M Γ A B)
    : pm_ty_hom pseudo_cwf_data_id f = f.
  Proof.
    apply path_ext_over. cbn.
    refine (ap (fun w => cat_comp (cat_comp w _) _) (pseudo_id_rho_inv Γ A) @ _).
    refine (ap (cat_comp _) (pseudo_id_rho Γ B) @ _).
    exact (id_right _ @ id_left _).
  Qed.

  Global Instance ispseudocwfmor_id : IsPseudoCwFMor pseudo_cwf_data_id.
  Proof.
    srapply Build_IsPseudoCwFMor.
    - intros Γ Δ s A B f. rewrite !pseudo_id_ty_hom. apply path_ext_over. cbn.
      exact (id_right _ @ (id_left _)^).
    - intros Γ A. cbn. rewrite (path_ishprop (pm_theta_id_path pseudo_cwf_data_id Γ A) idpath).
      reflexivity.
    - intros Γ Δ Θ u s A. cbn.
      rewrite (path_ishprop (pm_theta_comp_tgt pseudo_cwf_data_id u s A)
                 (pm_theta_comp_src pseudo_cwf_data_id u s A)).
      rewrite ty_subst_hom_id.
      exact (@id_right (ty_precategory M Θ) _ _ _ _ _ _ _
             @ (@id_left (ty_precategory M Θ) _ _ _ _ _ _ _
                @ @id_left (ty_precategory M Θ) _ _ _ _ _ _ _)^).
  Qed.

  Definition pseudo_cwf_id : PseudoCwFMor M M := Build_PseudoCwFMor _ _ _ M M pseudo_cwf_data_id _.

  Example pseudo_cwf_id_fun : pm_fun (pseudo_cwf_id) = functor_identity C := idpath.

End Identity.
