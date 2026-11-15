(** Pseudo cwf-morphisms preserve Σ-types. For a pseudo cwf-morphism
    [(F, σ)] from [M] to [N], both with a Σ-structure, there is an
    isomorphism [s_{A,B} : σ(Σ(A, B)) ≅ Σ(σA, σB[ρ⁻¹])] in the category
    of types over [FΓ], whose map of contexts is the composite
    [FΓ · σΣ(A, B) ≅ F(Γ · Σ(A, B)) ≅ F(Γ · A · B) ≅ F(Γ · A) · σB
     ≅ FΓ · σA · σB[ρ⁻¹] ≅ FΓ · Σ(σA, σB[ρ⁻¹])] of [ρ⁻¹], [F] of the
    isomorphism [Γ · A · B ≅ Γ · Σ(A, B)] reversed, [ρ], weakening along
    [ρ⁻¹] reversed, and that isomorphism in [N]. It carries the first
    projection: [s_{A,B}] followed by [fst : Σ(σA, σB[ρ⁻¹]) -> σA] is
    [σ] applied to [fst : Σ(A, B) -> A], as morphisms of types, the
    first projection being the morphism [⟨p, fst q⟩ : Γ · Σ(A, B) ->
    Γ · A] over [Γ]. Original, following Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Proposition 8 (page 37),
    which gives the isomorphism [s_{A,B}] from [Γ · A · B ≅ Γ · Σ(A, B)]
    (page 36) and the preservation of context extension, and asks that
    "projections and pairs are preserved, modulo some transports",
    referring the details to Clairambault and Dybjer's Proposition 3.5.
    This file proves the first projection preserved as a morphism of
    types; the second projection, pairs, and the projection of terms
    are not proved here.
    Contents:
    1. Isomorphisms of types from isomorphisms of contexts
    2. The isomorphism [s_{A,B}]
    3. The first projection
    Layer: TypeTheory.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFSigma CwFSigmaExt CwFDemocratic CwFPseudoMor CwFPseudoPreserves.

(** * 1. Isomorphisms of types from isomorphisms of contexts *)

Section TyIso.

  Context `{Funext} {C : PreCategory} (M : CwF C) {Γ : C}.

  Local Notation Ty := (cwf_ty M).

  (** An isomorphism [Γ · X ≅ Γ · Y] over [Γ] is one of types over [Γ]. *)
  Definition ty_iso_of_ext_iso {X Y : Ty Γ} (i : Iso (cwf_ext M Γ X) (cwf_ext M Γ Y))
    (e : cat_comp (iso_mor i) (cwf_p M Γ Y) = cwf_p M Γ X)
    : Iso (C := ty_precategory M Γ) X Y.
  Proof.
    srefine (Build_Iso (ty_precategory M Γ) X Y (iso_mor i; e)
               (Build_IsIso (ty_precategory M Γ) X Y _ (iso_inv (iso_is_iso i); _) _ _)).
    - refine (ap (cat_comp _) e^ @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (iso_retr (iso_is_iso i)) @ id_left _).
    - apply path_ext_over. exact (iso_sect (iso_is_iso i)).
    - apply path_ext_over. exact (iso_retr (iso_is_iso i)).
  Defined. (* data: its morphism is [i] *)

  Example ty_iso_of_ext_iso_mor {X Y : Ty Γ} (i : Iso (cwf_ext M Γ X) (cwf_ext M Γ Y)) e
    : (iso_mor (ty_iso_of_ext_iso i e)).1 = iso_mor i
    := idpath.

End TyIso.

(** [fst : Σ(A, B) -> A], the morphism [⟨p, fst q⟩] of types over [Γ]. *)
Definition sig_fst_hom `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M) {Γ : C}
  (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
  : ty_hom M Γ (sig_ty S A B) A
  := (sext_proj M S A B; cwf_p_pair M _ _).

Example sig_fst_hom_mor `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M) {Γ : C}
  (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
  : (sig_fst_hom M S A B).1 = cwf_pair M (cwf_p M Γ _) (sext_fst M S A B)
  := idpath.

(** * 2. The isomorphism [s_{A,B}] *)

Section PseudoSigma.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    (S : SigmaStr M) (S' : SigmaStr N).

  Local Notation F := (pm_fun P).

  Context {Γ : C} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)).

  Local Notation σA := (pm_ty P A).
  Local Notation σB' := (pm_ty_ext P B).

  (** [F(Γ · A) · σB ≅ FΓ · σA · σB[ρ⁻¹]], weakening along [ρ⁻¹] reversed. *)
  Definition ps_weaken_iso
    : Iso (cwf_ext N (F (cwf_ext M Γ A)) (pm_ty P B)) (cwf_ext N (cwf_ext N (F Γ) σA) σB')
    := iso_inverse (cwf_ext_iso N (iso_inverse (pm_rho P Γ A)) (pm_ty P B)).

  Example ps_weaken_iso_inv
    : iso_inv (iso_is_iso ps_weaken_iso) = cwf_weaken N (pm_rho_inv P Γ A) (pm_ty P B)
    := idpath.

  (** Its map followed by [p] is [p · ρ]. *)
  Lemma ps_weaken_iso_p
    : cat_comp (iso_mor ps_weaken_iso) (cwf_p N _ σB')
      = cat_comp (cwf_p N _ (pm_ty P B)) (iso_mor (pm_rho P Γ A)).
  Proof.
    refine ((id_right _)^ @ _).
    refine (ap (cat_comp _) (iso_retr (iso_is_iso (pm_rho P Γ A)))^ @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken N _ _)^) @ _).
    refine (ap (fun w => cat_comp w _) (assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (cat_comp w _) _) (iso_sect (iso_is_iso ps_weaken_iso)) @ _).
    exact (ap (fun w => cat_comp w _) (id_left _)).
  Qed.

  (** The map of contexts of [s_{A,B}]. *)
  Definition ps_ext_iso
    : Iso (cwf_ext N (F Γ) (pm_ty P (sig_ty S A B))) (cwf_ext N (F Γ) (sig_ty S' σA σB'))
    := iso_comp (iso_inverse (pm_rho P Γ (sig_ty S A B)))
         (iso_comp (iso_inverse (functor_on_iso F (sigma_ext_iso M S A B)))
            (iso_comp (pm_rho P (cwf_ext M Γ A) B)
               (iso_comp ps_weaken_iso (sigma_ext_iso N S' σA σB')))).

  Example ps_ext_iso_mor
    : iso_mor ps_ext_iso
      = cat_comp (pm_rho_inv P Γ (sig_ty S A B))
          (cat_comp (iso_inv (iso_is_iso (functor_on_iso F (sigma_ext_iso M S A B))))
             (cat_comp (iso_mor (pm_rho P (cwf_ext M Γ A) B))
                (cat_comp (iso_mor ps_weaken_iso) (sext_to N S' σA σB'))))
    := idpath.

  (** [F(⟨p, fst q⟩)] is [F] of [Γ · A · B ≅ Γ · Σ(A, B)] reversed, followed by [Fp]. *)
  Lemma ps_fmor_proj
    : cat_comp (iso_inv (iso_is_iso (functor_on_iso F (sigma_ext_iso M S A B))))
        (fmor F (cwf_p M _ B))
      = fmor F (sext_proj M S A B).
  Proof.
    change (iso_inv (iso_is_iso (functor_on_iso F (sigma_ext_iso M S A B))))
      with (fmor F (sext_from M S A B)).
    refine ((fmor_comp F _ _)^ @ ap (fmor F) _).
    refine (ap (cat_comp _) (sext_to_proj M S A B)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (sext_from_to M S A B) @ id_left _).
  Qed.

  (** [s_{A,B}] followed by [⟨p, fst q⟩] is [ρ⁻¹ · F⟨p, fst q⟩ · ρ]. *)
  Lemma ps_ext_iso_proj
    : cat_comp (iso_mor ps_ext_iso) (sext_proj N S' σA σB')
      = cat_comp (cat_comp (pm_rho_inv P Γ (sig_ty S A B)) (fmor F (sext_proj M S A B)))
          (iso_mor (pm_rho P Γ A)).
  Proof.
    refine (assoc' _ _ _ @ _). refine (_ @ assoc _ _ _).
    apply (ap (cat_comp _)).
    refine (assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _)) @ _).
    refine (ap (fun w => cat_comp _ (cat_comp _ (cat_comp _ w))) (sext_to_proj N S' σA σB') @ _).
    refine (ap (fun w => cat_comp _ (cat_comp _ w)) ps_weaken_iso_p @ _).
    refine (ap (cat_comp _) (assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp _ (cat_comp w _)) (pm_rho_p P _ B) @ _).
    refine (assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) ps_fmor_proj).
  Qed.

  (** [s_{A,B}] lies over [FΓ]. *)
  Lemma ps_ext_iso_p
    : cat_comp (iso_mor ps_ext_iso) (cwf_p N (F Γ) (sig_ty S' σA σB')) = cwf_p N _ _.
  Proof.
    refine (ap (cat_comp _) (cwf_p_pair N _ _)^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) ps_ext_iso_proj @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (pm_rho_p P Γ A) @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) ((fmor_comp F _ _)^ @ ap (fmor F) (cwf_p_pair M _ _)) @ _).
    exact (pm_rho_inv_p P Γ _).
  Qed.

  (** [s_{A,B} : σ(Σ(A, B)) ≅ Σ(σA, σB[ρ⁻¹])]. *)
  Definition pseudo_sigma_iso
    : Iso (C := ty_precategory N (F Γ)) (pm_ty P (sig_ty S A B)) (sig_ty S' σA σB')
    := ty_iso_of_ext_iso N ps_ext_iso ps_ext_iso_p.

  Example pseudo_sigma_iso_mor : (iso_mor pseudo_sigma_iso).1 = iso_mor ps_ext_iso := idpath.

  (** * 3. The first projection *)

  (** [s_{A,B} · fst = σ(fst)]. *)
  Theorem pseudo_sigma_fst
    : ty_comp N (F Γ) (iso_mor pseudo_sigma_iso) (sig_fst_hom N S' σA σB')
      = pm_ty_hom P (sig_fst_hom M S A B).
  Proof. apply path_ext_over. exact ps_ext_iso_proj. Qed.

End PseudoSigma.
