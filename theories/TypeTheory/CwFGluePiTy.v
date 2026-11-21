(** The glued Π-type. For a pseudo cwf-morphism [Q : N -> M], both
    cwfs with Π-structures and [Q] preserving them by isomorphisms
    [i_{B,B₂} : Q(Π(B, B₂)) ≅ Π(QB, QB₂[ρ⁻¹])] ([PseudoPreservesPi]), a
    glued type [z = (A, B, ψ)] over [(Γ, X, φ)] and a glued type
    [z₂ = (A₂, B₂, ψ₂)] over its comprehension [(Γ.A, X.B, φ⁺)], the
    glued Π-type is [(Π(A, A₂), Π(B, B₂), ψ_Π)] ([glue_pi_ty]). Its
    isomorphism [ψ_Π : Π(A, A₂) ≅ Q(Π(B, B₂))[φ]] ([glue_pi_iso]) is
    the composite of
    - [Π(A, A₂) ≅ Π(QB[φ], QB₂[κ])], from [ψ] and [ψ₂] by
      [CwFPiIsoTy.pi_iso], where [κ = ⟨p · φ, q⟩ · ρ⁻¹] is [φ⁺] for the
      glued type [(QB[φ], B, id)] and [φ⁺ = ψ · κ] ([glue_pi_j]);
    - the path [Π(QB[φ], QB₂[κ]) = Π(QB, QB₂[ρ⁻¹])[φ]], since
      [κ = φ⁺ · ρ⁻¹] for the weakening [φ⁺ : Γ.QB[φ] -> FX.QB]
      ([glue_plus_id_weaken], [glue_pi_cmp_path]);
    - [i_{B,B₂}[φ]⁻¹].
    So [φ⁺] for the glued Π-type, followed by [ρ] and [i], is the map of
    contexts of the first two steps followed by the weakening of [φ]
    ([glue_pi_plus]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.
    The paper's [ψ_{Π(A,B)}] (section 4.4.1, page 22) is the same
    composite, [Π(ψ_A⁻¹, T(ψ_A⁻¹)(ψ_B))] followed by
    [T(φ_Γ)(i_{A,B}⁻¹)] with [i_{A,B}] of its Definition 4.15 (page 18),
    where [Π(-, -)] acts contravariantly on its domain, as
    [CwFPiIsoTy.pi_iso] does from [ψ_A]; the path of Π-types under
    substitution, which the paper leaves implicit, is named here.

    Contents:
    1. [φ⁺] for the identity
    2. The glued Π-type
    3. Its φ⁺

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPseudoMor CwFPi
  CwFPiIsoTy CwFPseudoPreserves CwFGlueTy CwFGlueLift CwFGlueExt CwFGluePb.

(** * 1. [φ⁺] for the identity *)

Section PlusId.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).

  Context {Γ : C} {X : D} (φ : hom Γ (F X)).

  (** [⟨p · φ, q⟩] for the glued type [(QB[φ], B, id)] is the weakening of [φ]. *)
  Lemma glue_pair_id_weaken (B : cwf_ty N X)
    : cwf_glue_pair P φ (ty_subst TyM φ (pm_ty P B)) B (iso_id _) = cwf_weaken M φ (pm_ty P B).
  Proof.
    unfold cwf_glue_pair, glue_plus_tm, cwf_weaken. apply ap. apply ap.
    exact (ap (fun f => tm_along M _ f _) (ty_subst_hom_id M _ _) @ tm_along_id M _ _ _).
  Qed.

  (** [κ = φ⁺ · ρ⁻¹]. *)
  Lemma glue_plus_id_weaken (B : cwf_ty N X)
    : glue_plus P φ (ty_subst TyM φ (pm_ty P B)) B (iso_id _)
      = cat_comp (cwf_weaken M φ (pm_ty P B)) (pm_rho_inv P X B).
  Proof. exact (ap (fun w => cat_comp w _) (glue_pair_id_weaken B)). Qed.

  (** [⟨p · φ, ψ[p](q)⟩ = ψ · ⟨p · φ, q⟩]. *)
  Lemma cwf_glue_pair_iso (A : TyM Γ) (B : cwf_ty N X)
    (ψ : Iso (C := ty_precategory M Γ) A (ty_subst TyM φ (pm_ty P B)))
    : cwf_glue_pair P φ A B ψ
      = cat_comp (iso_mor ψ).1 (cwf_glue_pair P φ (ty_subst TyM φ (pm_ty P B)) B (iso_id _)).
  Proof.
    exact ((glue_plus_rho P φ A B ψ)^ @ ap (fun w => cat_comp w _) (glue_plus_iso P φ A B ψ)
           @ assoc' _ _ _ @ ap (cat_comp _) (glue_plus_rho P φ _ B _)).
  Qed.

End PlusId.

Section GluePi.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QN : PiStr N) (QM : PiStr M) (h : PseudoPreservesPi P QN QM).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).

  Context {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation Γ := x.1.
  Local Notation X := x.2.1.
  Local Notation φ := x.2.2.
  Local Notation A := z.1.
  Local Notation B := z.2.1.
  Local Notation ψ := z.2.2.
  Local Notation A₂ := z₂.1.
  Local Notation B₂ := z₂.2.1.
  Local Notation QB := (pm_ty P B).
  Local Notation QB₂ := (pm_ty P B₂).
  Local Notation κ := (glue_plus P φ (ty_subst TyM φ QB) B (iso_id _)).

  (** * 2. The glued Π-type *)

  (** [QB₂[φ⁺] = QB₂[κ][ψ]], since [φ⁺ = ψ · κ]. *)
  Definition glue_pi_j_path
    : ty_subst TyM (glue_plus P φ A B ψ) QB₂ = ty_subst TyM (iso_mor ψ).1 (ty_subst TyM κ QB₂)
    := ap (fun w => ty_subst TyM w QB₂) (glue_plus_iso P φ A B ψ)
       @ ty_subst_comp TyM (iso_mor ψ).1 κ QB₂.

  (** [ψ₂], moved to [A₂ ≅ QB₂[κ][ψ]]. *)
  Definition glue_pi_j
    : Iso (C := ty_precategory M (cwf_ext M Γ A)) A₂ (ty_subst TyM (iso_mor ψ).1 (ty_subst TyM κ QB₂))
    := iso_comp z₂.2.2 (idtoiso (C := ty_precategory M _) glue_pi_j_path).

  Example glue_pi_j_def
    : glue_pi_j = iso_comp z₂.2.2 (idtoiso (C := ty_precategory M _) glue_pi_j_path)
    := idpath.

  (** [Π(A, A₂) ≅ Π(QB[φ], QB₂[κ])]. *)
  Definition glue_pi_iso_m
    : Iso (C := ty_precategory M Γ) (pi_ty QM A A₂)
        (pi_ty QM (ty_subst TyM φ QB) (ty_subst TyM κ QB₂))
    := pi_iso M QM ψ glue_pi_j.

  Example glue_pi_iso_m_def : glue_pi_iso_m = pi_iso M QM ψ glue_pi_j := idpath.

  (** [Π(QB[φ], QB₂[κ]) = Π(QB, QB₂[ρ⁻¹])[φ]]. *)
  Definition glue_pi_cmp_path
    : pi_ty QM (ty_subst TyM φ QB) (ty_subst TyM κ QB₂)
      = ty_subst TyM φ (pi_ty QM QB (pm_ty_ext P B₂))
    := ap (pi_ty QM _)
         (ap (fun w => ty_subst TyM w QB₂) (glue_plus_id_weaken P φ B)
          @ ty_subst_comp TyM (cwf_weaken M φ QB) (pm_rho_inv P X B) QB₂)
       @ (pi_ty_subst M QM _ _ φ QB (pm_ty_ext P B₂))^.

  (** [ψ_Π : Π(A, A₂) ≅ Q(Π(B, B₂))[φ]]. *)
  Definition glue_pi_iso
    : Iso (C := ty_precategory M Γ) (pi_ty QM A A₂) (ty_subst TyM φ (pm_ty P (pi_ty QN B B₂)))
    := iso_comp glue_pi_iso_m
         (iso_comp (idtoiso (C := ty_precategory M Γ) glue_pi_cmp_path)
            (iso_inverse (functor_on_iso (ty_subst_functor M φ) (ppi_iso h X B B₂)))).

  Definition glue_pi_ty : GlueTy P x := (pi_ty QM A A₂; (pi_ty QN B B₂; glue_pi_iso)).

  Example glue_pi_ty_m : glue_pi_ty.1 = pi_ty QM A A₂ := idpath.

  Example glue_pi_ty_n : glue_pi_ty.2.1 = pi_ty QN B B₂ := idpath.

  (** * 3. Its φ⁺ *)

  (** [φ⁺ · ρ · i] for [Π(A, A₂)] is [Π(A, A₂) ≅ Π(QB[φ], QB₂[κ]) = Π(QB, QB₂[ρ⁻¹])[φ]]
      followed by the weakening of [φ]. *)
  Theorem glue_pi_plus
    : cat_comp (cat_comp (glue_plus P φ (pi_ty QM A A₂) (pi_ty QN B B₂) glue_pi_iso)
                  (iso_mor (pm_rho P X (pi_ty QN B B₂))))
        (iso_mor (ppi_iso h X B B₂)).1
      = cat_comp (iso_mor glue_pi_iso_m).1
          (cat_comp (iso_mor (idtoiso (C := ty_precategory M Γ) glue_pi_cmp_path)).1
             (cwf_weaken M φ (pi_ty QM QB (pm_ty_ext P B₂)))).
  Proof.
    refine (ap (fun w => cat_comp w _)
              (glue_plus_rho P φ _ _ _ @ cwf_glue_pair_iso P φ _ _ _
               @ ap (cat_comp _) (glue_pair_id_weaken P φ _)) @ _).
    refine (assoc' _ _ _
            @ ap (cat_comp _) (ty_subst_hom_weaken M φ (iso_mor (ppi_iso h X B B₂)))^ @ _).
    assert (r : cat_comp
                  (iso_mor (iso_inverse (functor_on_iso (ty_subst_functor M φ)
                                           (ppi_iso h X B B₂)))).1
                  (ty_subst_hom M φ (iso_mor (ppi_iso h X B B₂))).1 = cat_id _)
      by exact (ap pr1 (iso_retr (iso_is_iso (functor_on_iso (ty_subst_functor M φ)
                                                (ppi_iso h X B B₂))))).
    unfold glue_pi_iso; cbn [iso_mor iso_comp pr1].
    refine (ap (fun w => cat_comp w _)
              (idpath : _ = cat_comp (iso_mor glue_pi_iso_m).1
                              (cat_comp (iso_mor (idtoiso (C := ty_precategory M Γ)
                                                    glue_pi_cmp_path)).1
                                 (iso_mor (iso_inverse (functor_on_iso (ty_subst_functor M φ)
                                                          (ppi_iso h X B B₂)))).1)) @ _).
    exact (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _)
             (assoc _ _ _ @ ap (fun w => cat_comp w _) r @ id_left _))).
  Qed.

End GluePi.
