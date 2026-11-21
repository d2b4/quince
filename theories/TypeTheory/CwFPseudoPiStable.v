(** Pseudo cwf-morphisms preserving Π-types stably under substitution.
    For a pseudo cwf-morphism [(F, σ)] from [M] to [N] with isomorphisms
    [i_{A,B} : σ(Π(A, B)) ≅ Π(σA, σB[ρ⁻¹])] ([CwFPseudoPreserves]), a
    term [c] of [Π(A, B)[γ]] over [Δ], for any [γ : Δ -> Γ], is a map
    [g_c : Δ.A[γ] -> Γ.A.B] over [γ⁺] ([CwFPiMaps.pi_tm_map]); its image
    [i[Fγ](θ⁻¹(σc))], a term of [Π(σA, σB[ρ⁻¹])[Fγ]] over [FΔ]
    ([ppi_tm]), is a map [h : FΔ.σA[Fγ] -> FΓ.σA.σB[ρ⁻¹]]. The
    isomorphisms preserve Π-types stably when always
    [h · R = E · F(g_c)] ([PseudoPreservesPiStable]), for
    [E = θ · ρ⁻¹ : FΔ.σA[Fγ] -> F(Δ.A[γ])] ([pm_ext_theta]) and
    [R = (ρ⁻¹)⁺ · ρ⁻¹ : FΓ.σA.σB[ρ⁻¹] -> F(Γ.A.B)] ([pm_pi_unrho]).
    The identity pseudo cwf-morphism preserves Π-types stably
    ([pseudo_id_preserves_pi_stable]).

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3, Definition 4.15 (page 18): [F]
    preserves Π-types when there are [i_{A,B}] such that for any
    [γ : Δ -> Γ], [c ∈ Tm(Δ, Π(A, B)[γ])] and [a ∈ Tm(Δ, A[γ])] (the
    paper prints [Tm(Γ, A[γ])]), [F(app(c, a)) = {θ}(app({T'(Fγ)(i_{A,B})
    ∘ θ⁻¹}(Fc), {θ⁻¹}(Fa)))]. Differences: the equation is stated here
    on the maps of contexts that the two sides of application are read
    from, before a section [⟨id, a⟩] is chosen, so that no transport of
    types appears; the paper's equation is its composite with the section
    [⟨id, θ⁻¹(Fa)⟩]. [CwFPseudoPreserves.PseudoPreservesPi], after
    Definition 29 of arXiv 1904.00827v2, asks application to be
    preserved only for [γ = id]; this condition adds the other [γ], which
    the glued Π-type's stability under substitution needs.

    Contents:
    1. The maps [E] and [R]
    2. The condition
    3. The identity pseudo cwf-morphism

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFTySubstLaws
  CwFPseudoMor CwFPseudoMorId CwFMorPseudo CwFPi CwFPiMaps CwFPseudoPreserves.

Section Stable.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).

  (** * 1. The maps [E] and [R] *)

  (** [E = θ · ρ⁻¹ : FΔ.σA[Fγ] -> F(Δ.A[γ])]. *)
  Definition pm_ext_theta {Γ Δ : C} (γ : hom Δ Γ) (A : TyM Γ)
    : hom (cwf_ext N (F Δ) (ty_subst TyN (fmor F γ) (pm_ty P A)))
        (F (cwf_ext M Δ (ty_subst TyM γ A)))
    := cat_comp (iso_mor (pm_theta P γ A)).1 (pm_rho_inv P Δ (ty_subst TyM γ A)).

  Example pm_ext_theta_def {Γ Δ : C} (γ : hom Δ Γ) (A : TyM Γ)
    : pm_ext_theta γ A
      = cat_comp (iso_mor (pm_theta P γ A)).1 (pm_rho_inv P Δ (ty_subst TyM γ A))
    := idpath.

  (** [R = (ρ⁻¹)⁺ · ρ⁻¹ : FΓ.σA.σB[ρ⁻¹] -> F(Γ.A.B)]. *)
  Definition pm_pi_unrho {Γ : C} (A : TyM Γ) (B : TyM (cwf_ext M Γ A))
    : hom (cwf_ext N (cwf_ext N (F Γ) (pm_ty P A)) (pm_ty_ext P B))
        (F (cwf_ext M (cwf_ext M Γ A) B))
    := cat_comp (cwf_weaken N (pm_rho_inv P Γ A) (pm_ty P B))
         (pm_rho_inv P (cwf_ext M Γ A) B).

  Example pm_pi_unrho_def {Γ : C} (A : TyM Γ) (B : TyM (cwf_ext M Γ A))
    : pm_pi_unrho A B
      = cat_comp (cwf_weaken N (pm_rho_inv P Γ A) (pm_ty P B))
          (pm_rho_inv P (cwf_ext M Γ A) B)
    := idpath.

  (** * 2. The condition *)

  Context {Q : PiStr M} {Q' : PiStr N} (h : PseudoPreservesPi P Q Q').

  (** [i[Fγ](θ⁻¹(σc))], the image of a term [c] of [Π(A, B)[γ]]. *)
  Definition ppi_tm {Γ Δ : C} (γ : hom Δ Γ) {A : TyM Γ} {B : TyM (cwf_ext M Γ A)}
    (c : cwf_tm M (Δ; ty_subst TyM γ (pi_ty Q A B)))
    : cwf_tm N (F Δ; ty_subst TyN (fmor F γ) (pi_ty Q' (pm_ty P A) (pm_ty_ext P B)))
    := tm_along N (F Δ) (ty_subst_hom N (fmor F γ) (iso_mor (ppi_iso h Γ A B)))
         ((ty_iso_tm N (F Δ) (pm_theta P γ (pi_ty Q A B)))^-1 (pm_tm P c)).

  Example ppi_tm_def {Γ Δ : C} (γ : hom Δ Γ) {A : TyM Γ} {B : TyM (cwf_ext M Γ A)}
    (c : cwf_tm M (Δ; ty_subst TyM γ (pi_ty Q A B)))
    : ppi_tm γ c
      = tm_along N (F Δ) (ty_subst_hom N (fmor F γ) (iso_mor (ppi_iso h Γ A B)))
          ((ty_iso_tm N (F Δ) (pm_theta P γ (pi_ty Q A B)))^-1 (pm_tm P c))
    := idpath.

  (** Application preserved along every [γ]: [h · R = E · F(g_c)]. *)
  Definition PseudoPreservesPiStable : Type
    := forall (Γ Δ : C) (γ : hom Δ Γ) (A : TyM Γ) (B : TyM (cwf_ext M Γ A))
         (c : cwf_tm M (Δ; ty_subst TyM γ (pi_ty Q A B))),
       cat_comp (pi_tm_map N Q' (pm_ty_ext P B) (fmor F γ) (ppi_tm γ c)).1 (pm_pi_unrho A B)
       = cat_comp (pm_ext_theta γ A) (fmor F (pi_tm_map M Q B γ c).1).

  Example pseudo_preserves_pi_stable_def
    : PseudoPreservesPiStable
      = forall (Γ Δ : C) (γ : hom Δ Γ) (A : TyM Γ) (B : TyM (cwf_ext M Γ A))
          (c : cwf_tm M (Δ; ty_subst TyM γ (pi_ty Q A B))),
        cat_comp (pi_tm_map N Q' (pm_ty_ext P B) (fmor F γ) (ppi_tm γ c)).1 (pm_pi_unrho A B)
        = cat_comp (pm_ext_theta γ A) (fmor F (pi_tm_map M Q B γ c).1)
    := idpath.

  (** It is a proposition. *)
  Lemma ishprop_pseudo_preserves_pi_stable : IsHProp PseudoPreservesPiStable.
  Proof. unfold PseudoPreservesPiStable. exact _. Qed.

End Stable.

Arguments pm_ext_theta {_ C D M N} P {Γ Δ} γ A : rename.
Arguments pm_pi_unrho {_ C D M N} P {Γ} A B : rename.
Arguments ppi_tm {_ C D M N P Q Q'} h {Γ Δ} γ {A B} c : rename.
Arguments PseudoPreservesPiStable {_ C D M N P Q Q'} h : rename.

(** * 3. The identity pseudo cwf-morphism *)

Section Identity.

  Context `{Funext} {C : PreCategory} (M : CwF C) (Q : PiStr M).

  Local Notation I := (pseudo_cwf_data_id M).
  Local Notation Ty := (cwf_ty M).

  (** Along [Π(A, B) = Π(A, B')] from [e : B = B'], the map of a term is followed by
      [Γ.A.B -> Γ.A.B']. *)
  Lemma pi_tm_map_along_cod {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B B' : Ty (cwf_ext M Γ A)}
    (e : B = B') (c : cwf_tm M (Δ; ty_subst Ty s (pi_ty Q A B)))
    : (pi_tm_map M Q B' s
         (tm_along M Δ (ty_subst_hom M s
            (iso_mor (idtoiso (C := ty_precategory M Γ) (ap (pi_ty Q A) e)))) c)).1
      = cat_comp (pi_tm_map M Q B s c).1 (ext_along M e^).
  Proof.
    destruct e.
    refine (ap (fun t => (pi_tm_map M Q B s t).1)
              (ap (fun f => tm_along M Δ f c) (ty_subst_hom_id M s _) @ tm_along_id M Δ _ c)
            @ (id_right _)^).
  Qed.

  (** [ext_along d⁻¹⁻¹ · d = id] for a path [d] of types. *)
  Lemma ext_along_idtoiso {Γ : C} {X B : Ty Γ} (d : X = B)
    : cat_comp (ext_along M d^^) (iso_mor (idtoiso (C := ty_precategory M Γ) d)).1 = cat_id _.
  Proof. destruct d. exact (id_left _). Qed.

  Theorem pseudo_id_preserves_pi_stable
    : PseudoPreservesPiStable (pseudo_id_preserves_pi M Q).
  Proof.
    intros Γ Δ γ A B c.
    unfold ppi_tm, pm_pi_unrho, pm_ext_theta, pseudo_id_preserves_pi, pseudo_preserves_pi_path.
    simpl ppi_iso.
    assert (e1 : (ty_iso_tm M Δ (pm_theta I γ (pi_ty Q A B)))^-1 (pm_tm I c) = c)
      by exact (ty_iso_tm_idtoiso_inv M (idpath (ty_subst Ty γ (pi_ty Q A B))) c).
    rewrite e1, (pi_tm_map_along_cod γ _ c).
    change (pm_rho_inv I Δ (ty_subst Ty γ A))
      with (iso_inv (iso_is_iso (pm_rho I Δ (ty_subst Ty γ A)))).
    rewrite (pseudo_id_rho_inv M Δ).
    change (iso_mor (pm_theta I γ A)).1 with (cat_id (cwf_ext M Δ (ty_subst Ty γ A))).
    change (fmor (pm_fun I) ?g) with g.
    refine (_ @ (ap (fun v => cat_comp v _) (id_left _) @ id_left _)^).
    refine (assoc' _ _ _ @ _ @ id_right _). apply ap.
    change (pm_rho_inv I (cwf_ext M Γ A) B)
      with (iso_inv (iso_is_iso (pm_rho I (cwf_ext M Γ A) B))).
    rewrite (pseudo_id_rho_inv M (cwf_ext M Γ A) B).
    refine (ap (cat_comp _) (id_right _) @ _).
    change (pm_ty I B) with B.
    generalize (pseudo_id_ty_ext M B).1.
    change (pm_ty_ext I B) with (ty_subst Ty (pm_rho_inv I Γ A) B).
    change (pm_rho_inv I Γ A) with (iso_inv (iso_is_iso (pm_rho I Γ A))).
    rewrite (pseudo_id_rho_inv M Γ A). intro e.
    rewrite (cwf_weaken_cat_id M B).
    change (cwf_ext M (pm_fun I Γ) (pm_ty I A)) with (cwf_ext M Γ A) in *.
    change (pm_fun I (cwf_ext M (cwf_ext M Γ A) B)) with (cwf_ext M (cwf_ext M Γ A) B).
    generalize (ty_subst_id Ty B). intro p.
    refine (ap (fun v => cat_comp (ext_along M v^) _) (path_ishprop e p^) @ _).
    exact (ext_along_idtoiso p).
  Qed.

End Identity.
