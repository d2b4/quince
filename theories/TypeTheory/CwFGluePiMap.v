(** The glued Π-type's isomorphism on maps of terms. For a pseudo
    cwf-morphism [Q : N -> M], a glued type [z = (A, B, ψ)] over
    [(Γ, X, φ)] and [z₂ = (A₂, B₂, ψ₂)] over [(Γ.A, X.B, φ⁺)], the
    glued Π-type's isomorphism [Π(A, A₂) ≅ Π(QB, QB₂[ρ⁻¹])[φ]], before
    [i_{B,B₂}[φ]⁻¹] ([CwFGluePiTy.glue_pi_iso_m] and
    [glue_pi_cmp_path]), acts on the maps of terms
    ([CwFPiMaps.pi_tm_map]) by [φ⁺⁺]: for a term [c] of [Π(A, A₂)[s]],
    the map [W.QB[s · φ] -> FX.QB.QB₂[ρ⁻¹]] of its image, followed by
    [R = (ρ⁻¹)⁺ · ρ⁻¹ : FX.QB.QB₂[ρ⁻¹] -> F(X.B.B₂)], is [ψ⁻¹[s]], the
    map [W.A[s] -> Γ.A.A₂] of [c], and [φ⁺⁺ : Γ.A.A₂ -> F(X.B.B₂)], the
    [φ⁺] of [z₂] ([glue_pi_map]). On maps of contexts this is
    [j · ψ⁺ · e · φ_w⁺ · R = φ⁺⁺] ([glue_pi_map_ctx]), for
    [j : A₂ ≅ QB₂[κ][ψ]] ([CwFGluePiTy.glue_pi_j]), [φ_w : Γ.QB[φ] ->
    FX.QB] the weakening of [φ], [κ = φ_w · ρ⁻¹] and [e] the map of the
    path [QB₂[κ] = QB₂[ρ⁻¹][φ_w]], by the composition law of weakenings
    ([CwFTyPaths.weaken_comp_tymor]); moving a term of [Π(A, B)]
    along a path of codomains [B = B'] composes its map with that path
    ([pi_tm_map_cod]); section 1 also has small lemmas on the maps of
    paths of types that [CwFGluePiSubstMap] uses.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the substitution of the glued Π-type's [ψ_{Π(A,B)}] (section 4.4.1,
    page 22) is compared on these maps.

    Contents:
    1. Tools: a path of codomains on maps of terms, paths of types
    2. The maps of contexts
    3. The isomorphism on maps of terms

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFTySubstLaws
  CwFPseudoMor CwFPi CwFPiMaps CwFPiMapsWk CwFPiIsoTy CwFPseudoPreserves CwFPseudoPiStable
  CwFTyPaths CwFGlueTy CwFGlueLift CwFGlueExt CwFGluePb CwFGluePiTy.

(** * 1. Tools: a path of codomains on maps of terms, paths of types *)

(** Moving a term of [Π(A, B)[s]] along a path [B = B'] of codomains moves its map. *)
Lemma pi_tm_map_cod `{Funext} {C : PreCategory} (M : CwF C) (Q : PiStr M) {Γ : C}
  {A : cwf_ty M Γ} {B B' : cwf_ty M (cwf_ext M Γ A)} (e : B = B') {W : C} (s : hom W Γ)
  (t : cwf_tm M (W; ty_subst (cwf_ty M) s (pi_ty Q A B)))
  : (pi_tm_map M Q B' s
       (tm_along M W (ty_subst_hom M s (iso_mor (idtoiso (C := ty_precategory M Γ)
                                                   (ap (pi_ty Q A) e)))) t)).1
    = cat_comp (pi_tm_map M Q B s t).1 (ext_along M e^).
Proof.
  destruct e.
  exact (ap (fun c => (pi_tm_map M Q B s c).1)
            (ap (fun f => tm_along M W f t) (ty_subst_hom_id M s _) @ tm_along_id M _ _ t)
         @ (id_right _)^).
Qed.

Section Tools.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation TyM := (cwf_ty M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  (** [ext_along e · f = g] solved for [f]. *)
  Lemma ext_along_solve {Δ Θ : C} {X X' : TyM Δ} (e : X = X') (f : hom (cwf_ext M Δ X) Θ)
    (g : hom (cwf_ext M Δ X') Θ) (h : cat_comp (ext_along M e) f = g)
    : f = cat_comp (ext_along M e^) g.
  Proof. destruct h, e. exact (id_left _ @ id_left _)^. Qed.

  Lemma idtoiso_inv_tymor {Δ : C} {X X' : TyM Δ} (e : X = X')
    : iso_inv (iso_is_iso (idtoiso (C := ty_precategory M Δ) e)) = tymor Δ e^.
  Proof. destruct e. reflexivity. Qed.

  (** [e₀ · f · e₁ · g] depends only on the ends of the paths. *)
  Lemma tymor_sandwich2 {Γ : C} {A0 A1 B1 A2 B2 : TyM Γ} (f : ty_hom M Γ A1 B1)
    (g : ty_hom M Γ A2 B2) (e0 e0' : A0 = A1) (e1 e1' : B1 = A2)
    : ty_comp M Γ (tymor Γ e0) (ty_comp M Γ f (ty_comp M Γ (tymor Γ e1) g))
      = ty_comp M Γ (tymor Γ e0') (ty_comp M Γ f (ty_comp M Γ (tymor Γ e1') g)).
  Proof. rewrite (path_ishprop e0 e0'), (path_ishprop e1 e1'). reflexivity. Qed.

End Tools.

Section GluePiMap.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QM : PiStr M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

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
  Local Notation φw := (cwf_weaken M φ QB).
  Local Notation κ := (glue_plus P φ (ty_subst TyM φ QB) B (iso_id _)).
  Local Notation φp := (glue_plus P φ A B ψ).

  (** * 2. The maps of contexts *)

  (** [j · ψ⁺ · e · φ_w⁺ · R = φ⁺⁺], [e] the map of [QB₂[κ] = QB₂[ρ⁻¹][φ_w]]. *)
  Lemma glue_pi_map_ctx
    : cat_comp (iso_mor (glue_pi_j P z z₂)).1
        (cat_comp (cwf_weaken M (iso_mor ψ).1 (ty_subst TyM κ QB₂))
           (cat_comp (ext_along M (ap (fun w => ty_subst TyM w QB₂) (glue_plus_id_weaken P φ B)
                                   @ ty_subst_comp TyM φw (pm_rho_inv P X B) QB₂)^)
              (cat_comp (cwf_weaken M φw (pm_ty_ext P B₂)) (pm_pi_unrho P B B₂))))
      = glue_plus P φp A₂ B₂ z₂.2.2.
  Proof.
    rewrite (glue_plus_iso P φp A₂ B₂ z₂.2.2), (glue_plus_id_weaken P φp B₂).
    unfold pm_pi_unrho. rewrite (ext_along_inv_tymor M).
    unfold glue_pi_j; cbn [iso_mor iso_comp pr1].
    refine (ap (fun w => cat_comp w _)
              (idpath : _ = cat_comp (iso_mor z₂.2.2).1 (tymor _ (glue_pi_j_path P z z₂)).1) @ _).
    rewrite !assoc'. apply ap. rewrite !assoc. apply (ap (fun w => cat_comp w _)).
    rewrite !assoc'.
    refine (ap (fun w => cat_comp _ (cat_comp _ w))
              (weaken_comp_tymor M φw (pm_rho_inv P X B) κ QB₂ (glue_plus_id_weaken P φ B)^ _)
            @ _).
    exact (weaken_comp_tymor M (iso_mor ψ).1 κ φp QB₂ (glue_plus_iso P φ A B ψ)^ _).
  Qed.

  (** * 3. The isomorphism on maps of terms *)

  Local Notation TQ := (pi_ty QM QB (pm_ty_ext P B₂)).

  (** The map of the image of [c] in [Π(QB, QB₂[ρ⁻¹])[φ][s]], followed by [R], is [ψ⁻¹[s]],
      the map of [c] and [φ⁺⁺]. *)
  Theorem glue_pi_map {W : C} (s : hom W Γ) (c : cwf_tm M (W; ty_subst TyM s (pi_ty QM A A₂)))
    : cat_comp (ext_along M (ty_subst_comp TyM s φ QB))
        (cat_comp (pi_tm_map M QM (pm_ty_ext P B₂) (cat_comp s φ)
                     (transport (fun T => cwf_tm M (W; T)) (ty_subst_comp TyM s φ TQ)^
                        (tm_along M W (ty_subst_hom M s (tymor Γ (glue_pi_cmp_path P QM z z₂)))
                           (tm_along M W (ty_subst_hom M s (iso_mor (glue_pi_iso_m P QM z z₂)))
                              c)))).1
           (pm_pi_unrho P B B₂))
      = cat_comp (ty_subst_hom M s (iso_inv (iso_is_iso ψ))).1
          (cat_comp (pi_tm_map M QM A₂ s c).1 (glue_plus P φp A₂ B₂ z₂.2.2)).
  Proof.
    set (x1 := tm_along M W (ty_subst_hom M s (iso_mor (glue_pi_iso_m P QM z z₂))) c).
    set (t := tm_along M W (ty_subst_hom M s (tymor Γ (glue_pi_cmp_path P QM z z₂))) x1).
    (* Read [t] at [s] in [Π(QB[φ], QB₂[ρ⁻¹][φ⁺])], then back along [QB₂[κ] = QB₂[ρ⁻¹][φ⁺]]. *)
    pose proof (pi_tm_map_wk M QM φ (pm_ty_ext P B₂) s t) as wk.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) wk^ @ assoc' _ _ _ @ _).
    set (e1 := ap (fun w => ty_subst TyM w QB₂) (glue_plus_id_weaken P φ B)
               @ ty_subst_comp TyM φw (pm_rho_inv P X B) QB₂).
    assert (E : tm_along M W (ty_subst_hom M s (tymor Γ (pi_ty_subst M QM _ _ φ QB
                                                          (pm_ty_ext P B₂)))) t
                = tm_along M W (ty_subst_hom M s (tymor Γ (ap (pi_ty QM (ty_subst TyM φ QB)) e1)))
                    x1).
    { unfold t. rewrite <- (tm_along_comp M), <- (ty_subst_hom_comp M), (tymor_pp M).
      apply (ap (fun f => tm_along M W (ty_subst_hom M s f) x1)). apply (tymor_hset M). }
    rewrite E, (pi_tm_map_cod M QM e1 s x1).
    (* [Π(ψ, j)] on maps of terms, then the maps of contexts. *)
    unfold x1. rewrite (pi_iso_map M QM).
    rewrite !assoc'. apply ap. apply ap.
    exact (assoc _ _ _ @ glue_pi_map_ctx).
  Qed.

End GluePiMap.
