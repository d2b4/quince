(** The Π case of the uniqueness of 2-cells. For pseudo cwf-morphisms
    [F, G : M -> N] and pseudo cwf-transformations [s, t : F ⇒ G], the
    same [φ] at [Γ] and [Γ.X] gives the same [ψ_X], up to the path
    [GX[φ^s_Γ] = GX[φ^t_Γ]] ([pt_psi_agree]); conversely the same [φ] at
    [Γ] and the same [ψ_X] give the same [φ] at [Γ.X]
    ([pt_phi_ext_agree]). The same [φ] at [Γ], [Δ] and [Δ.Y] gives the
    same alternative evaluation map [ev'] of [CwFPseudoTransEval]
    ([pt_ev_alt_agree]). When [F] is the pseudo morphism of a strict
    cwf-morphism preserving Π-types, the same [φ] at [Γ], [Γ.A] and
    [Γ.A.B] gives the same [ψ_{Π(A,B)}] ([pt_psi_pi_agree]), by Lemma
    4.23 for [F(Π(A,B))] ([cm_pi_ev_endo_id]) applied to
    [ψ^s · ψ^t⁻¹] and Lemma 4.24 ([pt_psi_ev]) for both; hence the same
    [φ] at [Γ.Π(A,B)] ([pt_phi_pi_agree]).

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3, section 4.4.2 (page 28): "Using
    that both [ψ_{Π(A,B)}] and [ψ'_{Π(A,B)}] satisfy the property above
    [Lemma 4.24], their equality follows easily", by
    [ev_{A,B} ∘ T(p)(ψ⁻¹_{Π(A,B)}) ∘ T(p)(ψ'_{Π(A,B)}) = ev_{A,B}] and
    Lemma 4.23. Differences: the paper's [ev'] is written with one [φ]
    and the step uses that the two transformations agree on the smaller
    contexts, left implicit in its induction; here that agreement is the
    hypothesis, as paths of [φ] at [Γ], [Γ.A] and [Γ.A.B], with the
    paths of types they induce explicit. The source is the pseudo
    morphism of any strict Π-preserving cwf-morphism, not only the
    term model's interpretation [⟦-⟧]. The paper applies Lemma 4.23 to
    [ψ⁻¹ ∘ ψ']; here to [ψ^s · ψ^t⁻¹], in diagrammatic order.

    Contents:
    1. Paths of substitutions
    2. [ψ] and [φ] at an extension
    3. The alternative evaluation map at the same [φ]
    4. The Π case

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPi CwFPiEval CwFMorphism
  CwFMorPi CwFPseudoMor CwFMorPseudo CwFPseudoTrans CwFPseudoTransEval
  CwFMorPiEval.

(** * 1. Paths of substitutions *)

Section Along.

  Context `{Funext} {D : PreCategory} {N : CwF D}.

  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).
  Local Notation sub w Y := (ty_subst (cwf_ty N) w Y).

  (** The path [Y[w] = Y[w']] of a path [w = w'] of morphisms. *)
  Definition subst_along {Θ Ξ : D} {w w' : hom Θ Ξ} (r : w = w') (Y : cwf_ty N Ξ)
    : sub w Y = sub w' Y
    := ap (fun x => sub x Y) r.

  Example subst_along_idpath {Θ Ξ : D} (w : hom Θ Ξ) (Y : cwf_ty N Ξ)
    : subst_along (idpath w) Y = idpath := idpath.

  Lemma tymor_subst_along_weaken {Θ Ξ : D} {w w' : hom Θ Ξ} (r : w = w') (Y : cwf_ty N Ξ)
    : cat_comp (tymor Θ (subst_along r Y)).1 (cwf_weaken N w' Y) = cwf_weaken N w Y.
  Proof. destruct r. exact (id_left _). Qed.

End Along.

(** * 2. [ψ] and [φ] at an extension *)

Section Agree.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P Q : PseudoCwFData M N)
    (s t : PseudoCwFTrans P Q).

  Local Notation F := (pm_fun P).
  Local Notation G := (pm_fun Q).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).
  Local Notation sub w Y := (ty_subst (cwf_ty N) w Y).

  (** The same [φ] at [Γ] and [Γ.X] gives the same [ψ_X]. *)
  Theorem pt_psi_agree {Γ : C} (X : cwf_ty M Γ) (eΓ : pt_phi s Γ = pt_phi t Γ)
    (eX : pt_phi s (cwf_ext M Γ X) = pt_phi t (cwf_ext M Γ X))
    : ty_comp N (F Γ) (iso_mor (pt_psi s Γ X)) (tymor (F Γ) (subst_along eΓ (pm_ty Q X)))
      = iso_mor (pt_psi t Γ X).
  Proof.
    rewrite (pt_psi_of_nat P Q t). apply ext_over_restrict_unique.
    change (cat_comp (cat_comp (iso_mor (pt_psi s Γ X)).1
                        (tymor (F Γ) (subst_along eΓ (pm_ty Q X))).1)
              (cwf_weaken N (pt_phi t Γ) (pm_ty Q X))
            = (nat_ext_over P Q (pt_phi t) Γ X).1).
    rewrite assoc', tymor_subst_along_weaken.
    rewrite (pt_psi_of_nat P Q s), psi_of_nat_weaken, eX. reflexivity.
  Qed.

  (** Conversely, the same [φ] at [Γ] and the same [ψ_X] give the same [φ] at [Γ.X]. *)
  Theorem pt_phi_ext_agree {Γ : C} (X : cwf_ty M Γ) (eΓ : pt_phi s Γ = pt_phi t Γ)
    (eψ : ty_comp N (F Γ) (iso_mor (pt_psi s Γ X)) (tymor (F Γ) (subst_along eΓ (pm_ty Q X)))
          = iso_mor (pt_psi t Γ X))
    : pt_phi s (cwf_ext M Γ X) = pt_phi t (cwf_ext M Γ X).
  Proof.
    rewrite (pt_coh s Γ X), (pt_coh t Γ X), <- eψ, !assoc'.
    do 2 apply ap. symmetry. rewrite assoc, tymor_subst_along_weaken. reflexivity.
  Qed.

End Agree.

(** * 3. The alternative evaluation map at the same [φ] *)

Section Ev.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P Q : PseudoCwFData M N)
    `{!IsPseudoCwFMor P} `{!IsPseudoCwFMor Q}.

  Local Notation F := (pm_fun P).
  Local Notation G := (pm_fun Q).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).
  Local Notation sub w Y := (ty_subst (cwf_ty N) w Y).
  Local Notation TyIso Θ := (Iso (C := ty_precategory N Θ)).

  (** [ev'] read from [φ_Γ], [φ_Δ] and [ψ_Y] alone, along paths of them. *)
  Lemma ev_alt_along {Γ Δ : C} (u : hom Δ Γ) (X : cwf_ty M Γ) {Y : cwf_ty M Δ}
    (f : ty_hom M Δ (ty_subst (cwf_ty M) u X) Y)
    {a a' : hom (F Γ) (G Γ)} (r : a = a') {b b' : hom (F Δ) (G Δ)} (r' : b = b')
    (e : sub (fmor F u) (sub a (pm_ty Q X)) = sub b (sub (fmor G u) (pm_ty Q X)))
    (e' : sub (fmor F u) (sub a' (pm_ty Q X)) = sub b' (sub (fmor G u) (pm_ty Q X)))
    (ψ : TyIso (F Δ) (pm_ty P Y) (sub b (pm_ty Q Y)))
    (ψ' : TyIso (F Δ) (pm_ty P Y) (sub b' (pm_ty Q Y)))
    (hψ : ty_comp N (F Δ) (iso_mor ψ) (tymor (F Δ) (subst_along r' (pm_ty Q Y))) = iso_mor ψ')
    : ty_comp N (F Δ) (ty_subst_hom N (fmor F u) (tymor (F Γ) (subst_along r (pm_ty Q X))))
        (ty_comp N (F Δ) (tymor (F Δ) e')
           (ty_comp N (F Δ) (ty_subst_hom N b' (iso_mor (pm_theta Q u X)))
              (ty_comp N (F Δ) (ty_subst_hom N b' (pm_ty_hom Q f)) (iso_inv (iso_is_iso ψ')))))
      = ty_comp N (F Δ) (tymor (F Δ) e)
          (ty_comp N (F Δ) (ty_subst_hom N b (iso_mor (pm_theta Q u X)))
             (ty_comp N (F Δ) (ty_subst_hom N b (pm_ty_hom Q f)) (iso_inv (iso_is_iso ψ)))).
  Proof.
    destruct r, r'. destruct (path_ishprop e e').
    assert (k : ψ = ψ').
    { apply path_iso. exact ((id_right (A := ty_precategory N (F Δ)) _)^ @ hψ). }
    destruct k.
    change (tymor (F Γ) (subst_along (idpath a) (pm_ty Q X)))
      with (ty_id N (F Γ) (sub a (pm_ty Q X))).
    rewrite ty_subst_hom_id. exact (id_left (A := ty_precategory N (F Δ)) _).
  Qed.

  (** The same [φ] at [Γ], [Δ] and [Δ.Y] gives the same [ev'], up to the path of [φ_Γ]. *)
  Theorem pt_ev_alt_agree (s t : PseudoCwFTrans P Q) {Γ Δ : C} (u : hom Δ Γ) (X : cwf_ty M Γ)
    {Y : cwf_ty M Δ} (f : ty_hom M Δ (ty_subst (cwf_ty M) u X) Y)
    (eΓ : pt_phi s Γ = pt_phi t Γ) (eΔ : pt_phi s Δ = pt_phi t Δ)
    (eY : pt_phi s (cwf_ext M Δ Y) = pt_phi t (cwf_ext M Δ Y))
    : ty_comp N (F Δ) (ty_subst_hom N (fmor F u) (tymor (F Γ) (subst_along eΓ (pm_ty Q X))))
        (pt_ev_alt P Q t u X f)
      = pt_ev_alt P Q s u X f.
  Proof.
    exact (ev_alt_along u X f eΓ eΔ _ _ (pt_psi s Δ Y) (pt_psi t Δ Y)
             (pt_psi_agree P Q s t Y eΔ eY)).
  Qed.

End Ev.

(** * 4. The Π case *)

Section Pi.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (G0 : CwFMor M N)
    {PS : PiStr M} {PS' : PiStr N} (h : PreservesPi G0 PS PS')
    (Q : PseudoCwFData M N) `{!IsPseudoCwFMor Q}
    (s t : PseudoCwFTrans (cm_pseudo_data G0) Q).

  Local Notation P := (cm_pseudo_data G0).
  Local Notation F := (pm_fun P).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).

  Context {Γ : C} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)).

  Local Notation Π := (pi_ty PS A B).
  Local Notation pA := (cwf_p M Γ A).

  (** The same [φ] at [Γ], [Γ.A] and [Γ.A.B] gives the same [ψ_{Π(A,B)}]. *)
  Theorem pt_psi_pi_agree (eΓ : pt_phi s Γ = pt_phi t Γ)
    (eA : pt_phi s (cwf_ext M Γ A) = pt_phi t (cwf_ext M Γ A))
    (eB : pt_phi s (cwf_ext M (cwf_ext M Γ A) B) = pt_phi t (cwf_ext M (cwf_ext M Γ A) B))
    : ty_comp N (F Γ) (iso_mor (pt_psi s Γ Π)) (tymor (F Γ) (subst_along eΓ (pm_ty Q Π)))
      = iso_mor (pt_psi t Γ Π).
  Proof.
    set (K := ty_precategory N (F Γ)).
    set (τ := tymor (F Γ) (subst_along eΓ (pm_ty Q Π))).
    set (g := cat_comp (A := K) (cat_comp (A := K) (iso_mor (pt_psi s Γ Π)) τ)
                (iso_inv (iso_is_iso (pt_psi t Γ Π)))).
    (* Lemma 4.23 for [g = ψ_s · τ · ψ_t⁻¹]. *)
    assert (hg : g = ty_id N (F Γ) (cm_ty G0 Π)).
    { apply (cm_pi_ev_endo_id G0 h A B g).
      refine (_ @ pt_psi_ev P Q s PS A B). apply ap.
      (* Lemma 4.24 for [t], then [ev'_s = τ[Fp] · ev'_t]. *)
      rewrite <- (pt_psi_ev_alt P Q t pA Π (pi_ev M PS A B)).
      rewrite <- (pt_ev_alt_agree P Q s t pA Π (pi_ev M PS A B) eΓ eA eB).
      set (KA := ty_precategory N (F (cwf_ext M Γ A))).
      refine (assoc (A := KA) _ _ _ @ _ @ (assoc (A := KA) _ _ _)^).
      apply (ap (fun x => cat_comp (A := KA) x _)).
      refine ((ty_subst_hom_comp N _ _ _)^ @ _ @ ty_subst_hom_comp N _ _ _). apply ap.
      change (cat_comp (A := K) g (iso_mor (pt_psi t Γ Π))
              = cat_comp (A := K) (iso_mor (pt_psi s Γ Π)) τ).
      unfold g. rewrite (assoc' (A := K)), (iso_retr (iso_is_iso (pt_psi t Γ Π))).
      exact (id_right (A := K) _). }
    change (g = cat_id (A := K) _) in hg. unfold g in hg.
    refine ((id_right (A := K) _)^ @ _).
    rewrite <- (iso_retr (iso_is_iso (pt_psi t Γ Π))), (assoc (A := K)), hg.
    exact (id_left (A := K) _).
  Qed.

  (** Hence the same [φ] at [Γ.Π(A,B)]. *)
  Theorem pt_phi_pi_agree (eΓ : pt_phi s Γ = pt_phi t Γ)
    (eA : pt_phi s (cwf_ext M Γ A) = pt_phi t (cwf_ext M Γ A))
    (eB : pt_phi s (cwf_ext M (cwf_ext M Γ A) B) = pt_phi t (cwf_ext M (cwf_ext M Γ A) B))
    : pt_phi s (cwf_ext M Γ Π) = pt_phi t (cwf_ext M Γ Π).
  Proof. exact (pt_phi_ext_agree P Q s t Π eΓ (pt_psi_pi_agree eΓ eA eB)). Qed.

End Pi.
