(** The remaining cases of the uniqueness of 2-cells. For pseudo
    cwf-morphisms [F, G : M -> N] and pseudo cwf-transformations
    [s, t : F ⇒ G]: [φ^s_1 = φ^t_1], both being morphisms into
    [G1 ≅ 1] ([pt_phi_empty_agree]); the same [φ] at [Γ] and [Δ] and
    the same [ψ_X] give the same [ψ_{X[u]}], by Lemma B.2
    ([pt_psi_subst_agree]); the same [φ] at [Γ.A.B] gives the same [φ]
    at [Γ.Σ(A,B)], a retract of [Γ.A.B] ([pt_phi_sigma_agree]), hence
    the same [ψ_{Σ(A,B)}] ([pt_psi_sigma_agree]); [ψ] agrees at the unit
    type and at identity types, since there is at most one morphism of
    types into a type isomorphic to either ([pt_psi_unit_agree],
    [pt_psi_id_agree]); and two 2-cells of cwfs with a base type agree at
    [ψ_o], which the condition [PseudoTransBase] fixes
    ([pt_psi_base_agree]). The context extension case is
    [pt_phi_ext_agree] of [CwFPseudoTransPi], and the Π case is
    [pt_psi_pi_agree] there. In each, [ψ^s] is compared with [ψ^t] along
    the path [GX[φ^s_Γ] = GX[φ^t_Γ]] of the given path of [φ].

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3: section 3.4.2 (page 14), the empty
    context ("a unique morphism between the terminal objects"), context
    extension, type substitution ("By Lemma B.2") and the base type
    ("[ψ'_o = α_F⁻¹]"); section 4.4.2 (page 27), the unit type ("Since
    [1.N₁ ≅ 1], uniqueness follows from the terminal object universal
    property"), identity types ("there is at most one morphism between
    two identity types") and Σ-types ("By naturality of [φ']",
    [φ'_{Γ.Σ(A,B)} = F(χ⁻¹) ∘ φ'_{Γ.A.B} ∘ χ]). Differences: the paper
    runs these cases inside an induction over the term model's
    derivations, with the source the strict interpretation [⟦-⟧]; here
    each is a lemma about any two pseudo cwf-transformations between
    any two pseudo cwf-morphisms, with the inductive hypotheses as
    explicit paths. The unit and identity cases use only that the
    target [G] preserves the structure, by morphisms of types into
    [1_{FΓ}] and [I(A, a, a')] being unique; the paper's base condition
    is [PseudoTransBase]. Composites are in diagrammatic order.

    Contents:
    1. Morphisms of types into a retract of a proposition
    2. Two transformations on each case

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFUnit CwFIdentity CwFSigma
  CwFSigmaExt CwFPseudoMor CwFPseudoPreserves CwFPseudoTrans CwFPseudoTransTheta
  CwFPseudoTransPi.

(** * 1. Morphisms of types into a retract of a proposition *)

Section Retract.

  Context `{Funext} {D : PreCategory} (N : CwF D).

  Local Notation K Θ := (ty_precategory N Θ).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).

  (** [w(i) · w(i⁻¹) = id] for an isomorphism [i] of types. *)
  Lemma ty_subst_hom_sect {Θ Ξ : D} (w : hom Θ Ξ) {Y Y' : cwf_ty N Ξ} (i : Iso (C := K Ξ) Y Y')
    : ty_comp N Θ (ty_subst_hom N w (iso_mor i)) (ty_subst_hom N w (iso_inv (iso_is_iso i)))
      = ty_id N Θ (ty_subst (cwf_ty N) w Y).
  Proof.
    rewrite <- ty_subst_hom_comp.
    exact (ap (ty_subst_hom N w) (iso_sect (iso_is_iso i)) @ ty_subst_hom_id N w Y).
  Qed.

  (** Morphisms into a retract of a type with at most one morphism into it. *)
  Lemma ty_hom_retract_hprop {Θ : D} {Z Y Y' : cwf_ty N Θ} (i : ty_hom N Θ Y Y')
    (j : ty_hom N Θ Y' Y) (hij : ty_comp N Θ i j = ty_id N Θ Y)
    (hY' : IsHProp (ty_hom N Θ Z Y'))
    : IsHProp (ty_hom N Θ Z Y).
  Proof.
    apply hprop_allpath. intros f g.
    refine ((id_right (A := K Θ) f)^ @ _ @ id_right (A := K Θ) g).
    change (cat_comp (A := K Θ) i j = cat_id (A := K Θ) Y) in hij.
    rewrite <- hij, !(assoc (A := K Θ)).
    apply (ap (fun x => cat_comp (A := K Θ) x j)). apply path_ishprop.
  Qed.

  (** At most one morphism of types into [1]. *)
  Lemma ty_hom_unit_hprop (U' : UnitStr N) {Θ : D} (Z : cwf_ty N Θ)
    : IsHProp (ty_hom N Θ Z (unit_ty U' Θ)).
  Proof.
    refine (istrunc_equiv_istrunc _ (equiv_inverse (ty_hom_tm N Θ Z (unit_ty U' Θ)))).
    rewrite (unit_ty_subst U' (cwf_p N Θ Z)).
    pose proof (unit_tm_contr U' (cwf_ext N Θ Z)). exact _.
  Qed.

  (** At most one morphism of types into [I(A, a, a')]. *)
  Lemma ty_hom_id_hprop (J' : IdStr N) {Θ : D} (Z : cwf_ty N Θ) (A : cwf_ty N Θ)
    (a a' : cwf_tm N (Θ; A))
    : IsHProp (ty_hom N Θ Z (id_ty J' A a a')).
  Proof.
    refine (istrunc_equiv_istrunc _ (equiv_inverse (ty_hom_tm N Θ Z (id_ty J' A a a')))).
    rewrite (id_ty_subst J' (cwf_p N Θ Z) A a a'). exact _.
  Qed.

  (** A morphism into [Y[a]] read from its composite with an isomorphism, along [a = a']. *)
  Lemma cancel_along {Θ Ξ : D} {a a' : hom Θ Ξ} (r : a = a') {Y Y' : cwf_ty N Ξ}
    (i : Iso (C := K Ξ) Y Y') {Z W : cwf_ty N Θ} (c : ty_hom N Θ Z W)
    (e : W = ty_subst (cwf_ty N) a Y') (e' : W = ty_subst (cwf_ty N) a' Y')
    (ψ : ty_hom N Θ Z (ty_subst (cwf_ty N) a Y)) (ψ' : ty_hom N Θ Z (ty_subst (cwf_ty N) a' Y))
    (h : ty_comp N Θ ψ (ty_subst_hom N a (iso_mor i)) = ty_comp N Θ c (tymor Θ e))
    (h' : ty_comp N Θ ψ' (ty_subst_hom N a' (iso_mor i)) = ty_comp N Θ c (tymor Θ e'))
    : ty_comp N Θ ψ (tymor Θ (subst_along r Y)) = ψ'.
  Proof.
    destruct r, (path_ishprop e e').
    refine (id_right (A := K Θ) ψ @ _).
    pose proof (ty_subst_hom_sect a i) as k.
    change (cat_comp (A := K Θ) (ty_subst_hom N a (iso_mor i))
              (ty_subst_hom N a (iso_inv (iso_is_iso i))) = cat_id (A := K Θ) _) in k.
    refine ((id_right (A := K Θ) ψ)^ @ _ @ id_right (A := K Θ) ψ').
    rewrite <- k, !(assoc (A := K Θ)).
    apply (ap (fun x => cat_comp (A := K Θ) x _)). exact (h @ h'^).
  Qed.

End Retract.

(** * 2. Two transformations on each case *)

Section Unique.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P Q : PseudoCwFData M N)
    `{!IsPseudoCwFMor P} `{!IsPseudoCwFMor Q} (s t : PseudoCwFTrans P Q).

  Local Notation F := (pm_fun P).
  Local Notation G := (pm_fun Q).
  Local Notation K Θ := (ty_precategory N Θ).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).
  Local Notation sub w Y := (ty_subst (cwf_ty N) w Y).
  Local Notation one := (cwf_empty M).

  (** The empty context: [φ_1] is a morphism into [G1 ≅ 1]. *)
  Theorem pt_phi_empty_agree : pt_phi s one = pt_phi t one.
  Proof.
    refine ((id_right _)^ @ _ @ id_right _).
    rewrite <- (iso_retr (iso_is_iso (pm_bang Q))), !assoc.
    apply (ap (fun x => cat_comp x _)).
    exact (cwf_bang_unique N _ @ (cwf_bang_unique N _)^).
  Qed.

  (** A retract: [φ_Y = F(χ') · φ_X · G(χ)] for [χ' · χ = id]. *)
  Lemma pt_phi_retract_agree {X Y : C} (χ : hom X Y) (χ' : hom Y X)
    (hχ : cat_comp χ' χ = cat_id Y) (eX : pt_phi s X = pt_phi t X)
    : pt_phi s Y = pt_phi t Y.
  Proof.
    assert (k : forall φ : NatTrans F G, φ Y = cat_comp (cat_comp (fmor F χ') (φ X)) (fmor G χ)).
    { intro φ. rewrite assoc', <- (nt_natural φ χ), assoc, <- fmor_comp, hχ, fmor_id.
      exact (id_left _)^. }
    rewrite (k (pt_phi s)), (k (pt_phi t)), eX. reflexivity.
  Qed.

  (** Σ-types: [Γ.Σ(A, B)] is a retract of [Γ.A.B]. *)
  Theorem pt_phi_sigma_agree (S : SigmaStr M) {Γ : C} (A : cwf_ty M Γ)
    (B : cwf_ty M (cwf_ext M Γ A))
    (eB : pt_phi s (cwf_ext M (cwf_ext M Γ A) B) = pt_phi t (cwf_ext M (cwf_ext M Γ A) B))
    : pt_phi s (cwf_ext M Γ (sig_ty S A B)) = pt_phi t (cwf_ext M Γ (sig_ty S A B)).
  Proof.
    exact (pt_phi_retract_agree (sext_to M S A B) (sext_from M S A B) (sext_from_to M S A B) eB).
  Qed.

  Theorem pt_psi_sigma_agree (S : SigmaStr M) {Γ : C} (A : cwf_ty M Γ)
    (B : cwf_ty M (cwf_ext M Γ A)) (eΓ : pt_phi s Γ = pt_phi t Γ)
    (eB : pt_phi s (cwf_ext M (cwf_ext M Γ A) B) = pt_phi t (cwf_ext M (cwf_ext M Γ A) B))
    : ty_comp N (F Γ) (iso_mor (pt_psi s Γ (sig_ty S A B)))
        (tymor (F Γ) (subst_along eΓ (pm_ty Q (sig_ty S A B))))
      = iso_mor (pt_psi t Γ (sig_ty S A B)).
  Proof. exact (pt_psi_agree P Q s t _ eΓ (pt_phi_sigma_agree S A B eB)). Qed.

  (** Type substitution: [ψ_{X[u]}] read from [ψ_X] by Lemma B.2, along paths. *)
  Lemma psi_subst_along {Γ Δ : C} (u : hom Δ Γ) (X : cwf_ty M Γ)
    {a a' : hom (F Γ) (G Γ)} (r : a = a') {b b' : hom (F Δ) (G Δ)} (r' : b = b')
    (e : sub (fmor F u) (sub a (pm_ty Q X)) = sub b (sub (fmor G u) (pm_ty Q X)))
    (e' : sub (fmor F u) (sub a' (pm_ty Q X)) = sub b' (sub (fmor G u) (pm_ty Q X)))
    (ψ : ty_hom N (F Γ) (pm_ty P X) (sub a (pm_ty Q X)))
    (ψ' : ty_hom N (F Γ) (pm_ty P X) (sub a' (pm_ty Q X)))
    (hψ : ty_comp N (F Γ) ψ (tymor (F Γ) (subst_along r (pm_ty Q X))) = ψ')
    : ty_comp N (F Δ)
        (ty_comp N (F Δ) (ty_comp N (F Δ) (ty_subst_hom N (fmor F u) ψ) (tymor (F Δ) e))
           (ty_subst_hom N b (iso_mor (pm_theta Q u X))))
        (tymor (F Δ) (subst_along r' (pm_ty Q (ty_subst (cwf_ty M) u X))))
      = ty_comp N (F Δ) (ty_comp N (F Δ) (ty_subst_hom N (fmor F u) ψ') (tymor (F Δ) e'))
          (ty_subst_hom N b' (iso_mor (pm_theta Q u X))).
  Proof.
    destruct r, r', hψ, (path_ishprop e e').
    exact (id_right (A := K (F Δ)) _
           @ ap (fun x => ty_comp N (F Δ) (ty_comp N (F Δ) (ty_subst_hom N (fmor F u) x)
                                             (tymor (F Δ) e))
                            (ty_subst_hom N b (iso_mor (pm_theta Q u X))))
               (id_right (A := K (F Γ)) ψ)^).
  Qed.

  Theorem pt_psi_subst_agree {Γ Δ : C} (u : hom Δ Γ) (X : cwf_ty M Γ)
    (eΓ : pt_phi s Γ = pt_phi t Γ) (eΔ : pt_phi s Δ = pt_phi t Δ)
    (eX : ty_comp N (F Γ) (iso_mor (pt_psi s Γ X)) (tymor (F Γ) (subst_along eΓ (pm_ty Q X)))
          = iso_mor (pt_psi t Γ X))
    : ty_comp N (F Δ) (iso_mor (pt_psi s Δ (ty_subst (cwf_ty M) u X)))
        (tymor (F Δ) (subst_along eΔ (pm_ty Q (ty_subst (cwf_ty M) u X))))
      = iso_mor (pt_psi t Δ (ty_subst (cwf_ty M) u X)).
  Proof.
    set (KD := K (F Δ)).
    set (θ := pm_theta P u X).
    (* Cancel [θ^F], then Lemma B.2 for [s] and [t]. *)
    refine ((id_left (A := KD) _)^ @ _ @ id_left (A := KD) _).
    rewrite <- (iso_retr (iso_is_iso θ)), !(assoc' (A := KD)). apply ap.
    change (cat_comp (A := KD) (iso_mor θ)
              (cat_comp (A := KD) (iso_mor (pt_psi s Δ (ty_subst (cwf_ty M) u X)))
                 (tymor (F Δ) (subst_along eΔ (pm_ty Q (ty_subst (cwf_ty M) u X)))))
            = cat_comp (A := KD) (iso_mor θ) (iso_mor (pt_psi t Δ (ty_subst (cwf_ty M) u X)))).
    rewrite (assoc (A := KD)). unfold θ.
    refine (ap (fun x => cat_comp (A := KD) x _) (pt_psi_theta P Q s u X) @ _
            @ (pt_psi_theta P Q t u X)^).
    exact (psi_subst_along u X eΓ eΔ _ _ _ _ eX).
  Qed.

  Theorem pt_psi_unit_agree (U : UnitStr M) (U' : UnitStr N) (hQ : PseudoPreservesUnit Q U U')
    {Γ : C} (eΓ : pt_phi s Γ = pt_phi t Γ)
    : ty_comp N (F Γ) (iso_mor (pt_psi s Γ (unit_ty U Γ)))
        (tymor (F Γ) (subst_along eΓ (pm_ty Q (unit_ty U Γ))))
      = iso_mor (pt_psi t Γ (unit_ty U Γ)).
  Proof.
    refine (@path_ishprop _ _ _ _).
    refine (ty_hom_retract_hprop N _ _ (ty_subst_hom_sect N (pt_phi t Γ) (hQ Γ)) _).
    rewrite (unit_ty_subst U' (pt_phi t Γ)). exact (ty_hom_unit_hprop N U' _).
  Qed.

  Theorem pt_psi_id_agree (J : IdStr M) (J' : IdStr N) (hQ : PseudoPreservesId Q J J')
    {Γ : C} (A : cwf_ty M Γ) (a a' : cwf_tm M (Γ; A)) (eΓ : pt_phi s Γ = pt_phi t Γ)
    : ty_comp N (F Γ) (iso_mor (pt_psi s Γ (id_ty J A a a')))
        (tymor (F Γ) (subst_along eΓ (pm_ty Q (id_ty J A a a'))))
      = iso_mor (pt_psi t Γ (id_ty J A a a')).
  Proof.
    refine (@path_ishprop _ _ _ _).
    refine (ty_hom_retract_hprop N _ _ (ty_subst_hom_sect N (pt_phi t Γ) (hQ Γ A a a')) _).
    rewrite (id_ty_subst J' (pt_phi t Γ)). exact (ty_hom_id_hprop N J' _ _ _ _).
  Qed.

  (** The base type: [ψ_o] is fixed by the condition on 2-cells of [CwF^o]. *)
  Theorem pt_psi_base_agree (ob : cwf_ty M one) (ob' : cwf_ty N (cwf_empty N))
    (hP : PseudoPreservesBase P ob ob') (hQ : PseudoPreservesBase Q ob ob')
    (bs : PseudoTransBase ob ob' hP hQ s) (bt : PseudoTransBase ob ob' hP hQ t)
    (e1 : pt_phi s one = pt_phi t one)
    : ty_comp N (F one) (iso_mor (pt_psi s one ob)) (tymor (F one) (subst_along e1 (pm_ty Q ob)))
      = iso_mor (pt_psi t one ob).
  Proof. exact (cancel_along N e1 hQ (iso_mor hP) _ _ _ _ bs bt). Qed.

End Unique.
