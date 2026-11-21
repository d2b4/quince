(** A pseudo cwf-transformation preserves evaluation. For a pseudo
    cwf-transformation [(φ, ψ)] between pseudo cwf-morphisms
    [F, G : M -> N], a morphism [s : Δ -> Γ], a type [X] over [Γ] and a
    morphism of types [f : X[s] -> Y] over [Δ], the alternative
    evaluation map [ev'(f) = e · θ^G_{X,s}[φ_Δ] · G_Δ(f)[φ_Δ] · ψ_Y⁻¹]
    goes from [GX[φ_Γ][Fs]] to [FY], with [e] the path
    [GX[φ_Γ][Fs] = GX[Gs][φ_Δ]] of the naturality of [φ]
    ([trans_subst_path]), and [ψ_X[Fs] · ev'(f) = θ^F_{X,s} · F_Δ(f)].
    It is Lemma B.2 ([pt_psi_theta]) followed by the naturality of [ψ]
    in [Y] ([pt_psi_natural]). When [M] has Π-types, [s] is the
    projection [p : Γ.A -> Γ], [X] is [Π(A,B)] and [f] is the
    evaluation map [ev_{A,B}] ([pi_ev]), this is Lemma 4.24.

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3: Lemma 4.24 (page 28), for a pseudo
    cwf-transformation [(φ, ψ)] from the term model's interpretation
    [⟦-⟧] to [F], [ev'_{A,B} ∘ T(p)(ψ_{Π(A,B)}) = ev_{A,B}], with
    [ev'_{A,B} = φ⁻¹_{Γ.A.B} ∘ F(ev_{A,B}) ∘ ρ⁻¹ ∘ θ_{Π(A,B),p} ∘ φ⁺_{Γ.A}],
    proved by Lemma B.2, the coherence of pseudo cwf-transformations and
    the naturality of [φ]. The paper remarks that the proof uses only
    general properties of pseudo cwf-transformations; it is proved here
    for any pseudo cwf-transformation between any two pseudo
    cwf-morphisms, and for any morphism of types out of a substituted
    type. Differences: [ev'] here is a morphism of types over [FΔ], not
    of contexts, so the paper's [φ⁺], [ρ⁻¹] and [φ⁻¹] are absorbed in
    the action of [G] on types ([pm_ty_hom], [ρ ∘ G(f) ∘ ρ⁻¹]) and in
    [ψ], whose context form is [φ⁺ ∘ ψ = φ ∘ ρ] ([psi_of_nat_weaken]);
    the paper's right-hand [ev_{A,B}] is the interpretation of [ev],
    here [F_Δ(ev)], with [θ^F⁻¹] composed in front of the left-hand
    side, where the paper's strict [⟦-⟧] has [θ] the identity; the path [e] is explicit; composites are in diagrammatic
    order.

    Contents:
    1. The alternative evaluation map
    2. Lemma 4.24

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPi CwFPiEval
  CwFPseudoMor CwFPseudoTrans CwFPseudoTransTheta.

Section Eval.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P Q : PseudoCwFData M N)
    `{!IsPseudoCwFMor P} `{!IsPseudoCwFMor Q} (t : PseudoCwFTrans P Q).

  Local Notation F := (pm_fun P).
  Local Notation G := (pm_fun Q).
  Local Notation φ := (pt_phi t).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory N Θ) e)).

  (** * 1. The alternative evaluation map *)

  (** [ev'(f) = e · θ^G[φ_Δ] · G_Δ(f)[φ_Δ] · ψ_Y⁻¹ : GX[φ_Γ][Fs] -> FY]. *)
  Definition pt_ev_alt {Γ Δ : C} (s : hom Δ Γ) (X : cwf_ty M Γ) {Y : cwf_ty M Δ}
    (f : ty_hom M Δ (ty_subst (cwf_ty M) s X) Y)
    : ty_hom N (F Δ) (ty_subst (cwf_ty N) (fmor F s) (ty_subst (cwf_ty N) (φ Γ) (pm_ty Q X)))
        (pm_ty P Y)
    := ty_comp N (F Δ) (tymor (F Δ) (trans_subst_path P Q t s X))
         (ty_comp N (F Δ) (ty_subst_hom N (φ Δ) (iso_mor (pm_theta Q s X)))
            (ty_comp N (F Δ) (ty_subst_hom N (φ Δ) (pm_ty_hom Q f))
               (iso_inv (iso_is_iso (pt_psi t Δ Y))))).

  Example pt_ev_alt_def {Γ Δ : C} (s : hom Δ Γ) (X : cwf_ty M Γ) {Y : cwf_ty M Δ}
    (f : ty_hom M Δ (ty_subst (cwf_ty M) s X) Y)
    : pt_ev_alt s X f
      = ty_comp N (F Δ) (tymor (F Δ) (trans_subst_path P Q t s X))
          (ty_comp N (F Δ) (ty_subst_hom N (φ Δ) (iso_mor (pm_theta Q s X)))
             (ty_comp N (F Δ) (ty_subst_hom N (φ Δ) (pm_ty_hom Q f))
                (iso_inv (iso_is_iso (pt_psi t Δ Y)))))
    := idpath.

  (** [ψ_X[Fs] · ev'(f) = θ^F_{X,s} · F_Δ(f)]. *)
  Theorem pt_psi_ev_alt {Γ Δ : C} (s : hom Δ Γ) (X : cwf_ty M Γ) {Y : cwf_ty M Δ}
    (f : ty_hom M Δ (ty_subst (cwf_ty M) s X) Y)
    : ty_comp N (F Δ) (ty_subst_hom N (fmor F s) (iso_mor (pt_psi t Γ X))) (pt_ev_alt s X f)
      = ty_comp N (F Δ) (iso_mor (pm_theta P s X)) (pm_ty_hom P f).
  Proof.
    unfold pt_ev_alt.
    set (K := ty_precategory N (F Δ)).
    change (cat_comp (A := K) (ty_subst_hom N (fmor F s) (iso_mor (pt_psi t Γ X)))
              (cat_comp (A := K) (tymor (F Δ) (trans_subst_path P Q t s X))
                 (cat_comp (A := K) (ty_subst_hom N (φ Δ) (iso_mor (pm_theta Q s X)))
                    (cat_comp (A := K) (ty_subst_hom N (φ Δ) (pm_ty_hom Q f))
                       (iso_inv (iso_is_iso (pt_psi t Δ Y))))))
            = cat_comp (A := K) (iso_mor (pm_theta P s X)) (pm_ty_hom P f)).
    rewrite !(assoc (A := K)).
    (* Lemma B.2: [ψ_X[Fs] · e · θ^G[φ_Δ] = θ^F · ψ_{X[s]}]. *)
    pose proof (pt_psi_theta P Q t s X) as h1.
    change (cat_comp (A := K) (iso_mor (pm_theta P s X)) (iso_mor (pt_psi t Δ (ty_subst (cwf_ty M) s X)))
            = cat_comp (A := K)
                (cat_comp (A := K) (ty_subst_hom N (fmor F s) (iso_mor (pt_psi t Γ X)))
                   (tymor (F Δ) (trans_subst_path P Q t s X)))
                (ty_subst_hom N (φ Δ) (iso_mor (pm_theta Q s X)))) in h1.
    rewrite <- h1.
    (* [ψ] natural in [Y]: [ψ_{X[s]} · G_Δ(f)[φ_Δ] = F_Δ(f) · ψ_Y]. *)
    pose proof (pt_psi_natural P Q t f) as h2.
    change (cat_comp (A := K) (pm_ty_hom P f) (iso_mor (pt_psi t Δ Y))
            = cat_comp (A := K) (iso_mor (pt_psi t Δ (ty_subst (cwf_ty M) s X)))
                (ty_subst_hom N (φ Δ) (pm_ty_hom Q f))) in h2.
    rewrite (assoc' (A := K) (iso_mor (pm_theta P s X))), <- h2.
    rewrite !(assoc' (A := K)), (iso_sect (iso_is_iso (pt_psi t Δ Y))), (id_right (A := K)).
    reflexivity.
  Qed.

  (** * 2. Lemma 4.24 *)

  Section Pi.

    Context (PS : PiStr M) {Γ : C} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)).

    Local Notation Π := (pi_ty PS A B).
    Local Notation pA := (cwf_p M Γ A).

    (** Lemma 4.24: [θ^F⁻¹ · ψ_Π[Fp] · ev' = F(ev)] over [F(Γ.A)]. *)
    Theorem pt_psi_ev
      : ty_comp N (F (cwf_ext M Γ A)) (iso_inv (iso_is_iso (pm_theta P pA Π)))
          (ty_comp N (F (cwf_ext M Γ A)) (ty_subst_hom N (fmor F pA) (iso_mor (pt_psi t Γ Π)))
             (pt_ev_alt pA Π (pi_ev M PS A B)))
        = pm_ty_hom P (pi_ev M PS A B).
    Proof.
      rewrite (pt_psi_ev_alt pA Π (pi_ev M PS A B)).
      set (K := ty_precategory N (F (cwf_ext M Γ A))).
      change (cat_comp (A := K) (iso_inv (iso_is_iso (pm_theta P pA Π)))
                (cat_comp (A := K) (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B)))
              = pm_ty_hom P (pi_ev M PS A B)).
      rewrite (assoc (A := K)).
      rewrite (iso_retr (iso_is_iso (pm_theta P pA Π))). exact (id_left (A := K) _).
    Qed.

  End Pi.

End Eval.
