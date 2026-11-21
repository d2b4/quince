(** A pseudo cwf-morphism on a weakening. For a pseudo cwf-morphism
    [F] and [s : Δ -> Γ] with [A] over [Γ], the image of the weakening
    [s⁺ = ⟨p · s, q⟩ : Δ · A[s] -> Γ · A] is
    [F(s⁺) · ρ = ρ · θ⁻¹ · (Fs)⁺], in diagrammatic order. Since the
    weakening square is a pullback and [ρ] and [θ] are isomorphisms,
    [θ_{A,s}] is then the only morphism of types over [FΔ] with
    [θ · ρ⁻¹ · F(s⁺) · ρ = (Fs)⁺].

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3: Lemma A.3 (page 31),
    [F(⟨δp, q⟩) = ρ⁻¹_{Γ,A} ⟨F(δ)p, q⟩ θ⁻¹_{A,δ} ρ_{Δ,A[δ]}], which the
    paper takes from Clairambault and Dybjer's Lemma A.2 without proof,
    and Lemma 4.20 (page 22), that [θ_{A,γ}] is the only type morphism
    making that square commute. The proof here goes through
    [pm_pair_rho] of [CwFPseudoSigmaTm], the paper's Proposition A.2,
    and the composition law of [θ].

    Contents:
    1. The image of a weakening
    2. [θ] characterised by it

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import NaturalModelCwF CwF CwFWeaken CwFTypeCat CwFTySubst
  CwFPseudoMor CwFPseudoPreserves CwFPseudoSigmaTm.

(** * 1. The image of a weakening *)

(** [⟨u, c⟩ · f = ⟨u, f[u](c)⟩] for a morphism of types [f]. *)
Lemma cwf_pair_ty_hom `{Funext} {C : PreCategory} (M : CwF C) {Ξ Θ : C} {X Y : cwf_ty M Ξ}
  (f : ty_hom M Ξ X Y) (u : hom Θ Ξ) (c : cwf_tm M (Θ; ty_subst (cwf_ty M) u X))
  : cat_comp (cwf_pair M u c) f.1
    = cwf_pair M u (tm_along M Θ (ty_subst_hom M u f) c).
Proof.
  refine (ap (fun w => cat_comp w _) (cwf_inst_weaken M u c)^ @ _).
  refine (assoc' _ _ _ @ ap (cat_comp _) (ty_subst_hom_weaken M u f)^ @ assoc _ _ _ @ _).
  refine (ap (fun w => cat_comp w _) (tm_along_inst M _ c)^ @ _).
  exact (cwf_inst_weaken M u _).
Qed.

Section Weaken.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{!IsPseudoCwFMor P}.

  Local Notation F := (pm_fun P).

  (** [F(s⁺) · ρ_{Γ,A} = ρ_{Δ,A[s]} · θ_{A,s}⁻¹ · (Fs)⁺]. *)
  Theorem pm_weaken_rho {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : cat_comp (fmor F (cwf_weaken M s A)) (iso_mor (pm_rho P Γ A))
      = cat_comp (cat_comp (iso_mor (pm_rho P Δ (ty_subst (cwf_ty M) s A)))
                   (iso_inv (iso_is_iso (pm_theta P s A))).1)
          (cwf_weaken N (fmor F s) (pm_ty P A)).
  Proof.
    apply (path_cwf_ext N).
    - rewrite !assoc'. rewrite (cwf_p_weaken N), (pm_rho_p P).
      rewrite <- (fmor_comp F), (cwf_p_weaken M), (fmor_comp F).
      rewrite !assoc. apply (ap (fun w => cat_comp w _)).
      rewrite assoc', ((iso_inv (iso_is_iso (pm_theta P s A))).2). exact (pm_rho_p P _ _)^.
    - set (p := cwf_p M Δ (ty_subst (cwf_ty M) s A)).
      rewrite (cwf_ext_tm_weaken_comp N).
      refine (ap (cwf_ext_tm N) (pm_pair_rho P (cat_comp p s) _) @ _).
      change (iso_mor (pm_rho P Δ (ty_subst (cwf_ty M) s A)))
        with (cwf_pair N (fmor F p)
                ((ty_iso_tm N _ (pm_theta P p (ty_subst (cwf_ty M) s A)))^-1
                   (pm_tm P (cwf_q M Δ (ty_subst (cwf_ty M) s A))))).
      rewrite (cwf_pair_ty_hom N). rewrite !(cwf_ext_tm_pair N).
      (* Move the right side to the type [σA[F(p · s)]] and compare the images under [θ]. *)
      refine (_ @ tm_along_idtoiso_total N (pm_theta_comp_src P p s A) _).
      apply (pm_theta_move_total P A (idpath (cat_comp p s))).
      refine (ap (fun t => ((_; t) : total_tm_ob N _))
                (eisretr (ty_iso_tm N _ (pm_theta P (cat_comp p s) A)) _) @ _).
      (* The composition law of [θ] at [p] and [s]. *)
      rewrite <- (tm_along_comp N). rewrite (pm_theta_comp P). rewrite !(tm_along_comp N).
      rewrite <- (tm_along_comp N _ (ty_subst_hom N (fmor F p) _) (ty_subst_hom N (fmor F p) _)).
      rewrite <- (ty_subst_hom_comp N).
      rewrite (iso_retr (iso_is_iso (pm_theta P s A)) : ty_comp N (F Δ) _ _ = _).
      rewrite (ty_subst_hom_id N), (tm_along_id N).
      refine (_ @ (tm_along_idtoiso_total N _ _)^).
      refine (_ @ ap (fun t => ((_; t) : total_tm_ob N _))
                    (eisretr (ty_iso_tm N _ (pm_theta P p (ty_subst (cwf_ty M) s A))) _)^).
      exact (ap (fun z : total_tm_ob M _ => ((pm_ty P z.1; pm_tm P z.2) : total_tm_ob N _))
               (total_transport M _ _)).
  Qed.

  (** * 2. [θ] characterised by it *)

  (** [θ · ρ⁻¹ · F(s⁺) · ρ = (Fs)⁺]. *)
  Corollary pm_theta_weaken {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : cat_comp (cat_comp (cat_comp (iso_mor (pm_theta P s A)).1
                            (pm_rho_inv P Δ (ty_subst (cwf_ty M) s A)))
                 (fmor F (cwf_weaken M s A)))
        (iso_mor (pm_rho P Γ A))
      = cwf_weaken N (fmor F s) (pm_ty P A).
  Proof.
    rewrite assoc', pm_weaken_rho. unfold pm_rho_inv. rewrite !assoc.
    rewrite <- (assoc _ (iso_inv _)), (iso_retr (iso_is_iso (pm_rho P Δ _))), id_right.
    change (cat_comp (iso_mor (pm_theta P s A)).1 (iso_inv (iso_is_iso (pm_theta P s A))).1)
      with (ty_comp N (F Δ) (iso_mor (pm_theta P s A)) (iso_inv (iso_is_iso (pm_theta P s A)))).1.
    rewrite (iso_sect (iso_is_iso (pm_theta P s A)) : ty_comp N (F Δ) _ _ = _).
    exact (id_left _).
  Qed.

  (** [θ_{A,s}] is the only morphism of types over [FΔ] with that property. *)
  Theorem pm_theta_unique {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    (t : ty_hom N (F Δ) (ty_subst (cwf_ty N) (fmor F s) (pm_ty P A))
           (pm_ty P (ty_subst (cwf_ty M) s A)))
    (e : cat_comp (cat_comp (cat_comp t.1 (pm_rho_inv P Δ (ty_subst (cwf_ty M) s A)))
                    (fmor F (cwf_weaken M s A)))
           (iso_mor (pm_rho P Γ A))
         = cwf_weaken N (fmor F s) (pm_ty P A))
    : t = iso_mor (pm_theta P s A).
  Proof.
    set (θ := pm_theta P s A).
    assert (h : ty_comp N (F Δ) t (iso_inv (iso_is_iso θ)) = ty_id N (F Δ) _).
    { apply path_ext_over. apply (weaken_cancel N (fmor F s) (pm_ty P A)).
      - exact ((ty_comp N _ t _).2 @ (ty_id N _ _).2^).
      - refine (_ @ (id_left _)^). refine (_ @ e).
        change (ty_comp N (F Δ) t (iso_inv (iso_is_iso θ))).1
          with (cat_comp t.1 (iso_inv (iso_is_iso θ)).1).
        rewrite !assoc'. apply ap. rewrite pm_weaken_rho. unfold pm_rho_inv.
        rewrite !assoc. rewrite (iso_retr (iso_is_iso (pm_rho P Δ _))), id_left.
        reflexivity. }
    refine ((id_right (A := ty_precategory N (F Δ)) t)^ @ _).
    refine (ap (cat_comp (A := ty_precategory N (F Δ)) t) (iso_retr (iso_is_iso θ))^ @ _).
    refine (assoc (A := ty_precategory N (F Δ)) _ _ _ @ _).
    refine (ap (fun w => cat_comp (A := ty_precategory N (F Δ)) w _) h @ _).
    exact (id_left (A := ty_precategory N (F Δ)) _).
  Qed.

End Weaken.
