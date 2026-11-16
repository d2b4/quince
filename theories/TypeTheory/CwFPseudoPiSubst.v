(** The isomorphisms of a pseudo cwf-morphism preserving Π-types
    commute with substitution. For a pseudo cwf-morphism [(F, σ)] from
    [M] to [N], both with Π-structures, preserving Π-types stably by
    isomorphisms [i_{A,B} : σ(Π(A, B)) ≅ Π(σA, σB[ρ⁻¹])]
    ([CwFPseudoPiStable]), [v : Δ -> Γ], [A] over [Γ] and [B] over
    [Γ.A]: [i_{A,B}[Fv] · K = θ · i_{A[v],B[v⁺]}] as morphisms of types
    [σ(Π(A, B))[Fv] -> Π(σA[v], σB[v⁺][ρ⁻¹])] over [FΔ], up to the path
    [Π(A, B)[v] = Π(A[v], B[v⁺])], with [K] the comparison of
    [CwFPseudoPiIso] ([pm_pi_iso_subst]). Both sides are read on the
    generic term [θ⁻¹(σq)] ([CwFPseudoGenericTm.pm_ty_hom_generic]),
    through the maps of terms of the Π-type, and compared after
    [R' = (ρ⁻¹)⁺ · ρ⁻¹] and [F(v⁺⁺)] ([pm_pi_subst_lhs_map],
    [pm_pi_subst_rhs_map]), where the stable condition applies at [p · v]
    and at [p].

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the isomorphisms [i_{A,B}] of its Definition 4.15 (page 18) are
    stable under substitution, which its section 4.4.1 (page 22) uses
    without naming when it substitutes [ψ_{Π(A,B)}].

    Contents:
    1. The two sides on the generic term
    2. The commutation

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFTySubstLaws CwFPseudoMor CwFPi CwFPiMaps CwFPiMapsWk CwFPiIsoTy CwFPseudoPreserves
  CwFPseudoWeaken CwFPseudoPiStable CwFPseudoSigmaTm CwFMorPiEval CwFPseudoPiCmp CwFPseudoPiIso
  CwFGlueLift CwFGlueSigmaSubst CwFPseudoGenericTm.

(** * 1. The two sides on the generic term *)

Section Main.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{Hc : !IsPseudoCwFMor P} {Q : PiStr M} {Q' : PiStr N} (h : PseudoPreservesPi P Q Q')
    (hs : PseudoPreservesPiStable h).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymorN X e := (iso_mor (idtoiso (C := ty_precategory N X) e)).

  Context {Γ Δ : C} (v : hom Δ Γ) (A : TyM Γ) (B : TyM (cwf_ext M Γ A)).

  Local Notation A' := (ty_subst TyM v A).
  Local Notation vp := (cwf_weaken M v A).
  Local Notation B' := (ty_subst TyM vp B).
  Local Notation T := (pi_ty Q A B).
  Local Notation T' := (ty_subst TyM v (pi_ty Q A B)).
  Local Notation pT := (cwf_p M Δ T').
  Local Notation θT := (pm_theta P v T).
  Local Notation a0 Δ T
    := ((ty_iso_tm N _ (pm_theta P (cwf_p M Δ T) T))^-1 (pm_tm P (cwf_q M Δ T))).
  Local Notation qq := (transport (fun X => cwf_tm M (cwf_ext M Δ T'; X))
                          (ty_subst_comp TyM pT v T)^ (cwf_q M Δ T')).
  Local Notation common
    := (cat_comp (pm_ext_theta P pT A')
          (fmor F (cat_comp (ext_along M (ty_subst_comp TyM pT v A))
                     (pi_tm_map M Q B (cat_comp pT v) qq).1))).

  (** The right side: [i_{A[v],B[v⁺]}] after the path, on [θ⁻¹(σq)], read through [R'] and
      [F(v⁺⁺)], by the stable condition at [p]. *)
  Lemma pm_pi_subst_rhs_map
    : cat_comp (cat_comp (pi_tm_map N Q' (pm_ty_ext P B') (fmor F pT)
                            (tm_along N _ (ty_subst_hom N (fmor F pT)
                               (ty_comp N (F Δ)
                                  (tymorN (F Δ) (ap (pm_ty P) (pi_ty_subst M Q Γ Δ v A B)))
                                  (iso_mor (ppi_iso h Δ A' B'))))
                               (a0 Δ T'))).1
                  (pm_pi_unrho P A' B'))
        (fmor F (cwf_weaken M vp B))
      = common.
  Proof.
    rewrite (ty_subst_hom_comp N), (tm_along_comp N), (pm_generic_tymor P).
    rewrite (hs Δ (cwf_ext M Δ T') pT A' B').
    rewrite assoc', <- (fmor_comp F). apply ap. apply ap.
    exact (pi_tm_map_wk M Q v B pT (cwf_q M Δ T')).
  Qed.

  (** The left side: [θ⁻¹], [i_{A,B}[Fv]] and [K] on [θ⁻¹(σq)], read through [R'] and
      [F(v⁺⁺)], by [pm_pi_cmp_map] and the stable condition at [p · v]. *)
  Lemma pm_pi_subst_lhs_map
    : cat_comp (cat_comp (pi_tm_map N Q' (pm_ty_ext P B') (fmor F pT)
                            (tm_along N _ (ty_subst_hom N (fmor F pT)
                               (ty_comp N (F Δ) (iso_inv (iso_is_iso θT))
                                  (ty_comp N (F Δ)
                                     (ty_subst_hom N (fmor F v) (iso_mor (ppi_iso h Γ A B)))
                                     (iso_mor (pm_pi_cmp_iso P Q' v A B)))))
                               (a0 Δ T'))).1
                  (pm_pi_unrho P A' B'))
        (fmor F (cwf_weaken M vp B))
      = common.
  Proof.
    rewrite (ty_subst_hom_comp N (fmor F pT) (iso_inv (iso_is_iso θT))
               (ty_comp N (F Δ) (ty_subst_hom N (fmor F v) (iso_mor (ppi_iso h Γ A B)))
                  (iso_mor (pm_pi_cmp_iso P Q' v A B)))).
    rewrite (ty_subst_hom_comp N (fmor F pT)
               (ty_subst_hom N (fmor F v) (iso_mor (ppi_iso h Γ A B)))
               (iso_mor (pm_pi_cmp_iso P Q' v A B))).
    rewrite !(tm_along_comp N).
    rewrite assoc', <- (pm_pi_cmp_unrho P v A B), assoc.
    rewrite (pm_pi_cmp_map P Q' v A B).
    set (x := tm_along N _ (ty_subst_hom N (fmor F pT) (iso_inv (iso_is_iso θT))) (a0 Δ T')).
    assert (E : ((ty_subst TyN (cat_comp (fmor F pT) (fmor F v))
                    (pi_ty Q' (pm_ty P A) (pm_ty_ext P B));
                  transport (fun T0 => cwf_tm N (F (cwf_ext M Δ T'); T0))
                    (ty_subst_comp TyN (fmor F pT) (fmor F v)
                       (pi_ty Q' (pm_ty P A) (pm_ty_ext P B)))^
                    (tm_along N _ (ty_subst_hom N (fmor F pT)
                                     (ty_subst_hom N (fmor F v) (iso_mor (ppi_iso h Γ A B)))) x))
                 : total_tm_ob N _)
                = (ty_subst TyN (fmor F (cat_comp pT v)) (pi_ty Q' (pm_ty P A) (pm_ty_ext P B));
                   ppi_tm h (cat_comp pT v) qq)).
    { refine (total_transport N _ _ @ _).
      exact (tm_along_subst_fcomp N (fmor F pT) (fmor F v) _ (fmor_comp F pT v)^ _ x _
               (pm_theta_generic_comp P v T)). }
    rewrite (pi_tm_map_base N Q' (pm_ty_ext P B) (fmor_comp F pT v)^ _ _ E).
    rewrite !assoc', (hs Γ (cwf_ext M Δ T') (cat_comp pT v) A B qq), !assoc.
    pose proof (pm_ext_theta_comp P pT v A) as K. unfold pm_ext_theta in K.
    rewrite !assoc in K.
    rewrite K, (fmor_comp F), !assoc. reflexivity.
  Qed.

End Main.

(** * 2. The commutation *)

Section Subst.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{Hc : !IsPseudoCwFMor P} {Q : PiStr M} {Q' : PiStr N} (h : PseudoPreservesPi P Q Q')
    (hs : PseudoPreservesPiStable h).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation tymorN X e := (iso_mor (idtoiso (C := ty_precategory N X) e)).

  Context {Γ Δ : C} (v : hom Δ Γ) (A : TyM Γ) (B : TyM (cwf_ext M Γ A)).

  Local Notation A' := (ty_subst TyM v A).
  Local Notation vp := (cwf_weaken M v A).
  Local Notation B' := (ty_subst TyM vp B).
  Local Notation T' := (ty_subst TyM v (pi_ty Q A B)).
  Local Notation pT := (cwf_p M Δ T').
  Local Notation θT := (pm_theta P v (pi_ty Q A B)).

  (** [R'] followed by [F(p)] is [p · ρ⁻¹] on every term of the Π-type's domain. *)
  Lemma pm_pi_unrho_p_ext {W : D} {s : hom W (F Δ)}
    (l : ExtOver N (cwf_weaken N s (pm_ty P A')) (pm_ty_ext P B'))
    : cat_comp (cat_comp l.1 (pm_pi_unrho P A' B')) (fmor F (cwf_p M _ B'))
      = cat_comp (cwf_weaken N s (pm_ty P A')) (pm_rho_inv P Δ A').
  Proof.
    unfold pm_pi_unrho. rewrite !assoc'. rewrite (pm_rho_inv_p P).
    rewrite (cwf_p_weaken N), assoc, l.2. reflexivity.
  Qed.

  (** [i_{A,B}[Fv] · K = θ · i_{A[v],B[v⁺]}], up to the path
      [Π(A, B)[v] = Π(A[v], B[v⁺])]. *)
  Theorem pm_pi_iso_subst
    : ty_comp N (F Δ) (ty_subst_hom N (fmor F v) (iso_mor (ppi_iso h Γ A B)))
        (iso_mor (pm_pi_cmp_iso P Q' v A B))
      = ty_comp N (F Δ) (iso_mor θT)
          (ty_comp N (F Δ) (tymorN (F Δ) (ap (pm_ty P) (pi_ty_subst M Q Γ Δ v A B)))
             (iso_mor (ppi_iso h Δ A' B'))).
  Proof.
    assert (G : ty_comp N (F Δ) (iso_inv (iso_is_iso θT))
                  (ty_comp N (F Δ) (ty_subst_hom N (fmor F v) (iso_mor (ppi_iso h Γ A B)))
                     (iso_mor (pm_pi_cmp_iso P Q' v A B)))
                = ty_comp N (F Δ) (tymorN (F Δ) (ap (pm_ty P) (pi_ty_subst M Q Γ Δ v A B)))
                    (iso_mor (ppi_iso h Δ A' B'))).
    { apply (pm_ty_hom_generic P T').
      apply (equiv_inj (pi_tm_map N Q' (pm_ty_ext P B') (fmor F pT))).
      apply path_ext_over.
      apply (weaken_cancel N (pm_rho_inv P Δ A') (pm_ty P B')).
      - exact ((pi_tm_map N Q' _ _ _).2 @ (pi_tm_map N Q' _ _ _).2^).
      - apply (cancel_sect_r _ _ (iso_retr (iso_is_iso (pm_rho P (cwf_ext M Δ A') B')))).
        refine (assoc' _ _ _ @ _ @ assoc _ _ _).
        apply (glue_fweaken_cancel {| pcm_data := P; pcm_coh := Hc |} vp B).
        + exact (pm_pi_unrho_p_ext _ @ (pm_pi_unrho_p_ext _)^).
        + exact (pm_pi_subst_lhs_map P h hs v A B @ (pm_pi_subst_rhs_map P h hs v A B)^). }
    refine ((id_left (A := ty_precategory N (F Δ)) _)^ @ _).
    refine (ap (fun w => cat_comp (A := ty_precategory N (F Δ)) w _)
              (iso_sect (iso_is_iso θT))^ @ _).
    refine (assoc' (A := ty_precategory N (F Δ)) _ _ _ @ _).
    exact (ap (cat_comp (A := ty_precategory N (F Δ)) (iso_mor θT)) G).
  Qed.

End Subst.
