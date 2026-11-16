(** Strict cwf-morphisms preserving Π-types preserve them stably. For
    a strict cwf-morphism [F : M -> N] ([CwFMor]) preserving Π-types
    ([PreservesPi]), its pseudo cwf-morphism ([cwfmor_pseudo]) with
    the isomorphisms [i_{A,B}] of [cm_pseudo_preserves_pi], which are
    those of paths, preserves Π-types stably in the sense of
    [CwFPseudoPiStable]: for every [γ : Δ -> Γ] and term [c] of
    [Π(A, B)[γ]], [h · R = E · F(g_c)]
    ([cm_pseudo_preserves_pi_stable]). The two sides are compared after
    [ρ]: their first components agree by the coherence of [F] with
    weakening ([cm_pseudo_weaken_inv]), and their terms are both
    [λ⁻¹] of transports of [F c], as [F] preserves [λ⁻¹]
    ([preserves_pi_unlam]) and types form a set. So the pseudo morphism
    from the term model preserves Π-types stably
    ([term_pseudo_preserves_pi_stable]), as the glued 2-cell of
    [CwFTermGlueTrans] asks of its target.

    Original, on the condition of Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3, Definition 4.15 (page 18), as
    [CwFPseudoPiStable] reads it; a step towards the bi-initiality in
    Theorem 10 of Castellan, Clairambault and Dybjer, "Categories with
    families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2 (page 43).

    Contents:
    1. Terms of [λ⁻¹] along paths of types
    2. Strict morphisms
    3. The term model

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso IdtomorSquare FunctorUnitors.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFTypeCat CwFTySubst CwFTySubstLaws CwFPi CwFPiMaps
  CwFMorphism CwFMorPi CwFPseudoMor CwFMorPseudo CwFPseudoPreserves CwFPseudoPiStable
  CwFUnit CwFIdentity CwFSigma CwFTermModel CwFTermMorPi CwFTermPseudo.

(** * 1. Terms of [λ⁻¹] along paths of types *)

Section Helpers.

  Context `{Funext} {D : PreCategory} (N : CwF D) (Q' : PiStr N).

  Local Notation Ty := (cwf_ty N).
  Local Notation Tm := (cwf_tm N).
  Local Notation TT := (total_tm_ob N).

  (** A term moved along the morphism of a path of types is the same term with its type. *)
  Lemma total_tm_along_idtomor {W : D} {X X' : Ty W} (e : X = X') (x : Tm (W; X))
    : ((X'; tm_along N W (idtomor (A := ty_precategory N W) e) x) : TT W) = (X; x).
  Proof. destruct e. exact (ap (fun y => ((X; y) : TT W)) (tm_along_id N W X x)). Qed.

  (** Substitution along the morphism of a path of contexts is transport. *)
  Lemma total_idtomor_inv {W W' : D} (e : W = W') (Z : Ty W) (z : Tm (W; Z))
    : total_tm_fmor N (idtomor e^) (Z; z)
      = (transport (fun V => Ty V) e Z; transportD (fun V => Ty V) (fun V B => Tm (V; B)) e Z z).
  Proof. destruct e. exact (total_tm_fmor_id N W _). Qed.

  (** [λ⁻¹] of two terms equal with their types, over equal codomains. *)
  Lemma unlam_total {W : D} {X : Ty W} {Y Y' : Ty (cwf_ext N W X)} (eY : Y = Y')
    (t : Tm (W; pi_ty Q' X Y)) (t' : Tm (W; pi_ty Q' X Y'))
    (f : ((pi_ty Q' X Y; t) : TT W) = (pi_ty Q' X Y'; t'))
    : ((Y; pi_unlam N Q' t) : TT (cwf_ext N W X)) = (Y'; pi_unlam N Q' t').
  Proof.
    destruct eY. exact (ap (fun u => ((Y; pi_unlam N Q' u) : TT _)) (total_path_transport N idpath t t' f)).
  Qed.

  (** The same, moved along a path [X = X'] of domains. *)
  Lemma unlam_total_along {W : D} {X X' : Ty W} (e : X = X') (Y : Ty (cwf_ext N W X))
    (Y' : Ty (cwf_ext N W X')) (eY : ty_subst Ty (idtomor (ap (cwf_ext N W) e^)) Y = Y')
    (t : Tm (W; pi_ty Q' X Y)) (t' : Tm (W; pi_ty Q' X' Y'))
    (f : ((pi_ty Q' X Y; t) : TT W) = (pi_ty Q' X' Y'; t'))
    : total_tm_fmor N (idtomor (ap (cwf_ext N W) e^)) (Y; pi_unlam N Q' t) = (Y'; pi_unlam N Q' t').
  Proof.
    destruct e, eY. refine (total_tm_fmor_id N _ _ @ _).
    exact (unlam_total (ty_subst_id Ty Y)^ t t' f).
  Qed.

End Helpers.

(** * 2. Strict morphisms *)

Section Strict.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N)
    {Q : PiStr M} {Q' : PiStr N} (h : PreservesPi F Q Q').

  (** [F] carries a term along a path of types to [F] of the term. *)
  Lemma cm_total_transport {Δ : C} {T T' : cwf_ty M Δ} (p : T = T') (x : cwf_tm M (Δ; T))
    : ((cm_ty F T'; cm_tm F (transport (fun X => cwf_tm M (Δ; X)) p x)) : total_tm_ob N _)
      = (cm_ty F T; cm_tm F x).
  Proof. destruct p. reflexivity. Qed.

  (** The pseudo morphism of [F] preserves Π-types stably: [h · R = E · F(g_c)]. *)
  Theorem cm_pseudo_preserves_pi_stable : PseudoPreservesPiStable (cm_pseudo_preserves_pi F h).
  Proof.
    intros Γ Δ γ A B c. unfold pm_pi_unrho, pm_ext_theta.
    set (L := (pi_tm_map N Q' _ _ _).1). set (g := (pi_tm_map M Q B γ c).1).
    set (E := cat_comp (iso_mor (pm_theta (cm_pseudo_data F) γ A)).1 _).
    refine (assoc _ _ _ @ _).
    (* It suffices to compare the two sides followed by [ρ]. *)
    assert (key : cat_comp L (cwf_weaken N (pm_rho_inv (cm_pseudo_data F) Γ A)
                                (pm_ty (cm_pseudo_data F) B))
                  = cat_comp (cat_comp E (fmor (cm_fun F) g)) (cm_rho F (cwf_ext M Γ A) B)).
    2: { rewrite key, assoc'. change (pm_fun (cm_pseudo_data F)) with (cm_fun F).
         rewrite (cm_pseudo_rho_sect F (cwf_ext M Γ A) B). exact (id_right _). }
    (* [γ⁺ · ρ⁻¹ = E · F(γ⁺)]. *)
    assert (pp : cat_comp (cwf_weaken N (fmor (cm_fun F) γ) (cm_ty F A))
                   (pm_rho_inv (cm_pseudo_data F) Γ A)
                 = cat_comp E (fmor (cm_fun F) (cwf_weaken M γ A))).
    { unfold E. rewrite assoc'. change (pm_fun (cm_pseudo_data F)) with (cm_fun F).
      rewrite (cm_pseudo_weaken_inv F γ A).
      change (iso_mor (pm_theta (cm_pseudo_data F) γ A)) with (iso_mor (cm_theta F γ A)).
      rewrite cm_theta_mor, ty_idtomor_mor, !assoc, ap_V, idtomor_inv_comp, id_left.
      reflexivity. }
    apply path_cwf_ext.
    { rewrite assoc', (cwf_p_weaken N), assoc. unfold L. rewrite pi_tm_map_mor, (cwf_p_pair N).
      rewrite assoc', (cm_rho_p F), assoc', <- (fmor_comp (cm_fun F)).
      unfold g. rewrite pi_tm_map_mor, (cwf_p_pair M).
      exact pp. }
    (* The terms: both are [λ⁻¹] of transports of [F c]. *)
    rewrite (cwf_ext_tm_comp N), (cwf_ext_tm_weaken N), <- (cwf_ext_tm_subst N).
    rewrite (cwf_ext_tm_comp N), (cm_rho_tm F), (total_tm_fmor_comp N).
    change (pm_fun (cm_pseudo_data F)) with (cm_fun F).
    rewrite <- (cm_total_fmor F), <- (cwf_ext_tm_subst M).
    unfold L, g. rewrite !pi_tm_map_mor, (cwf_ext_tm_pair N), (cwf_ext_tm_pair M).
    unfold E. rewrite (total_tm_fmor_comp N). cbn [cm_total pr1 pr2].
    rewrite <- (cm_rho_inv F Δ), total_idtomor_inv. cbn [cm_total pr1 pr2].
    set (c0 := transport (fun B' : cwf_ty M Δ => cwf_tm M (Δ; B')) (pi_ty_subst M Q Γ Δ γ A B) c).
    change (transportD _ _ (cm_ext F Δ (ty_subst (cwf_ty M) γ A)) _ (cm_tm F (pi_unlam M Q c0)))
      with (cm_tm_ext F (pi_unlam M Q c0)).
    rewrite (preserves_pi_unlam F h c0).
    change (iso_mor (pm_theta (cm_pseudo_data F) γ A)) with (iso_mor (cm_theta F γ A)).
    rewrite cm_theta_mor, ty_idtomor_mor.
    symmetry. refine (unlam_total_along N Q' (cm_ty_subst F γ A) _ _ _ _ _ _).
    2: { refine (total_transport_fwd N _ _ @ _ @ (total_transport_fwd N _ _)^).
         unfold c0. refine (cm_total_transport _ _ @ _).
         unfold ppi_tm. cbn [ppi_iso cm_pseudo_preserves_pi pseudo_preserves_pi_path].
         rewrite idtoiso_mor, (ty_subst_hom_idtomor N), total_tm_along_idtomor.
         change (pm_theta (cm_pseudo_data F) γ (pi_ty Q A B)) with (cm_theta F γ (pi_ty Q A B)).
         unfold cm_theta. rewrite ty_iso_tm_idtoiso_inv. exact (total_transport_fwd N _ _)^. }
    (* Their types, by [pp]. *)
    change (transport _ (cm_ext F Δ (ty_subst (cwf_ty M) γ A))
              (cm_ty F (ty_subst (cwf_ty M) (cwf_weaken M γ A) B)))
      with (cm_ty_ext F (ty_subst (cwf_ty M) (cwf_weaken M γ A) B)).
    rewrite (cm_ty_ext_pseudo F _).1. unfold pm_ty_ext.
    change (pm_ty (cm_pseudo_data F) ?Z) with (cm_ty F Z).
    rewrite (cm_ty_subst F (cwf_weaken M γ A) B), <- !(ty_subst_comp (cwf_ty N)).
    change (pm_fun (cm_pseudo_data F)) with (cm_fun F).
    rewrite pp. unfold E.
    change (iso_mor (pm_theta (cm_pseudo_data F) γ A)) with (iso_mor (cm_theta F γ A)).
    rewrite cm_theta_mor, ty_idtomor_mor. reflexivity.
  Qed.

End Strict.

(** * 3. The term model *)

Section Term.

  Context `{Univalence} {C : PreCategory} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  (** The pseudo morphism from the term model preserves Π-types stably. *)
  Corollary term_pseudo_preserves_pi_stable
    : PseudoPreservesPiStable (snd (term_pseudo_preserves U J P S ob)).
  Proof. exact (cm_pseudo_preserves_pi_stable _ (term_cwf_mor_pi M U J P S ob)). Qed.

End Term.
