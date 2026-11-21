(** The type isomorphisms of a pseudo cwf-transformation are natural
    and coherent with [θ]. For a pseudo cwf-transformation [(φ, ψ)]
    between pseudo cwf-morphisms [F, G : M -> N], [ψ_A] is natural in
    [A]: for a morphism of types [f : A -> B] over [Γ],
    [F_Γ(f) · ψ_B = ψ_A · G_Γ(f)[φ_Γ]], with [F_Γ] the action of [F] on
    types ([pm_ty_hom]). And for [s : Δ -> Γ] and [A] over [Γ],
    [θ^F_{A,s} · ψ_{A[s]} = ψ_A[Fs] · e · θ^G_{A,s}[φ_Δ]], where [e] is
    the path [GA[φ_Γ][Fs] = GA[Gs][φ_Δ]] given by the naturality of [φ].
    Both are proved by cancelling the weakenings: along [φ_Γ⁺] for the
    first, and for the second along [φ_Δ⁺] and then, after [θ^G⁻¹],
    along [(Gs)⁺], with Lemma A.3 ([pm_weaken_rho]) for [F] and for [G].

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3: Lemma B.2 (page 34), that a pseudo
    cwf-transformation in the sense of Definition 3.4 satisfies the
    coherence law
    [ψ_{A[γ]} ∘ θ^F_{A,γ} = T'(φ_Γ)(θ^G_{A,γ}) ∘ T'(Fγ)(ψ_A)], with its
    proof's first step, that "[ψ_A] is natural in [A]", for the action
    [ρ^F_{Γ,B} ∘ F(f) ∘ (ρ^F_{Γ,A})⁻¹] of [F] on types. Here composites
    are in diagrammatic order and the paper's [γ : Γ -> Δ] is
    [s : Δ -> Γ]; the paper leaves the path [e] implicit. The paper
    proves the law through a pullback and refers its calculation to
    Clairambault and Dybjer's Lemma 5.6; the proof here is original.

    Contents:
    1. Weakenings across a path of types
    2. [ψ] natural in [A]
    3. [ψ] coherent with [θ]

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFWeakenComp CwFTypeCat CwFTySubst
  CwFPseudoMor CwFPseudoPreserves CwFPseudoWeaken CwFPseudoTrans.

(** * 1. Weakenings across a path of types *)

Section WeakenPath.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation tymor Θ e := (iso_mor (idtoiso (C := ty_precategory M Θ) e)).

  (** Composing with the morphism of types of a path is transporting along its inverse. *)
  Lemma tymor_transport {Θ Ξ : C} {X X' : Ty Θ} (e : X = X') (k : hom (cwf_ext M Θ X') Ξ)
    : cat_comp (tymor Θ e).1 k = transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e^ k.
  Proof. destruct e. exact (id_left k). Qed.

  (** Weakenings along equal morphisms agree after transport to a common type. *)
  Lemma transport_weaken_path {Θ Ω : C} {w w' : hom Θ Ω} (h : w = w') (X : Ty Ω) {Z : Ty Θ}
    (c : ty_subst Ty w X = Z) (c' : ty_subst Ty w' X = Z)
    : transport (fun Y => hom (cwf_ext M Θ Y) (cwf_ext M Ω X)) c' (cwf_weaken M w' X)
      = transport (fun Y => hom (cwf_ext M Θ Y) (cwf_ext M Ω X)) c (cwf_weaken M w X).
  Proof.
    destruct h. assert (r : c' = c) by apply path_ishprop. destruct r. reflexivity.
  Qed.

  (** [e · u'⁺ · v'⁺ = u⁺ · v⁺] when [u · v = u' · v'], for any path [e : X[v][u] = X[v'][u']]. *)
  Lemma weaken_square_path {Θ Ξ Ξ' Ω : C} (u : hom Θ Ξ) (v : hom Ξ Ω) (u' : hom Θ Ξ')
    (v' : hom Ξ' Ω) (X : Ty Ω) (h : cat_comp u v = cat_comp u' v')
    (e : ty_subst Ty u (ty_subst Ty v X) = ty_subst Ty u' (ty_subst Ty v' X))
    : cat_comp (cat_comp (tymor Θ e).1 (cwf_weaken M u' (ty_subst Ty v' X))) (cwf_weaken M v' X)
      = cat_comp (cwf_weaken M u (ty_subst Ty v X)) (cwf_weaken M v X).
  Proof.
    rewrite assoc', <- !cwf_weaken_comp, tymor_transport, <- transport_pp.
    exact (transport_weaken_path h X _ _).
  Qed.

End WeakenPath.

Section Coh.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P Q : PseudoCwFData M N)
    `{!IsPseudoCwFMor P} `{!IsPseudoCwFMor Q} (t : PseudoCwFTrans P Q).

  Local Notation F := (pm_fun P).
  Local Notation G := (pm_fun Q).
  Local Notation φ := (pt_phi t).

  (** * 2. [ψ] natural in [A] *)

  (** [F_Γ(f) · ψ_B = ψ_A · G_Γ(f)[φ_Γ]]. *)
  Theorem pt_psi_natural {Γ : C} {A B : cwf_ty M Γ} (f : ty_hom M Γ A B)
    : ty_comp N (F Γ) (pm_ty_hom P f) (iso_mor (pt_psi t Γ B))
      = ty_comp N (F Γ) (iso_mor (pt_psi t Γ A)) (ty_subst_hom N (φ Γ) (pm_ty_hom Q f)).
  Proof.
    apply path_ext_over. apply (weaken_cancel N (φ Γ) (pm_ty Q B)).
    { exact ((ty_comp N _ _ _).2 @ ((ty_comp N _ _ _).2)^). }
    change (cat_comp (cat_comp (pm_ty_hom P f).1 (iso_mor (pt_psi t Γ B)).1)
              (cwf_weaken N (φ Γ) (pm_ty Q B))
            = cat_comp (cat_comp (iso_mor (pt_psi t Γ A)).1 (ty_subst_hom N (φ Γ) (pm_ty_hom Q f)).1)
                (cwf_weaken N (φ Γ) (pm_ty Q B))).
    rewrite !assoc', (ty_subst_hom_weaken N), !pt_psi_of_nat, psi_of_nat_weaken.
    rewrite !assoc, psi_of_nat_weaken. unfold pm_rho_inv.
    rewrite <- (assoc _ (iso_mor (pm_rho P Γ B))), (iso_sect (iso_is_iso (pm_rho P Γ B))), id_right.
    rewrite <- (assoc _ (iso_mor (pm_rho Q Γ A))), (iso_sect (iso_is_iso (pm_rho Q Γ A))), id_right.
    rewrite <- !(assoc (iso_inv (iso_is_iso (pm_rho P Γ A)))), (nt_natural φ f.1).
    reflexivity.
  Qed.

  (** * 3. [ψ] coherent with [θ] *)

  (** [GA[φ_Γ][Fs] = GA[Gs][φ_Δ]], by the naturality of [φ]. *)
  Definition trans_subst_path {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : ty_subst (cwf_ty N) (fmor F s) (ty_subst (cwf_ty N) (φ Γ) (pm_ty Q A))
      = ty_subst (cwf_ty N) (φ Δ) (ty_subst (cwf_ty N) (fmor G s) (pm_ty Q A))
    := (ty_subst_comp (cwf_ty N) (fmor F s) (φ Γ) _)^
       @ ap (fun w => ty_subst (cwf_ty N) w (pm_ty Q A)) (nt_natural φ s)
       @ ty_subst_comp (cwf_ty N) (φ Δ) (fmor G s) _.

  Example trans_subst_path_def {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : trans_subst_path s A
      = (ty_subst_comp (cwf_ty N) (fmor F s) (φ Γ) _)^
        @ ap (fun w => ty_subst (cwf_ty N) w (pm_ty Q A)) (nt_natural φ s)
        @ ty_subst_comp (cwf_ty N) (φ Δ) (fmor G s) _
    := idpath.

  (** [θ^F_{A,s} · ψ_{A[s]} = ψ_A[Fs] · e · θ^G_{A,s}[φ_Δ]]. *)
  Theorem pt_psi_theta {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : ty_comp N (F Δ) (iso_mor (pm_theta P s A)) (iso_mor (pt_psi t Δ (ty_subst (cwf_ty M) s A)))
      = ty_comp N (F Δ)
          (ty_comp N (F Δ) (ty_subst_hom N (fmor F s) (iso_mor (pt_psi t Γ A)))
             (iso_mor (idtoiso (C := ty_precategory N (F Δ)) (trans_subst_path s A))))
          (ty_subst_hom N (φ Δ) (iso_mor (pm_theta Q s A))).
  Proof.
    set (Y := pm_ty Q (ty_subst (cwf_ty M) s A)).
    set (θinv := iso_inv (iso_is_iso (pm_theta Q s A))).
    (* Maps into [GΔ · Y] are equal when their composites with [θ^G⁻¹] are. *)
    assert (k : forall {X : D} (g g' : hom X (cwf_ext N (G Δ) Y)),
               cat_comp g θinv.1 = cat_comp g' θinv.1 -> g = g').
    { intros X g g' e.
      refine ((id_right g)^ @ _ @ id_right g').
      refine (ap (cat_comp g) (ap pr1 (iso_retr (iso_is_iso (pm_theta Q s A))))^ @ _
                @ ap (cat_comp g') (ap pr1 (iso_retr (iso_is_iso (pm_theta Q s A))))).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w _) e @ assoc' _ _ _). }
    assert (hp : forall {Z : cwf_ty N (F Δ)} (h : ty_hom N (F Δ) Z (ty_subst (cwf_ty N) (φ Δ) Y)),
               cat_comp (cat_comp (cat_comp h.1 (cwf_weaken N (φ Δ) Y)) θinv.1) (cwf_p N _ _)
               = cat_comp (cwf_p N _ Z) (φ Δ)).
    { intros Z h. rewrite assoc', θinv.2, assoc', (cwf_p_weaken N), assoc, h.2. reflexivity. }
    apply path_ext_over. apply (weaken_cancel N (φ Δ) Y).
    { exact ((ty_comp N _ _ _).2 @ ((ty_comp N _ _ _).2)^). }
    apply k. apply (weaken_cancel N (fmor G s) (pm_ty Q A)).
    { exact (hp _ _ @ (hp _ _)^). }
    (* Both sides are [(Fs)⁺ · ψ_A · φ_Γ⁺]. *)
    transitivity (cat_comp (cat_comp (cwf_weaken N (fmor F s) (pm_ty P A)) (iso_mor (pt_psi t Γ A)).1)
                    (cwf_weaken N (φ Γ) (pm_ty Q A))).
    - change (cat_comp (cat_comp (cat_comp (cat_comp (iso_mor (pm_theta P s A)).1
                                               (iso_mor (pt_psi t Δ (ty_subst (cwf_ty M) s A))).1)
                                    (cwf_weaken N (φ Δ) Y)) θinv.1)
                (cwf_weaken N (fmor G s) (pm_ty Q A))
              = cat_comp (cat_comp (cwf_weaken N (fmor F s) (pm_ty P A)) (iso_mor (pt_psi t Γ A)).1)
                  (cwf_weaken N (φ Γ) (pm_ty Q A))).
      rewrite !pt_psi_of_nat.
      rewrite (assoc' (iso_mor (pm_theta P s A)).1), psi_of_nat_weaken.
      rewrite (assoc' (cwf_weaken N (fmor F s) (pm_ty P A))), psi_of_nat_weaken.
      rewrite <- (pm_theta_weaken P s A). unfold pm_rho_inv.
      rewrite !assoc'. apply ap. apply ap.
      rewrite (assoc (iso_mor (pm_rho P Γ A))), (iso_sect (iso_is_iso (pm_rho P Γ A))), id_left.
      rewrite (assoc (iso_mor (pm_rho Q Δ _))), <- (pm_weaken_rho Q s A).
      rewrite !assoc, (nt_natural φ (cwf_weaken M s A)). reflexivity.
    - symmetry.
      change (cat_comp (cat_comp (cat_comp (cat_comp (cat_comp
                  (ty_subst_hom N (fmor F s) (iso_mor (pt_psi t Γ A))).1
                  (iso_mor (idtoiso (C := ty_precategory N (F Δ)) (trans_subst_path s A))).1)
                  (ty_subst_hom N (φ Δ) (iso_mor (pm_theta Q s A))).1)
                  (cwf_weaken N (φ Δ) Y)) θinv.1)
                (cwf_weaken N (fmor G s) (pm_ty Q A))
              = cat_comp (cat_comp (cwf_weaken N (fmor F s) (pm_ty P A)) (iso_mor (pt_psi t Γ A)).1)
                  (cwf_weaken N (φ Γ) (pm_ty Q A))).
      rewrite (assoc' _ (ty_subst_hom N (φ Δ) _).1), (ty_subst_hom_weaken N).
      rewrite !assoc', (assoc (iso_mor (pm_theta Q s A)).1).
      rewrite (ap pr1 (iso_sect (iso_is_iso (pm_theta Q s A)))
                : cat_comp (iso_mor (pm_theta Q s A)).1 θinv.1 = cat_id _), id_left.
      refine (ap (cat_comp _) (assoc _ _ _ @ weaken_square_path N (fmor F s) (φ Γ) (φ Δ) (fmor G s)
                                              (pm_ty Q A) (nt_natural φ s) _) @ _).
      rewrite !assoc, (ty_subst_hom_weaken N). reflexivity.
  Qed.

End Coh.
