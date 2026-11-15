(** A strict cwf-morphism preserving Π-types preserves evaluation. For
    a strict cwf-morphism [F : M -> N] ([CwFMor]) sending [Π(A, B)] to
    [Π(FA, FB[ρ⁻¹])] and [λ] to [λ] ([PreservesPi]), with [ρ] the
    isomorphism [F(Γ.A) ≅ FΓ.FA] of its pseudo cwf-morphism, the image
    of the evaluation map [ev_{A,B} : Π(A, B)[p] -> B] ([pi_ev]) is the
    evaluation map of [Π(FA, FB[ρ⁻¹])] substituted along [ρ]:
    [θ · F(ev_{A,B}) = e₁ · ev_{FA,FB[ρ⁻¹]}[ρ] · e₂] over [F(Γ.A)], for
    any paths [e₁], [e₂] of the types ([cm_pi_ev]). Its proof compares
    the terms of the two sides: [F(λ⁻¹ q)] is [λ⁻¹ q] of the target
    pulled back along [F(Γ.Π) -> FΓ.Π(FA, FB[ρ⁻¹])] ([cm_pi_unlam_var]).
    Hence Lemma 4.23 holds for [F(Π(A, B))]: an endomorphism [g] of
    [F(Π(A, B))] over [FΓ] with [θ⁻¹ · g[Fp] · θ · F(ev) = F(ev)] is the
    identity ([cm_pi_ev_endo_id]), by moving [g] to [Π(FA, FB[ρ⁻¹])],
    cancelling the substitution along the isomorphism [ρ]
    ([ty_subst_hom_inj]) and applying [pi_ev_endo_id].

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3, section 4.4.2 (page 28): in the
    uniqueness of 2-cells at Π-types the paper applies Lemma 4.23 to
    [ψ⁻¹ ∘ ψ'], using that the strict interpretation [⟦-⟧] sends [ev]
    to [ev]. That step is proved here for any strict Π-preserving
    cwf-morphism; the pseudo cwf-transformations themselves are in
    [CwFPseudoTransEval]. Composites are in diagrammatic order.

    Contents:
    1. Paths of types and weakenings
    2. Both sides read by their terms
    3. The image of the evaluation map
    4. Lemma 4.23 for [F(Π(A, B))]

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFTypeCat CwFTySubst CwFPi CwFPiEval CwFMorphism
  CwFMorPi CwFMorSigma CwFPseudoMor CwFMorPseudo CwFPseudoPreserves CwFPseudoSigmaTm CwFPseudoWeaken
  CwFPseudoTransTheta.

(** * 1. Paths of types and weakenings *)

Section Generic.

  Context `{Funext} {D : PreCategory} (N : CwF D).

  Local Notation Ty := (cwf_ty N).
  Local Notation Tm := (cwf_tm N).
  Local Notation tymor Δ e := (iso_mor (idtoiso (C := ty_precategory N Δ) e)).

  (** Equal Π-terms with their types have equal [λ⁻¹], along paths of the parts. *)
  Lemma pi_unlam_total (Q : PiStr N) {Δ : D} {A1 A2 : Ty Δ} (eA : A2 = A1)
    {B1 : Ty (cwf_ext N Δ A1)} {B2 : Ty (cwf_ext N Δ A2)}
    (eB : ty_subst Ty (tymor Δ eA).1 B1 = B2)
    (c1 : Tm (Δ; pi_ty Q A1 B1)) (c2 : Tm (Δ; pi_ty Q A2 B2))
    (r : ((pi_ty Q A1 B1; c1) : total_tm_ob N Δ) = (pi_ty Q A2 B2; c2))
    : total_tm_fmor N (tymor Δ eA).1 (B1; pi_unlam N Q c1) = (B2; pi_unlam N Q c2).
  Proof.
    destruct eA. cbn in eB |- *. rewrite (total_tm_fmor_id N).
    destruct ((ty_subst_id Ty B1)^ @ eB).
    assert (k : c1 = c2) by exact (total_path_transport N idpath c1 c2 r).
    destruct k. reflexivity.
  Qed.

  (** A term moved along a path of contexts, pulled back along its morphism. *)
  Lemma total_transportD_idtomor {Y Z : D} (e : Y = Z) (T : Ty Y) (t : Tm (Y; T))
    : ((T; t) : total_tm_ob N Y)
      = total_tm_fmor N (idtomor e)
          (transport (fun W : D => Ty W) e T;
           transportD (fun W : D => Ty W) (fun W T' => Tm (W; T')) e T t).
  Proof. destruct e. exact (total_tm_fmor_id N _ _)^. Qed.

  (** The morphism of a path of types leaves the term of a substitution unchanged. *)
  Lemma cwf_ext_tm_tymor {Γ Δ : D} {Y Y' : Ty Γ} (f : hom Δ (cwf_ext N Γ Y)) (e : Y = Y')
    : cwf_ext_tm N (cat_comp f (tymor Γ e).1) = cwf_ext_tm N f.
  Proof. destruct e. exact (ap (cwf_ext_tm N) (id_right f)). Qed.

  Lemma tymor_ext {Γ : D} {Y Y' : Ty Γ} (e : Y = Y')
    : (tymor Γ e).1 = idtomor (ap (cwf_ext N Γ) e).
  Proof. destruct e. reflexivity. Qed.

  Lemma tymor_concat {Γ : D} {Y1 Y2 Y3 : Ty Γ} (a : Y1 = Y2) (b : Y2 = Y3)
    : (tymor Γ (a @ b)).1 = cat_comp (tymor Γ a).1 (tymor Γ b).1.
  Proof. destruct b, a. exact (id_left _)^. Qed.

  Lemma tymor_total_el {Γ : D} {Y Y' : Ty Γ} (e : Y = Y')
    : total_tm_fmor N (tymor Γ e).1 (cwf_total_el N Γ Y') = cwf_total_el N Γ Y.
  Proof. destruct e. exact (total_tm_fmor_id N _ _). Qed.

  (** [e · u⁺ · v⁺ = w⁺] for [u · v = w], [e] the morphism of [X[w] = X[v][u]]. *)
  Lemma weaken_comp_tymor {Θ Ξ Ω : D} (u : hom Θ Ξ) (v : hom Ξ Ω) (w : hom Θ Ω) (Y : Ty Ω)
    (r : cat_comp u v = w) (e : ty_subst Ty w Y = ty_subst Ty u (ty_subst Ty v Y))
    : cat_comp (tymor Θ e).1 (cat_comp (cwf_weaken N u (ty_subst Ty v Y)) (cwf_weaken N v Y))
      = cwf_weaken N w Y.
  Proof.
    destruct r. apply (path_cwf_ext N).
    - rewrite !(assoc' (A := D)), (cwf_p_weaken N v Y), (assoc (A := D) (cwf_weaken N u _)).
      rewrite (cwf_p_weaken N u), (cwf_p_weaken N), !(assoc (A := D)).
      do 2 apply (ap (fun x => cat_comp x _)). exact (tymor Θ e).2.
    - rewrite (assoc (A := D)), (cwf_ext_tm_weaken_comp N), (cwf_ext_tm_comp N).
      rewrite !(cwf_ext_tm_weaken N). exact (tymor_total_el e).
  Qed.

  (** The term of the swap [⟨p⁺, q[p]⟩] is [q[p]]. *)
  Lemma pi_swap_tm (Q : PiStr N) {Γ : D} (A : Ty Γ) (B : Ty (cwf_ext N Γ A))
    : cwf_ext_tm N (pi_swap N Q A B)
      = total_tm_fmor N (cwf_p N (cwf_ext N Γ A) (ty_subst Ty (cwf_p N Γ A) (pi_ty Q A B)))
          (cwf_total_el N Γ A).
  Proof. unfold pi_swap. rewrite (cwf_ext_tm_pair N). exact (total_transport_fwd N _ _). Qed.

  (** A weakening commutes with the morphism of a path of types. *)
  Lemma weaken_tymor {Γ Δ : D} (u : hom Δ Γ) {Y Y' : Ty Γ} (k : Y = Y')
    : cat_comp (cwf_weaken N u Y) (tymor Γ k).1
      = cat_comp (tymor Δ (ap (ty_subst Ty u) k)).1 (cwf_weaken N u Y').
  Proof. destruct k. exact (id_right _ @ (id_left _)^). Qed.



  (** Two paths of types give the same morphism. *)
  Lemma tymor_any {Γ : D} {Y Y' : Ty Γ} (e e' : Y = Y') : (tymor Γ e).1 = (tymor Γ e').1.
  Proof. exact (ap (fun x => (tymor Γ x).1) (path_ishprop e e')). Qed.

  Lemma tymor_inv_r {Γ : D} {Y Y' : Ty Γ} (e : Y = Y')
    : cat_comp (tymor Γ e).1 (tymor Γ e^).1 = cat_id (cwf_ext N Γ Y).
  Proof. destruct e. exact (id_left _). Qed.

  (** Weakenings along equal morphisms. *)
  Lemma weaken_along {Γ Δ : D} {w w' : hom Δ Γ} (r : w = w') (Y : Ty Γ)
    : cat_comp (tymor Δ (ap (fun x => ty_subst Ty x Y) r^)).1 (cwf_weaken N w Y)
      = cwf_weaken N w' Y.
  Proof. destruct r. exact (id_left _). Qed.

  (** [e · id⁺ = id]. *)
  Lemma weaken_id_tymor {Γ : D} (Y : Ty Γ) (e : Y = ty_subst Ty (cat_id Γ) Y)
    : cat_comp (tymor Γ e).1 (cwf_weaken N (cat_id Γ) Y) = cat_id (cwf_ext N Γ Y).
  Proof.
    apply (path_cwf_ext N).
    - rewrite (assoc' (A := D)), (cwf_p_weaken N), (assoc (A := D)), (tymor Γ e).2.
      exact (id_right _ @ (id_left _)^).
    - rewrite (cwf_ext_tm_weaken_comp N), (cwf_ext_tm_subst N), (tymor_total_el e).
      rewrite (cwf_ext_tm_subst N). exact (total_tm_fmor_id N _ _)^.
  Qed.

  (** A weakening along a split epimorphism is a split epimorphism. *)
  Lemma weaken_sect {X Z : D} (r : hom X Z) (r' : hom Z X) (hr : cat_comp r' r = cat_id Z)
    (Y : Ty Z) (e : Y = ty_subst Ty r' (ty_subst Ty r Y))
    : cat_comp (cat_comp (tymor Z e).1 (cwf_weaken N r' (ty_subst Ty r Y))) (cwf_weaken N r Y)
      = cat_id (cwf_ext N Z Y).
  Proof.
    pose (e0 := (ty_subst_comp Ty r' r Y)).
    pose (a := (ty_subst_id Ty Y)^ @ ap (fun x => ty_subst Ty x Y) hr^).
    rewrite (assoc' (A := D)).
    rewrite (tymor_any e (a @ e0)), (tymor_concat a e0), (assoc' (A := D)).
    rewrite (weaken_comp_tymor r' r _ Y idpath e0).
    rewrite <- (weaken_along hr^ Y), (assoc (A := D)), <- (tymor_concat a _).
    exact (weaken_id_tymor Y _).
  Qed.

  (** Substitution along a split epimorphism is injective on morphisms of types. *)
  Lemma ty_subst_hom_inj {X Z : D} (r : hom X Z) (r' : hom Z X) (hr : cat_comp r' r = cat_id Z)
    {Y Y' : Ty Z} (f1 f2 : ty_hom N Z Y Y') (k : ty_subst_hom N r f1 = ty_subst_hom N r f2)
    : f1 = f2.
  Proof.
    apply path_ext_over.
    pose (e := (ty_subst_id Ty Y)^ @ ap (fun x => ty_subst Ty x Y) hr^ @ ty_subst_comp Ty r' r Y).
    refine ((id_left _)^ @ _ @ id_left _).
    rewrite <- (weaken_sect r r' hr Y e), !(assoc' (A := D)).
    rewrite <- !(ty_subst_hom_weaken N r), k. reflexivity.
  Qed.

End Generic.

Section Eval.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (G : CwFMor M N)
    {PS : PiStr M} {PS' : PiStr N} (h : PreservesPi G PS PS').

  Local Notation P := (cm_pseudo_data G).
  Local Notation F := (cm_fun G).
  Local Notation tymor Δ e := (iso_mor (idtoiso (C := ty_precategory N Δ) e)).

  Context {Γ : C} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)).

  Local Notation Π := (pi_ty PS A B).
  Local Notation pA := (cwf_p M Γ A).
  Local Notation FA := (cm_ty G A).
  Local Notation BN := (pm_ty_ext P B).
  Local Notation ΠN := (pi_ty PS' (cm_ty G A) (pm_ty_ext P B)).
  Local Notation ρ := (iso_mor (pm_rho P Γ A)).
  Local Notation X := (F (cwf_ext M Γ A)).

  (** [F(Π(A, B)) = Π(FA, FB[ρ⁻¹])]. *)
  Definition pi_path : cm_ty G Π = ΠN
    := pres_pi_ty h Γ A B @ ap (pi_ty PS' (cm_ty G A)) (cm_ty_ext_pseudo G B).1.

  Example pi_path_def
    : pi_path = pres_pi_ty h Γ A B @ ap (pi_ty PS' (cm_ty G A)) (cm_ty_ext_pseudo G B).1
    := idpath.

  Local Notation σN := (pi_swap N PS' FA BN).
  Local Notation vN := (pi_var N PS' FA BN).
  Local Notation ρw Y := (cwf_weaken N ρ Y).

  (** * 2. Both sides read by their terms *)

  (** The right-hand side's term. *)
  Lemma cm_pi_ev_rhs {Z : cwf_ty N X}
    (a : ty_hom N X Z (ty_subst (cwf_ty N) ρ (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN)))
    (e2 : ty_subst (cwf_ty N) ρ BN = cm_ty G B)
    : cwf_ext_tm N (ty_comp N X a (ty_comp N X (ty_subst_hom N ρ (pi_ev N PS' FA BN)) (tymor X e2))).1
      = total_tm_fmor N (cat_comp (cat_comp a.1 (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))) σN)
          (ty_subst (cwf_ty N) (cwf_weaken N (cwf_p N (F Γ) ΠN) FA) BN; pi_unlam N PS' vN).
  Proof.
    change (cwf_ext_tm N (cat_comp a.1 (cat_comp (ty_subst_hom N ρ (pi_ev N PS' FA BN)).1
                                       (tymor X e2).1))
            = total_tm_fmor N (cat_comp (cat_comp a.1 (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))) σN)
                (ty_subst (cwf_ty N) (cwf_weaken N (cwf_p N (F Γ) ΠN) FA) BN; pi_unlam N PS' vN)).
    rewrite (assoc (A := D)), cwf_ext_tm_tymor.
    rewrite <- (cwf_ext_tm_weaken_comp N ρ BN (cat_comp a.1 (ty_subst_hom N ρ (pi_ev N PS' FA BN)).1)).
    rewrite (assoc' (A := D)), (ty_subst_hom_weaken N ρ), (assoc (A := D)).
    rewrite (cwf_ext_tm_comp N), (pi_ev_tm N PS' FA BN), !(total_tm_fmor_comp N).
    reflexivity.
  Qed.

  Local Notation pP := (cwf_p M Γ Π).
  Local Notation ΓP := (cwf_ext M Γ Π).
  Local Notation A' := (ty_subst (cwf_ty M) (cwf_p M Γ (pi_ty PS A B)) A).
  Local Notation B' := (ty_subst (cwf_ty M) (cwf_weaken M (cwf_p M Γ (pi_ty PS A B)) A) B).

  (** [F u · ρ = ⟨F (u · p), F (q[u])⟩] read by its term. *)
  Lemma cm_ext_tm_rho {Γ0 Δ0 : C} {A0 : cwf_ty M Γ0} (u : hom Δ0 (cwf_ext M Γ0 A0))
    : cwf_ext_tm N (cat_comp (fmor F u) (cm_rho G Γ0 A0)) = cm_total G (cwf_ext_tm M u).
  Proof.
    refine (_ @ cm_ext_tm G u). apply ap. unfold cm_ext_hom, cm_rho.
    destruct (cm_ext G Γ0 A0). exact (id_right _).
  Qed.

  (** The left-hand side's term. *)
  Lemma cm_pi_ev_lhs
    : cwf_ext_tm N (ty_comp N X (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B))).1
      = total_tm_fmor N
          (cat_comp (cat_comp (cat_comp (iso_mor (pm_theta P pA Π)).1
                                 (pm_rho_inv P (cwf_ext M Γ A) (ty_subst (cwf_ty M) pA Π)))
                       (fmor F (pi_swap M PS A B)))
             (cm_rho G ΓP A'))
          (cm_ty_ext G B';
           pi_unlam N PS' (transport (fun Y => cwf_tm N (F ΓP; Y)) (pres_pi_ty h ΓP A' B')
                             (cm_tm G (pi_var M PS A B)))).
  Proof.
    unfold ty_comp, pm_ty_hom. cbn [pr1]. unfold pi_ev. cbn [pr1].
    rewrite (cm_pseudo_rho G). change (pm_fun P) with F. rewrite (fmor_comp F).
    rewrite !(assoc (A := D)), (assoc' (A := D) _ (fmor F (pi_gen_app M PS A B))).
    rewrite (cwf_ext_tm_comp N), cm_ext_tm_rho. unfold pi_gen_app.
    rewrite (cwf_ext_tm_pair M), !(total_tm_fmor_comp N).
    do 2 apply ap. rewrite <- (preserves_pi_unlam G h (pi_var M PS A B)).
    apply ap. exact (total_transportD_idtomor N (cm_ext G ΓP A') _ _).
  Qed.

  (** * 3. The image of the evaluation map *)

  (** [s = ρ · i : F(Γ.Π) -> FΓ.Π(FA, FB[ρ⁻¹])], with [s · p = Fp]. *)
  Definition pi_sub : hom (F ΓP) (cwf_ext N (F Γ) ΠN)
    := cat_comp (cm_rho G Γ Π) (tymor (F Γ) pi_path).1.

  Example pi_sub_def : pi_sub = cat_comp (cm_rho G Γ Π) (tymor (F Γ) pi_path).1 := idpath.

  Lemma pi_sub_p : cat_comp pi_sub (cwf_p N (F Γ) ΠN) = fmor F pP.
  Proof.
    unfold pi_sub. rewrite (assoc' (A := D)), (tymor (F Γ) pi_path).2. exact (cm_rho_p G Γ Π).
  Qed.

  (** [F(A[p]) = FA[p][s]]. *)
  Definition pi_sub_path_s
    : ty_subst (cwf_ty N) (fmor F pP) FA
      = ty_subst (cwf_ty N) pi_sub (ty_subst (cwf_ty N) (cwf_p N (F Γ) ΠN) FA)
    := ap (fun w => ty_subst (cwf_ty N) w FA) pi_sub_p^ @ ty_subst_comp (cwf_ty N) _ _ FA.

  Example pi_sub_path_s_def
    : pi_sub_path_s
      = ap (fun w => ty_subst (cwf_ty N) w FA) pi_sub_p^
        @ ty_subst_comp (cwf_ty N) pi_sub (cwf_p N (F Γ) ΠN) FA
    := idpath.

  Definition pi_sub_path : cm_ty G A' = ty_subst (cwf_ty N) pi_sub (ty_subst (cwf_ty N) (cwf_p N (F Γ) ΠN) FA)
    := cm_ty_subst G pP A @ pi_sub_path_s.

  Example pi_sub_path_def : pi_sub_path = cm_ty_subst G pP A @ pi_sub_path_s := idpath.

  (** [e · s⁺ · p⁺ · ρ⁻¹ = ρ⁻¹ · F(p⁺)]. *)
  Lemma pi_sub_weaken
    : cat_comp (cat_comp (cat_comp (tymor (F ΓP) pi_sub_path).1
                            (cwf_weaken N pi_sub (ty_subst (cwf_ty N) (cwf_p N (F Γ) ΠN) FA)))
                  (cwf_weaken N (cwf_p N (F Γ) ΠN) FA))
        (pm_rho_inv P Γ A)
      = cat_comp (pm_rho_inv P ΓP A') (fmor F (cwf_weaken M pP A)).
  Proof.
    unfold pm_rho_inv. rewrite (cm_pseudo_weaken_inv G pP A). apply (ap (fun x => cat_comp x _)).
    unfold pi_sub_path. rewrite (tymor_concat N), (tymor_ext N (cm_ty_subst G pP A)).
    rewrite !(assoc' (A := D)). apply ap.
    refine (_ @ weaken_comp_tymor N pi_sub _ _ FA pi_sub_p pi_sub_path_s).
    reflexivity.
  Qed.

  (** [λ⁻¹(F v)] is [λ⁻¹(v)] of [Π(FA, FB[ρ⁻¹])] along [s⁺]. *)
  Lemma cm_pi_unlam_var
    : total_tm_fmor N (cat_comp (tymor (F ΓP) pi_sub_path).1
                         (cwf_weaken N pi_sub (ty_subst (cwf_ty N) (cwf_p N (F Γ) ΠN) FA)))
        (ty_subst (cwf_ty N) (cwf_weaken N (cwf_p N (F Γ) ΠN) FA) BN; pi_unlam N PS' vN)
      = (cm_ty_ext G B';
         pi_unlam N PS' (transport (fun Y => cwf_tm N (F ΓP; Y)) (pres_pi_ty h ΓP A' B')
                           (cm_tm G (pi_var M PS A B)))).
  Proof.
    rewrite (total_tm_fmor_comp N). unfold total_tm_fmor at 2. cbn [pr1 pr2].
    rewrite <- (pi_unlam_subst N PS' pi_sub vN).
    simple refine (pi_unlam_total N PS' pi_sub_path _ _ _ _).
    - refine (_ @ (cm_ty_ext_pseudo G B').1^). unfold pm_ty_ext.
      change (pm_ty P B') with (cm_ty G B'). change (pm_ty P B) with (cm_ty G B).
      rewrite (cm_ty_subst G (cwf_weaken M pP A) B), <- !(ty_subst_comp (cwf_ty N)).
      exact (ap (fun w => ty_subst (cwf_ty N) w (cm_ty G B)) pi_sub_weaken).
    - unfold pi_tm_subst.
      refine (total_transport_fwd N _ _ @ _ @ (total_transport_fwd N _ _)^).
      change (total_tm_fmor N pi_sub
                ((pi_ty PS' (ty_subst (cwf_ty N) (cwf_p N (F Γ) ΠN) FA)
                    (ty_subst (cwf_ty N) (cwf_weaken N (cwf_p N (F Γ) ΠN) FA) BN); vN)
                 : total_tm_ob N (cwf_ext N (F Γ) ΠN))
              = cm_total G ((pi_ty PS A' B'; pi_var M PS A B) : total_tm_ob M ΓP)).
      unfold pi_var.
      rewrite (total_transport_fwd N), (total_transport_fwd M), <- (cwf_ext_tm_subst N).
      unfold pi_sub. rewrite (cwf_ext_tm_tymor N). exact (cm_rho_tm G Γ Π).
  Qed.

  (** The two context morphisms into [FΓ.Π(FA, FB[ρ⁻¹]).FA[p]] agree. *)
  Lemma cm_pi_ev_mor
    (e1 : ty_subst (cwf_ty N) (fmor F pA) (cm_ty G Π)
          = ty_subst (cwf_ty N) ρ (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))
    : cat_comp (cat_comp (cat_comp (cat_comp (iso_mor (pm_theta P pA Π)).1
                                       (pm_rho_inv P (cwf_ext M Γ A) (ty_subst (cwf_ty M) pA Π)))
                             (fmor F (pi_swap M PS A B)))
                   (cm_rho G ΓP A'))
        (cat_comp (tymor (F ΓP) pi_sub_path).1
           (cwf_weaken N pi_sub (ty_subst (cwf_ty N) (cwf_p N (F Γ) ΠN) FA)))
      = cat_comp (cat_comp (tymor X e1).1 (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))) σN.
  Proof.
    apply (path_cwf_ext N).
    2: {
      (* The terms: both are [q] of [FΓ.FA] along [p · ρ]. *)
      rewrite (assoc (A := D) _ (tymor (F ΓP) pi_sub_path).1), (cwf_ext_tm_weaken_comp N).
      rewrite (cwf_ext_tm_tymor N), (cwf_ext_tm_comp N _ (cm_rho G ΓP A')), (cm_rho_tm G).
      rewrite (total_tm_fmor_comp N (fmor F (pi_swap M PS A B))), <- (cm_total_fmor G).
      rewrite <- (cwf_ext_tm_subst M), (pi_swap_tm M).
      rewrite (cm_total_fmor G), <- (cm_rho_tm G), <- (total_tm_fmor_comp N).
      rewrite (cwf_ext_tm_comp N _ σN), (pi_swap_tm N), <- !(total_tm_fmor_comp N).
      unfold pm_rho_inv.
      rewrite (assoc' (A := D) (iso_mor (pm_theta P pA Π)).1), (pm_rho_inv_p P).
      rewrite (iso_mor (pm_theta P pA Π)).2.
      rewrite (assoc' (A := D) (tymor X e1).1), (cwf_p_weaken N), (assoc (A := D)), (tymor X e1).2.
      rewrite (total_tm_fmor_comp N), <- (cwf_ext_tm_subst N), (cm_pseudo_rho G).
      reflexivity. }
    (* The projections to [FΓ.Π(FA, FB[ρ⁻¹])]. *)
    rewrite !(assoc' (A := D)).
    rewrite (cwf_p_weaken N pi_sub), (assoc (A := D) (tymor (F ΓP) pi_sub_path).1).
    rewrite (tymor (F ΓP) pi_sub_path).2.
    rewrite (assoc (A := D) (cm_rho G ΓP A')), (cm_rho_p G), (assoc (A := D) (fmor F _)).
    rewrite <- (fmor_comp F). unfold pi_swap at 1. rewrite (cwf_p_pair M).
    unfold σN, pi_swap. rewrite (cwf_p_pair N), !(assoc (A := D)).
    apply (path_cwf_ext N).
    - rewrite !(assoc' (A := D)), (tymor (F Γ) pi_path).2, (cm_rho_p G), <- (fmor_comp F).
      rewrite (cwf_p_weaken M), (fmor_comp F).
      rewrite (cwf_p_weaken N), (assoc (A := D) (ρw _)), (cwf_p_weaken N ρ), !(assoc (A := D)).
      unfold pm_rho_inv.
      rewrite (assoc' (A := D) (iso_mor (pm_theta P pA Π)).1), (pm_rho_inv_p P).
      rewrite (iso_mor (pm_theta P pA Π)).2, (tymor X e1).2.
      rewrite (assoc' (A := D) (cwf_p N _ _) ρ), (pm_rho_p P). reflexivity.
    - rewrite !(cwf_ext_tm_weaken_comp N), (cwf_ext_tm_tymor N).
      rewrite (cwf_ext_tm_comp N _ (cm_rho G Γ Π)), (cm_rho_tm G).
      rewrite (total_tm_fmor_comp N (fmor F (cwf_weaken M pA Π))), <- (cm_total_fmor G).
      rewrite <- (cwf_ext_tm_subst M), (cwf_ext_tm_weaken M), <- (cm_rho_tm G).
      rewrite <- (cwf_ext_tm_comp N). unfold pm_rho_inv.
      rewrite (assoc' (A := D)), (cm_pseudo_rho_retr G), (id_right (A := D)).
      rewrite (cwf_ext_tm_subst N), (cwf_ext_tm_subst N (tymor X e1).1), (tymor_total_el N e1).
      exact (tymor_total_el N (cm_ty_subst G pA Π)^).
  Qed.

  Theorem cm_pi_ev
    (e1 : ty_subst (cwf_ty N) (fmor F pA) (cm_ty G Π)
          = ty_subst (cwf_ty N) ρ (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))
    (e2 : ty_subst (cwf_ty N) ρ BN = cm_ty G B)
    : ty_comp N X (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B))
      = ty_comp N X (tymor X e1)
          (ty_comp N X (ty_subst_hom N ρ (pi_ev N PS' FA BN)) (tymor X e2)).
  Proof.
    apply path_ext_over. apply (path_cwf_ext N).
    { exact ((ty_comp N X _ _).2 @ ((ty_comp N X _ _).2)^). }
    rewrite cm_pi_ev_lhs, cm_pi_ev_rhs, <- cm_pi_unlam_var, <- (total_tm_fmor_comp N).
    exact (ap (fun w => total_tm_fmor N w _) (cm_pi_ev_mor e1)).
  Qed.

  (** * 4. Lemma 4.23 for [F(Π(A, B))] *)

  (** The paths of [cm_pi_ev] used below. *)
  Definition pi_ev_path1
    : ty_subst (cwf_ty N) (fmor F pA) (cm_ty G Π)
      = ty_subst (cwf_ty N) ρ (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN)
    := ap (ty_subst (cwf_ty N) (fmor F pA)) pi_path
       @ ap (fun w => ty_subst (cwf_ty N) w ΠN) (pm_rho_p P Γ A)^
       @ ty_subst_comp (cwf_ty N) ρ (cwf_p N (F Γ) FA) ΠN.

  Example pi_ev_path1_def
    : pi_ev_path1
      = ap (ty_subst (cwf_ty N) (fmor F pA)) pi_path
        @ ap (fun w => ty_subst (cwf_ty N) w ΠN) (pm_rho_p P Γ A)^
        @ ty_subst_comp (cwf_ty N) ρ (cwf_p N (F Γ) FA) ΠN
    := idpath.

  Definition pi_ev_path2 : ty_subst (cwf_ty N) ρ BN = cm_ty G B
    := (ty_subst_comp (cwf_ty N) ρ (pm_rho_inv P Γ A) (cm_ty G B))^
       @ ap (fun w => ty_subst (cwf_ty N) w (cm_ty G B)) (iso_sect (iso_is_iso (pm_rho P Γ A)))
       @ ty_subst_id (cwf_ty N) (cm_ty G B).

  Example pi_ev_path2_def
    : pi_ev_path2
      = (ty_subst_comp (cwf_ty N) ρ (pm_rho_inv P Γ A) (cm_ty G B))^
        @ ap (fun w => ty_subst (cwf_ty N) w (cm_ty G B)) (iso_sect (iso_is_iso (pm_rho P Γ A)))
        @ ty_subst_id (cwf_ty N) (cm_ty G B)
    := idpath.

  (** An endomorphism [g] of [F(Π(A, B))] as one of [Π(FA, FB[ρ⁻¹])]. *)
  Definition pi_endo (g : ty_hom N (F Γ) (cm_ty G Π) (cm_ty G Π)) : ty_hom N (F Γ) ΠN ΠN
    := ty_comp N (F Γ) (tymor (F Γ) pi_path^) (ty_comp N (F Γ) g (tymor (F Γ) pi_path)).

  (** The identity moves to the identity. *)
  Example pi_endo_id : pi_endo (ty_id N (F Γ) (cm_ty G Π)) = ty_id N (F Γ) ΠN.
  Proof.
    apply path_ext_over. cbn [pr1 pi_endo ty_comp ty_id].
    rewrite (id_left (A := D)).
    pose proof (tymor_inv_r N pi_path^) as k. rewrite inv_V in k. exact k.
  Qed.

  (** [e₁ · ρ⁺ · p⁺ = (Fp)⁺ · i] and [e₁⁻¹ · (Fp)⁺ = ρ⁺ · p⁺ · i⁻¹]. *)
  Lemma pi_ev_path1_weaken
    : cat_comp (cat_comp (tymor X pi_ev_path1).1 (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN)))
        (cwf_weaken N (cwf_p N (F Γ) FA) ΠN)
      = cat_comp (cwf_weaken N (fmor F pA) (cm_ty G Π)) (tymor (F Γ) pi_path).1.
  Proof.
    unfold pi_ev_path1. rewrite !(tymor_concat N), !(assoc' (A := D)).
    rewrite (weaken_comp_tymor N ρ _ _ ΠN idpath), (weaken_along N (pm_rho_p P Γ A) ΠN).
    rewrite <- (tymor_concat N (pres_pi_ty h Γ A B)).
    exact (weaken_tymor N (fmor F pA) pi_path)^.
  Qed.

  Lemma pi_ev_path1_weaken_inv
    : cat_comp (tymor X pi_ev_path1^).1 (cwf_weaken N (fmor F pA) (cm_ty G Π))
      = cat_comp (cat_comp (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))
                    (cwf_weaken N (cwf_p N (F Γ) FA) ΠN))
          (tymor (F Γ) pi_path^).1.
  Proof.
    refine ((id_right _)^ @ _).
    rewrite <- (tymor_inv_r N pi_path), !(assoc (A := D)).
    rewrite (assoc' (A := D) (tymor X pi_ev_path1^).1), <- pi_ev_path1_weaken.
    rewrite !(assoc (A := D)), <- (tymor_concat N), concat_Vp.
    exact (ap (fun x => cat_comp (cat_comp x _) _) (id_left _)).
  Qed.

  (** [g[Fp]] is [(i⁻¹ g i)[p][ρ]] along the paths of the types. *)
  Lemma cm_pi_conj (g : ty_hom N (F Γ) (cm_ty G Π) (cm_ty G Π))
    : ty_comp N X (tymor X pi_ev_path1^)
        (ty_comp N X (ty_subst_hom N (fmor F pA) g) (tymor X pi_ev_path1))
      = ty_subst_hom N ρ (ty_subst_hom N (cwf_p N (F Γ) FA) (pi_endo g)).
  Proof.
    apply (ty_subst_hom_unique N ρ). apply (weaken_cancel N (cwf_p N (F Γ) FA) ΠN).
    - rewrite (assoc' (A := D) _ (ρw _)), (cwf_p_weaken N ρ), (assoc (A := D)).
      rewrite (ty_comp N X _ _).2, (assoc' (A := D) (ρw _)).
      rewrite (ty_subst_hom N (cwf_p N (F Γ) FA) (pi_endo g)).2. exact (cwf_p_weaken N ρ _)^.
    - change (cat_comp (cat_comp (cat_comp (tymor X pi_ev_path1^).1
                 (cat_comp (ty_subst_hom N (fmor F pA) g).1 (tymor X pi_ev_path1).1))
                 (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN)))
                 (cwf_weaken N (cwf_p N (F Γ) FA) ΠN)
              = cat_comp (cat_comp (ρw (ty_subst (cwf_ty N) (cwf_p N (F Γ) FA) ΠN))
                 (ty_subst_hom N (cwf_p N (F Γ) FA) (pi_endo g)).1)
                 (cwf_weaken N (cwf_p N (F Γ) FA) ΠN)).
      rewrite !(assoc' (A := D)), (ty_subst_hom_weaken N (cwf_p N (F Γ) FA) (pi_endo g)).
      rewrite !(assoc (A := D) (tymor X pi_ev_path1).1), pi_ev_path1_weaken, !(assoc (A := D)).
      rewrite (assoc' (A := D) (tymor X pi_ev_path1^).1), (ty_subst_hom_weaken N (fmor F pA) g).
      rewrite (assoc (A := D) (tymor X pi_ev_path1^).1), pi_ev_path1_weaken_inv.
      reflexivity.
  Qed.

  (** Lemma 4.23 for [F(Π(A, B))]: if [θ⁻¹ · g[Fp] · θ · F(ev) = F(ev)], then [g = id]. *)
  Theorem cm_pi_ev_endo_id (g : ty_hom N (F Γ) (cm_ty G Π) (cm_ty G Π))
    (hg : ty_comp N X (iso_inv (iso_is_iso (pm_theta P pA Π)))
            (ty_comp N X (ty_subst_hom N (fmor F pA) g)
               (ty_comp N X (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B))))
          = pm_ty_hom P (pi_ev M PS A B))
    : g = ty_id N (F Γ) (cm_ty G Π).
  Proof.
    set (K := ty_precategory N X).
    pose proof (cm_pi_ev pi_ev_path1 pi_ev_path2) as hT.
    (* [g[Fp] · θ · F(ev) = θ · F(ev)]. *)
    assert (h1 : cat_comp (A := K) (ty_subst_hom N (fmor F pA) g)
                   (cat_comp (A := K) (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B)))
                 = cat_comp (A := K) (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B))).
    { refine (_ @ ap (cat_comp (A := K) (iso_mor (pm_theta P pA Π))) hg).
      refine ((id_left (A := K) _)^ @ _).
      refine (ap (fun x => cat_comp (A := K) x _) (iso_sect (iso_is_iso (pm_theta P pA Π)))^ @ _).
      exact (assoc' (A := K) _ _ _). }
    change (cat_comp (A := K) (ty_subst_hom N (fmor F pA) g)
              (ty_comp N X (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B)))
            = ty_comp N X (iso_mor (pm_theta P pA Π)) (pm_ty_hom P (pi_ev M PS A B))) in h1.
    rewrite hT in h1. apply (ap pr1) in h1.
    change (cat_comp (ty_subst_hom N (fmor F pA) g).1
              (cat_comp (tymor X pi_ev_path1).1
                 (cat_comp (ty_subst_hom N ρ (pi_ev N PS' FA BN)).1 (tymor X pi_ev_path2).1))
            = cat_comp (tymor X pi_ev_path1).1
                (cat_comp (ty_subst_hom N ρ (pi_ev N PS' FA BN)).1 (tymor X pi_ev_path2).1)) in h1.
    (* Cancel the two paths: [e₁⁻¹ · g[Fp] · e₁ · ev[ρ] = ev[ρ]]. *)
    assert (h2 : cat_comp (tymor X pi_ev_path1^).1
                   (cat_comp (ty_subst_hom N (fmor F pA) g).1
                      (cat_comp (tymor X pi_ev_path1).1 (ty_subst_hom N ρ (pi_ev N PS' FA BN)).1))
                 = (ty_subst_hom N ρ (pi_ev N PS' FA BN)).1).
    { apply (ap (fun x => cat_comp (tymor X pi_ev_path1^).1 (cat_comp x (tymor X pi_ev_path2^).1)))
        in h1.
      rewrite !(assoc (A := D)) in h1.
      rewrite !(assoc' (A := D) _ (tymor X pi_ev_path2).1), (tymor_inv_r N pi_ev_path2) in h1.
      rewrite !(id_right (A := D)) in h1.
      pose proof (tymor_inv_r N pi_ev_path1^) as k. rewrite inv_V in k.
      rewrite k, (id_left (A := D)) in h1. rewrite !(assoc (A := D)). exact h1. }
    (* So [(i⁻¹ g i)[p] · ev = ev] over [FΓ.FA], and Lemma 4.23 applies. *)
    assert (h3 : ty_comp N _ (ty_subst_hom N (cwf_p N (F Γ) FA) (pi_endo g)) (pi_ev N PS' FA BN)
                 = pi_ev N PS' FA BN).
    { apply (ty_subst_hom_inj N ρ (pm_rho_inv P Γ A) (iso_retr (iso_is_iso (pm_rho P Γ A)))).
      rewrite (ty_subst_hom_comp N), <- cm_pi_conj. apply path_ext_over. cbn [pr1 ty_comp].
      rewrite !(assoc' (A := D)). exact h2. }
    pose proof (pi_ev_endo_id N PS' FA BN (pi_endo g) h3) as h4.
    apply (ap pr1) in h4. unfold pi_endo in h4. cbn [pr1 ty_comp] in h4.
    apply path_ext_over. cbn [pr1].
    transitivity (cat_comp (tymor (F Γ) pi_path).1
                    (cat_comp (cat_comp (tymor (F Γ) pi_path^).1
                                 (cat_comp g.1 (tymor (F Γ) pi_path).1))
                       (tymor (F Γ) pi_path^).1)).
    - rewrite !(assoc (A := D)), (tymor_inv_r N pi_path), (id_left (A := D)).
      rewrite !(assoc' (A := D)), (tymor_inv_r N pi_path). exact (id_right _)^.
    - rewrite h4. change ((ty_id N (F Γ) ΠN).1) with (cat_id (cwf_ext N (F Γ) ΠN)).
      rewrite (id_left (A := D)). exact (tymor_inv_r N pi_path).
  Qed.

End Eval.
