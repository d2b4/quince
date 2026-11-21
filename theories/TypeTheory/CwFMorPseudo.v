(** Every strict cwf-morphism is a pseudo cwf-morphism. A strict
    morphism [F : M -> N] ([CwFMor]) preserves substitution of types,
    the empty context and comprehension on the nose, along paths
    [F(A[s]) = FA[Fs]], [F1 = 1] and [F(Γ · A) = FΓ · FA]. Read as a
    pseudo cwf-morphism ([PseudoCwFData]), its [θ_{A,s}] is the
    isomorphism of types of the first path reversed, [F1] is terminal
    along the second, and [ρ_{Γ,A} = ⟨Fp, θ⁻¹(Fq)⟩] is the morphism of
    the third, so it is an isomorphism. The coherence laws hold: the
    unit and composition laws because every [θ] is the morphism of a
    path of types, and these paths are equal in a set; naturality
    because [F] carries the weakening [s⁺ : Δ · A[s] -> Γ · A] to
    [(Fs)⁺] up to [ρ] and the path [F(A[s]) = FA[Fs]].

    Original, following Clairambault and Dybjer, "The biequivalence of
    locally cartesian closed categories and Martin-Löf type theories",
    arXiv 1112.3456v1, Definition 7 (page 8), as read in
    [CwFPseudoMor], where the pseudo notion weakens the strict one;
    and Castellan, Clairambault and Dybjer, "Categories with families:
    unityped, simply typed, dependently typed", arXiv 1904.00827v2,
    Definition 4 (pages 9-10), the strict morphisms of [CwFMorphism],
    and Definition 23 (page 34).

    Contents:
    1. Paths of types as morphisms of types
    2. The morphism [ρ] of a strict morphism
    3. Weakening
    4. The pseudo cwf-morphism

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Terminal IdtomorSquare FunctorUnitors.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFTypeCat
  CwFTySubst CwFMorphism CwFPseudoMor CwFPseudoMorId.

(** * 1. Paths of types as morphisms of types *)

Section TyPaths.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** The morphism of types of [B = B'] is the morphism of [Γ · B = Γ · B']. *)
  Lemma ty_idtomor_mor {Γ : C} {B B' : Ty Γ} (e : B = B')
    : (idtomor (A := ty_precategory M Γ) e).1 = idtomor (ap (cwf_ext M Γ) e).
  Proof. destruct e. reflexivity. Qed.

  Lemma ty_idtomor_p {Γ : C} {B B' : Ty Γ} (e : B = B')
    : cat_comp (idtomor (ap (cwf_ext M Γ) e)) (cwf_p M Γ B') = cwf_p M Γ B.
  Proof. destruct e. exact (id_left _). Qed.

  Lemma ty_idtomor_total_el {Γ : C} {B B' : Ty Γ} (e : B = B')
    : total_tm_fmor M (idtomor (ap (cwf_ext M Γ) e)) (cwf_total_el M Γ B') = cwf_total_el M Γ B.
  Proof. destruct e. exact (total_tm_fmor_id M _ _). Qed.

  (** Its isomorphism moves terms by transport. *)
  Lemma ty_iso_tm_idtoiso {Γ : C} {B B' : Ty Γ} (e : B = B') (b : Tm (Γ; B))
    : ty_iso_tm M Γ (idtoiso (C := ty_precategory M Γ) e) b = transport (fun X => Tm (Γ; X)) e b.
  Proof. destruct e. exact (tm_along_id M Γ B b). Qed.

  Lemma ty_iso_tm_idtoiso_inv {Γ : C} {B B' : Ty Γ} (e : B = B') (b : Tm (Γ; B'))
    : (ty_iso_tm M Γ (idtoiso (C := ty_precategory M Γ) e))^-1 b
      = transport (fun X => Tm (Γ; X)) e^ b.
  Proof. destruct e. exact (tm_along_id M Γ B b). Qed.

  (** Substitution carries the morphism of [B = B'] to that of [B[s] = B'[s]]. *)
  Lemma ty_subst_hom_idtomor {Γ Δ : C} (s : hom Δ Γ) {B B' : Ty Γ} (e : B = B')
    : ty_subst_hom M s (idtomor (A := ty_precategory M Γ) e)
      = idtomor (A := ty_precategory M Δ) (ap (ty_subst Ty s) e).
  Proof. destruct e. exact (ty_subst_hom_id M s B). Qed.

End TyPaths.

(** * 2. The morphism [ρ] of a strict morphism *)

(** The substitution of [X = Γ · A] is the pair it transports to [(p, q)]. *)
Lemma cwf_ext_mor_idtomor `{Funext} {D : PreCategory} (N : CwF D) {Γ X : D} {A : cwf_ty N Γ}
  (e : X = cwf_ext N Γ A) (x : cwf_ext_data N Γ A X)
  (h : transport (cwf_ext_data N Γ A) e x = (cwf_p N Γ A; cwf_q N Γ A))
  : cwf_ext_mor N (idtomor e) = x.
Proof.
  revert x h. rewrite <- (inv_V e). generalize (e^). clear e. intro e. destruct e.
  intros x h. cbn in h. refine (_ @ h^).
  exact (ap (cwf_ext_mor N) (cwf_pair_pq N Γ A)^ @ cwf_ext_mor_pair N _ _).
Qed.

Section Strict.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  Local Notation Fo := (cm_fun F).

  (** [ρ : F(Γ · A) -> FΓ · FA], the morphism of [cm_ext]. *)
  Definition cm_rho (Γ : C) (A : cwf_ty M Γ)
    : hom (Fo (cwf_ext M Γ A)) (cwf_ext N (Fo Γ) (cm_ty F A))
    := idtomor (cm_ext F Γ A).

  Example cm_rho_def (Γ : C) (A : cwf_ty M Γ) : cm_rho Γ A = idtomor (cm_ext F Γ A) := idpath.

  Lemma cm_rho_ext_mor (Γ : C) (A : cwf_ty M Γ)
    : cwf_ext_mor N (cm_rho Γ A)
      = (fmor Fo (cwf_p M Γ A);
         transport (fun B => cwf_tm N (Fo (cwf_ext M Γ A); B))
           (cm_ty_subst F (cwf_p M Γ A) A) (cm_tm F (cwf_q M Γ A))).
  Proof. exact (cwf_ext_mor_idtomor N _ _ (cm_ext_pq F Γ A)). Qed.

  Lemma cm_rho_p (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (cm_rho Γ A) (cwf_p N _ _) = fmor Fo (cwf_p M Γ A).
  Proof. exact (cm_rho_ext_mor Γ A)..1. Qed.

  Lemma cm_rho_tm (Γ : C) (A : cwf_ty M Γ)
    : cwf_ext_tm N (cm_rho Γ A) = cm_total F (cwf_total_el M Γ A).
  Proof.
    refine (ap (fun x : {s : hom (Fo (cwf_ext M Γ A)) (Fo Γ)
                         & cwf_tm N (Fo (cwf_ext M Γ A); ty_subst (cwf_ty N) s (cm_ty F A))} =>
                  ((ty_subst (cwf_ty N) x.1 (cm_ty F A); x.2) : total_tm_ob N _))
              (cm_rho_ext_mor Γ A) @ _).
    exact (total_transport_fwd N _ _).
  Qed.

  (** [⟨Fp, θ⁻¹(Fq)⟩ = ρ]. *)
  Lemma cm_rho_pair (Γ : C) (A : cwf_ty M Γ)
    : cwf_pair N (fmor Fo (cwf_p M Γ A))
        ((ty_iso_tm N _ (idtoiso (C := ty_precategory N _) (cm_ty_subst F (cwf_p M Γ A) A)^))^-1
           (cm_tm F (cwf_q M Γ A)))
      = cm_rho Γ A.
  Proof.
    apply path_cwf_ext.
    - exact (cwf_p_pair N _ _ @ (cm_rho_p Γ A)^).
    - refine (cwf_ext_tm_pair N _ _ @ _ @ (cm_rho_tm Γ A)^).
      rewrite ty_iso_tm_idtoiso_inv, inv_V. exact (total_transport_fwd N _ _).
  Qed.

  (** * 3. Weakening *)

  (** [F(s⁺) · ρ = ρ · j · (Fs)⁺], [j] the morphism of [F(A[s]) = FA[Fs]]. *)
  Lemma cm_weaken {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : cat_comp (fmor Fo (cwf_weaken M s A)) (cm_rho Γ A)
      = cat_comp (cm_rho Δ (ty_subst (cwf_ty M) s A))
          (cat_comp (idtomor (ap (cwf_ext N (Fo Δ)) (cm_ty_subst F s A)))
             (cwf_weaken N (fmor Fo s) (cm_ty F A))).
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (cm_rho_p Γ A) @ (fmor_comp Fo _ _)^ @ _).
      refine (ap (fmor Fo) (cwf_p_weaken M s A) @ fmor_comp Fo _ _ @ _).
      refine (_ @ (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken N _ _)))^).
      refine (_ @ (ap (cat_comp _) (assoc _ _ _ @ ap (fun w => cat_comp w _) (ty_idtomor_p N _)))^).
      exact (ap (fun w => cat_comp w (fmor Fo s)) (cm_rho_p Δ _)^ @ assoc' _ _ _).
    - refine (cwf_ext_tm_comp N _ _ @ ap (total_tm_fmor N _) (cm_rho_tm Γ A) @ _).
      refine ((cm_total_fmor F _ _)^
              @ ap (cm_total F) ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_weaken M s A) @ _).
      refine ((cm_rho_tm Δ _)^ @ cwf_ext_tm_subst N _ @ _).
      refine (ap (total_tm_fmor N _) (ty_idtomor_total_el N _)^ @ _).
      refine (ap (fun z => total_tm_fmor N _ (total_tm_fmor N _ z)) (cwf_ext_tm_weaken N _ _)^ @ _).
      refine (ap (total_tm_fmor N _) (cwf_ext_tm_comp N _ _)^ @ _).
      exact (cwf_ext_tm_comp N _ _)^.
  Qed.

  (** * 4. The pseudo cwf-morphism *)

  (** [θ_{A,s} : FA[Fs] ≅ F(A[s])], the isomorphism of [cm_ty_subst] reversed. *)
  Definition cm_theta {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : Iso (C := ty_precategory N (Fo Δ))
        (ty_subst (cwf_ty N) (fmor Fo s) (cm_ty F A)) (cm_ty F (ty_subst (cwf_ty M) s A))
    := idtoiso (C := ty_precategory N (Fo Δ)) (cm_ty_subst F s A)^.

  Example cm_theta_mor {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : iso_mor (cm_theta s A) = idtomor (A := ty_precategory N (Fo Δ)) (cm_ty_subst F s A)^
    := idtoiso_mor _.

  Definition cm_pseudo_data : PseudoCwFData M N
    := {| pm_fun := Fo ;
          pm_ty := fun Γ A => cm_ty F A ;
          pm_tm := fun Γ A a => cm_tm F a ;
          pm_theta := fun Γ Δ s A => cm_theta s A ;
          pm_tm_subst := fun Γ Δ s A a =>
            ty_iso_tm_idtoiso N _ _
            @ moveR_transport_V (fun B => cwf_tm N (Fo Δ; B)) _ _ _ (cm_tm_subst F s A a)^ ;
          pm_empty := transport IsTerminal (cm_empty F)^ (cwf_empty_terminal N) ;
          pm_ext := fun Γ A => transport IsIso (idtoiso_mor _ @ (cm_rho_pair Γ A)^)
                                 (iso_is_iso (idtoiso (cm_ext F Γ A))) |}.

  Example cm_pseudo_data_ty {Γ : C} (A : cwf_ty M Γ) : pm_ty cm_pseudo_data A = cm_ty F A
    := idpath.

  Lemma cm_pseudo_rho (Γ : C) (A : cwf_ty M Γ) : iso_mor (pm_rho cm_pseudo_data Γ A) = cm_rho Γ A.
  Proof. exact (cm_rho_pair Γ A). Qed.

End Strict.

Section Coherence.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  Local Notation Fo := (cm_fun F).
  Local Notation P := (cm_pseudo_data F).

  (** [ρ⁻¹ · ρ = id] and [ρ · ρ⁻¹ = id], with [ρ] the morphism of [cm_ext]. *)
  Lemma cm_pseudo_rho_retr (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (iso_inv (iso_is_iso (pm_rho P Γ A))) (cm_rho F Γ A) = cat_id _.
  Proof. exact (ap (cat_comp _) (cm_pseudo_rho F Γ A)^ @ iso_retr (iso_is_iso (pm_rho P Γ A))). Qed.

  Lemma cm_pseudo_rho_sect (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (cm_rho F Γ A) (iso_inv (iso_is_iso (pm_rho P Γ A))) = cat_id _.
  Proof.
    exact (ap (fun w => cat_comp w _) (cm_pseudo_rho F Γ A)^ @ iso_sect (iso_is_iso (pm_rho P Γ A))).
  Qed.

  (** [ρ⁻¹ · F(s⁺) = j · (Fs)⁺ · ρ⁻¹]. *)
  Lemma cm_pseudo_weaken_inv {Γ Δ : C} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : cat_comp (iso_inv (iso_is_iso (pm_rho P Δ (ty_subst (cwf_ty M) s A))))
        (fmor Fo (cwf_weaken M s A))
      = cat_comp
          (cat_comp (idtomor (ap (cwf_ext N (Fo Δ)) (cm_ty_subst F s A)))
             (cwf_weaken N (fmor Fo s) (cm_ty F A)))
          (iso_inv (iso_is_iso (pm_rho P Γ A))).
  Proof.
    refine ((id_right _)^ @ ap (cat_comp _) (cm_pseudo_rho_sect Γ A)^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (cm_weaken F s A)) @ _).
    exact (ap (fun w => cat_comp w _)
             (assoc _ _ _ @ ap (fun w => cat_comp w _) (cm_pseudo_rho_retr Δ _) @ id_left _)).
  Qed.

  Global Instance ispseudocwfmor_cm : IsPseudoCwFMor P.
  Proof.
    srapply Build_IsPseudoCwFMor.
    - intros Γ Δ s A B f.
      change (ty_comp N (Fo Δ) (ty_subst_hom N (fmor Fo s) (pm_ty_hom P f)) (iso_mor (cm_theta F s B))
              = ty_comp N (Fo Δ) (iso_mor (cm_theta F s A)) (pm_ty_hom P (ty_subst_hom M s f))).
      rewrite !cm_theta_mor.
      refine (idtomor_square_inv (C := ty_precategory N (Fo Δ))
                (cm_ty_subst F s A)^ (cm_ty_subst F s B)^ _ _ _).
      rewrite !inv_V. apply path_ext_over. apply (weaken_cancel N (fmor Fo s) (cm_ty F B)).
      { exact ((cat_comp (A := ty_precategory N (Fo Δ)) (idtomor (cm_ty_subst F s A))
                  (ty_subst_hom N (fmor Fo s) (pm_ty_hom P f))).2
               @ (cat_comp (A := ty_precategory N (Fo Δ)) (pm_ty_hom P (ty_subst_hom M s f))
                    (idtomor (cm_ty_subst F s B))).2^). }
      change (cat_comp (cat_comp (idtomor (A := ty_precategory N (Fo Δ)) (cm_ty_subst F s A)).1
                          (ty_subst_hom N (fmor Fo s) (pm_ty_hom P f)).1)
                (cwf_weaken N (fmor Fo s) (cm_ty F B))
              = cat_comp (cat_comp (pm_ty_hom P (ty_subst_hom M s f)).1
                            (idtomor (A := ty_precategory N (Fo Δ)) (cm_ty_subst F s B)).1)
                  (cwf_weaken N (fmor Fo s) (cm_ty F B))).
      rewrite !ty_idtomor_mor, !pm_ty_hom_mor.
      rewrite assoc', (ty_subst_hom_weaken N), pm_ty_hom_mor, !cm_pseudo_rho, !assoc'.
      rewrite <- (cm_weaken F s B).
      change (pm_fun P) with Fo.
      rewrite (assoc (fmor Fo _) (fmor Fo _)), <- fmor_comp, (ty_subst_hom_weaken M), fmor_comp.
      rewrite !assoc, (cm_pseudo_weaken_inv s A), !assoc'.
      reflexivity.
    - intros Γ A.
      refine (ap (fun e => iso_mor (idtoiso (C := ty_precategory N (Fo Γ)) e)) _).
      cbn. apply path_ishprop.
    - intros Γ Δ Θ u s A.
      change (cat_comp (A := ty_precategory N (Fo Θ))
                (iso_mor (idtoiso (C := ty_precategory N (Fo Θ)) (pm_theta_comp_src P u s A)))
                (iso_mor (cm_theta F (cat_comp u s) A))
              = cat_comp (A := ty_precategory N (Fo Θ))
                  (ty_subst_hom N (fmor Fo u) (iso_mor (cm_theta F s A)))
                  (cat_comp (A := ty_precategory N (Fo Θ))
                     (iso_mor (cm_theta F u (ty_subst (cwf_ty M) s A)))
                     (iso_mor (idtoiso (C := ty_precategory N (Fo Θ)) (pm_theta_comp_tgt P u s A))))).
      rewrite !cm_theta_mor, !idtoiso_mor, (ty_subst_hom_idtomor N).
      rewrite <- !idtomor_pp.
      apply ap. cbn. apply path_ishprop.
  Qed.

  (** Every strict cwf-morphism is a pseudo cwf-morphism. *)
  Definition cwfmor_pseudo : PseudoCwFMor M N := Build_PseudoCwFMor _ _ _ M N P _.

  Example cwfmor_pseudo_fun : pm_fun cwfmor_pseudo = Fo := idpath.

End Coherence.

(** The identity strict morphism gives the identity functor. *)
Example cwfmor_pseudo_id `{Funext} {C : PreCategory} (M : CwF C)
  : pm_fun (cwfmor_pseudo (cwfmor_id M)) = functor_identity C
  := idpath.

(** Its [θ] is the identity of [A[s]]. *)
Example cwfmor_pseudo_id_theta `{Funext} {C : PreCategory} (M : CwF C) {Γ Δ : C} (s : hom Δ Γ)
  (A : cwf_ty M Γ)
  : iso_mor (pm_theta (cwfmor_pseudo (cwfmor_id M)) s A) = ty_id M Δ (ty_subst (cwf_ty M) s A)
  := idpath.
