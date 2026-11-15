(** Pseudo cwf-morphisms. A pseudo cwf-morphism from [M] over [C] to [N]
    over [D] is a functor [F : C -> D] with maps [σ] on types and terms,
    [σ_Γ : Ty(Γ) -> Ty(FΓ)] and [σ : Tm(Γ, A) -> Tm(FΓ, σA)], that
    preserve the cwf structure up to isomorphism: isomorphisms
    [θ_{A,s} : σA[Fs] ≅ σ(A[s])] in the category of types over [FΔ]
    moving [σa[Fs]] to [σ(a[s])]; [F1] terminal, so [!F : 1 ≅ F1]; and
    the map [ρ_{Γ,A} = ⟨Fp, θ⁻¹(σq)⟩ : F(Γ · A) -> FΓ · σA] an
    isomorphism, so that [F(Γ · A)] with [Fp] and [θ⁻¹(σq)] is a
    comprehension of [σA]. With [ρ], [σ_Γ] extends to a functor
    [Ty(Γ) -> Ty(FΓ)], [f ↦ ρ_A⁻¹ · Ff · ρ_B]. The coherence laws say
    that [σ] is a pseudonatural transformation from [Γ ↦ Ty(Γ)] to
    [Γ ↦ Ty(FΓ)], with [θ] its structure isomorphisms: [θ_{-,s}] is
    natural in the type, [θ_{A,id}] is the identity and [θ_{A,u·s}] is
    [θ_{A,s}[Fu]] followed by [θ_{A[s],u}], up to the paths
    [A[id] = A] and [A[u · s] = A[s][u]] and [F]'s functor laws. The
    identity of a cwf is one, with [θ], [ρ] and [σ_Γ] identities.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 23 (page 34), which lists [θ], [!F] and
    [ρ] and refers the coherence diagrams to a "Definition 3.1" of
    Clairambault and Dybjer's paper; and Clairambault and Dybjer, "The
    biequivalence of locally cartesian closed categories and Martin-Löf
    type theories", arXiv 1112.3456v1, Definition 7 (page 8), which
    asks [F(Γ · A)], [F(p)] and [θ⁻¹(σq)] to be a comprehension and
    states the coherence only as "[σ] extended to the functor with
    [σ_Γ(f) = ρ F(f) ρ⁻¹] is a pseudonatural transformation". The three
    laws of the class [IsPseudoCwFMor] are this choice's reading of
    that sentence: the naturality of the structure isomorphisms and
    their unit and composition axioms, with the paths of the strict
    presheaf of types and [F]'s functor laws in place of the structure
    isomorphisms of the pseudofunctors. The comprehension condition is
    asked as [IsIso ρ], which is equivalent, since [ρ] is the map the
    universal property gives.

    Contents:
    1. The data
    2. The isomorphisms [!F] and [ρ], and [σ] on morphisms of types
    3. The coherence laws

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Terminal.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst.

(** * 1. The data *)

Section Data.

  Context `{Funext} {C D : PreCategory} (M : CwF C) (N : CwF D).

  Record PseudoCwFData := {
    pm_fun : Functor C D ;
    pm_ty : forall Γ : C, cwf_ty M Γ -> cwf_ty N (pm_fun Γ) ;
    pm_tm : forall (Γ : C) (A : cwf_ty M Γ), cwf_tm M (Γ; A) -> cwf_tm N (pm_fun Γ; pm_ty Γ A) ;
    pm_theta : forall (Γ Δ : C) (s : hom Δ Γ) (A : cwf_ty M Γ),
      Iso (C := ty_precategory N (pm_fun Δ))
        (ty_subst (cwf_ty N) (fmor pm_fun s) (pm_ty Γ A)) (pm_ty Δ (ty_subst (cwf_ty M) s A)) ;
    pm_tm_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : cwf_ty M Γ) (a : cwf_tm M (Γ; A)),
      ty_iso_tm N (pm_fun Δ) (pm_theta Γ Δ s A)
        (tm_subst (cwf_ty N) (cwf_tm N) (fmor pm_fun s) (pm_tm Γ A a))
      = pm_tm Δ _ (tm_subst (cwf_ty M) (cwf_tm M) s a) ;
    pm_empty : IsTerminal (pm_fun (cwf_empty M)) ;
    pm_ext : forall (Γ : C) (A : cwf_ty M Γ),
      IsIso (cwf_pair N (fmor pm_fun (cwf_p M Γ A))
               ((ty_iso_tm N _ (pm_theta Γ (cwf_ext M Γ A) (cwf_p M Γ A) A))^-1
                  (pm_tm _ _ (cwf_q M Γ A)))) }.

End Data.

Arguments pm_fun {_ C D M N} P : rename.
Arguments pm_ty {_ C D M N} P {Γ} A : rename.
Arguments pm_tm {_ C D M N} P {Γ A} a : rename.
Arguments pm_theta {_ C D M N} P {Γ Δ} s A : rename.
Arguments pm_tm_subst {_ C D M N} P {Γ Δ} s A a : rename.
Arguments pm_empty {_ C D M N} P : rename.
Arguments pm_ext {_ C D M N} P Γ A : rename.

(** * 2. The isomorphisms [!F] and [ρ], and [σ] on morphisms of types *)

(** [u · (f · g) · w = (u · f · r) · (r⁻¹ · g · w)]. *)
Lemma iso_conj_comp {X : PreCategory} {a b c c' d e : X} (u : hom a b) (f : hom b c) (g : hom c d)
  (w : hom d e) (r : Iso c c')
  : cat_comp (cat_comp u (cat_comp f g)) w
    = cat_comp (cat_comp (cat_comp u f) (iso_mor r))
        (cat_comp (cat_comp (iso_inv (iso_is_iso r)) g) w).
Proof.
  rewrite !assoc'. apply ap. apply ap.
  rewrite (assoc (iso_mor r)), (iso_sect (iso_is_iso r)), id_left. reflexivity.
Qed.

Section Derived.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N).

  Local Notation F := (pm_fun P).

  (** [!F : 1 ≅ F1]. *)
  Definition pm_bang : Iso (cwf_empty N) (F (cwf_empty M))
    := iso_terminal (cwf_empty_terminal N) (pm_empty P).

  Example pm_bang_mor : iso_mor pm_bang = @center _ (pm_empty P (cwf_empty N)) := idpath.

  (** [ρ_{Γ,A} : F(Γ · A) ≅ FΓ · σA]. *)
  Definition pm_rho (Γ : C) (A : cwf_ty M Γ)
    : Iso (F (cwf_ext M Γ A)) (cwf_ext N (F Γ) (pm_ty P A))
    := Build_Iso _ _ _ _ (pm_ext P Γ A).

  Example pm_rho_mor (Γ : C) (A : cwf_ty M Γ)
    : iso_mor (pm_rho Γ A)
      = cwf_pair N (fmor F (cwf_p M Γ A))
          ((ty_iso_tm N _ (pm_theta P (cwf_p M Γ A) A))^-1 (pm_tm P (cwf_q M Γ A)))
    := idpath.

  (** [ρ] preserves the projections. *)
  Lemma pm_rho_p (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (iso_mor (pm_rho Γ A)) (cwf_p N _ _) = fmor F (cwf_p M Γ A).
  Proof. exact (cwf_p_pair N _ _). Qed.

  Lemma pm_rho_inv_p (Γ : C) (A : cwf_ty M Γ)
    : cat_comp (iso_inv (iso_is_iso (pm_rho Γ A))) (fmor F (cwf_p M Γ A)) = cwf_p N _ _.
  Proof.
    refine (ap (cat_comp _) (pm_rho_p Γ A)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (iso_retr (iso_is_iso (pm_rho Γ A))) @ id_left _).
  Qed.

  (** [σ_Γ(f) = ρ_A⁻¹ · Ff · ρ_B]. *)
  Definition pm_ty_hom {Γ : C} {A B : cwf_ty M Γ} (f : ty_hom M Γ A B)
    : ty_hom N (F Γ) (pm_ty P A) (pm_ty P B)
    := (cat_comp (cat_comp (iso_inv (iso_is_iso (pm_rho Γ A))) (fmor F f.1)) (iso_mor (pm_rho Γ B));
        assoc' _ _ _ @ ap (cat_comp _) (pm_rho_p Γ B) @ assoc' _ _ _
        @ ap (cat_comp _) ((fmor_comp F f.1 _)^ @ ap (fmor F) f.2) @ pm_rho_inv_p Γ A).

  Example pm_ty_hom_mor {Γ : C} {A B : cwf_ty M Γ} (f : ty_hom M Γ A B)
    : (pm_ty_hom f).1
      = cat_comp (cat_comp (iso_inv (iso_is_iso (pm_rho Γ A))) (fmor F f.1)) (iso_mor (pm_rho Γ B))
    := idpath.

  Lemma pm_ty_hom_id {Γ : C} (A : cwf_ty M Γ) : pm_ty_hom (ty_id M Γ A) = ty_id N (F Γ) (pm_ty P A).
  Proof.
    apply path_ext_over. cbn.
    refine (ap (fun w => cat_comp (cat_comp _ w) _) (fmor_id F _) @ _).
    exact (ap (fun w => cat_comp w _) (id_right _) @ iso_retr (iso_is_iso (pm_rho Γ A))).
  Qed.

  Lemma pm_ty_hom_comp {Γ : C} {A B E : cwf_ty M Γ} (f : ty_hom M Γ A B) (g : ty_hom M Γ B E)
    : pm_ty_hom (ty_comp M Γ f g) = ty_comp N (F Γ) (pm_ty_hom f) (pm_ty_hom g).
  Proof.
    apply path_ext_over.
    refine (ap (fun w => cat_comp (cat_comp _ w) _) (fmor_comp F f.1 g.1) @ _).
    exact (iso_conj_comp _ _ _ _ (pm_rho Γ B)).
  Qed.

  (** [σ_Γ : Ty(Γ) -> Ty(FΓ)]. *)
  Definition pm_ty_functor (Γ : C) : Functor (ty_precategory M Γ) (ty_precategory N (F Γ))
    := Build_Functor (ty_precategory M Γ) (ty_precategory N (F Γ)) (pm_ty P (Γ := Γ))
         (fun A B f => pm_ty_hom f) pm_ty_hom_id (fun A B E f g => pm_ty_hom_comp f g).

  Example pm_ty_functor_mor {Γ : C} {A B : cwf_ty M Γ} (f : ty_hom M Γ A B)
    : fmor (pm_ty_functor Γ) f = pm_ty_hom f
    := idpath.

  (** * 3. The coherence laws *)

  (** [σA[F id] = σA = σ(A[id])]. *)
  Definition pm_theta_id_path (Γ : C) (A : cwf_ty M Γ)
    : ty_subst (cwf_ty N) (fmor F (cat_id Γ)) (pm_ty P A) = pm_ty P (ty_subst (cwf_ty M) (cat_id Γ) A)
    := ap (fun w => ty_subst (cwf_ty N) w (pm_ty P A)) (fmor_id F Γ) @ ty_subst_id (cwf_ty N) _
       @ (ap (pm_ty P) (ty_subst_id (cwf_ty M) A))^.

  (** [σA[Fs][Fu] = σA[F(u · s)]]. *)
  Definition pm_theta_comp_src {Γ Δ Θ : C} (u : hom Θ Δ) (s : hom Δ Γ) (A : cwf_ty M Γ)
    : ty_subst (cwf_ty N) (fmor F u) (ty_subst (cwf_ty N) (fmor F s) (pm_ty P A))
      = ty_subst (cwf_ty N) (fmor F (cat_comp u s)) (pm_ty P A)
    := (ty_subst_comp (cwf_ty N) (fmor F u) (fmor F s) _)^
       @ ap (fun w => ty_subst (cwf_ty N) w (pm_ty P A)) (fmor_comp F u s)^.

  (** [σ(A[s][u]) = σ(A[u · s])]. *)
  Definition pm_theta_comp_tgt {Γ Δ Θ : C} (u : hom Θ Δ) (s : hom Δ Γ) (A : cwf_ty M Γ)
    : pm_ty P (ty_subst (cwf_ty M) u (ty_subst (cwf_ty M) s A))
      = pm_ty P (ty_subst (cwf_ty M) (cat_comp u s) A)
    := ap (pm_ty P) (ty_subst_comp (cwf_ty M) u s A)^.

  Local Notation tymor e := (iso_mor (idtoiso (C := ty_precategory N _) e)).

  Example pm_theta_id_path_tymor (Γ : C) (A : cwf_ty M Γ)
    : tymor (pm_theta_id_path Γ A) = idtomor (A := ty_precategory N (F Γ)) (pm_theta_id_path Γ A)
    := idtoiso_mor _.

  Class IsPseudoCwFMor := {
    pm_theta_nat : forall (Γ Δ : C) (s : hom Δ Γ) (A B : cwf_ty M Γ) (f : ty_hom M Γ A B),
      ty_comp N (F Δ) (ty_subst_hom N (fmor F s) (pm_ty_hom f)) (iso_mor (pm_theta P s B))
      = ty_comp N (F Δ) (iso_mor (pm_theta P s A)) (pm_ty_hom (ty_subst_hom M s f)) ;
    pm_theta_unit : forall (Γ : C) (A : cwf_ty M Γ),
      iso_mor (pm_theta P (cat_id Γ) A) = tymor (pm_theta_id_path Γ A) ;
    pm_theta_comp : forall (Γ Δ Θ : C) (u : hom Θ Δ) (s : hom Δ Γ) (A : cwf_ty M Γ),
      ty_comp N (F Θ) (tymor (pm_theta_comp_src u s A)) (iso_mor (pm_theta P (cat_comp u s) A))
      = ty_comp N (F Θ) (ty_subst_hom N (fmor F u) (iso_mor (pm_theta P s A)))
          (ty_comp N (F Θ) (iso_mor (pm_theta P u (ty_subst (cwf_ty M) s A)))
             (tymor (pm_theta_comp_tgt u s A))) }.

End Derived.

Arguments IsPseudoCwFMor {_ C D M N} P : rename.

Record PseudoCwFMor `{Funext} {C D : PreCategory} (M : CwF C) (N : CwF D) := {
  pcm_data :> PseudoCwFData M N ;
  pcm_coh : IsPseudoCwFMor pcm_data }.
