(** The lift through [φ⁺] of a glued comprehension. For a pseudo
    cwf-morphism [Q : N -> M] with functor of contexts [F], a glued
    context [(Γ, X, φ : Γ -> FX)] and a glued type [(A, B, ψ : A ≅
    Q(B)[φ])], the map [φ⁺ : Γ.A -> F(X.B)] ([glue_plus]) is
    [⟨p · φ, ψ[p](q)⟩ : Γ.A -> FX.Q(B)] ([cwf_glue_pair]) followed by [ρ⁻¹],
    the inverse of the comparison [ρ : F(X.B) ≅ FX.Q(B)]. It lies over
    [φ]: [p · φ = φ⁺ · F(p)] ([glue_plus_p]). The term of [v · ⟨p · φ,
    ψ[p](q)⟩] is [ψ[v · p]] applied to the term of [v]
    ([cwf_glue_pair_tm]), and since [ψ] is an isomorphism, [v] is determined
    by [v · p] and [v · φ⁺] ([glue_plus_unique]). Every [k : Δ -> F(X.B)]
    over [m · φ] lifts through [φ⁺] to [⟨m, ψ[m]⁻¹(t)⟩] with [t] the term
    of [k · ρ] ([glue_lift], [glue_lift_p], [glue_lift_plus]): the
    square of the comprehension of glued types is a pullback, the step
    from which [CwFGlueExt] proves that comprehension represents the
    glued terms.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical Methods
    in Computer Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1
    (pages 11-12), in place of that paper's induction on the rules.

    Contents:
    1. Moving terms along substituted morphisms of types
    2. The map φ⁺ and its terms
    3. The lift through φ⁺

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful MonoidalCoherence.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPseudoMor CwFTySubstLaws
  NaturalModelCwF CwFWeaken CwFPseudoSigmaTm.

(** * 1. Moving terms along substituted morphisms of types *)

Section Along.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  (** Morphisms of types equal up to paths move equal terms to equal terms, with their types. *)
  Lemma tm_along_total_path {Γ : C} {X X' Y Y' : Ty Γ} (g : ty_hom M Γ X Y)
    (g' : ty_hom M Γ X' Y') (e1 : X' = X) (e2 : Y = Y')
    (hg : g' = ty_comp M Γ (tymor Γ e1) (ty_comp M Γ g (tymor Γ e2)))
    (t : Tm (Γ; X)) (t' : Tm (Γ; X')) (h : ((X; t) : total_tm_ob M Γ) = (X'; t'))
    : ((Y; tm_along M Γ g t) : total_tm_ob M Γ) = (Y'; tm_along M Γ g' t').
  Proof.
    destruct e1, e2. rewrite hg, (ty_id_l M), (ty_id_r M).
    pose proof (total_path_transport M idpath _ _ h) as h'. cbn in h'. destruct h'. reflexivity.
  Qed.

  (** [f[s](a)[u] = f[u · s](a')] for [(A[s][u]; a[u]) = (A[u · s]; a')]. *)
  Lemma tm_along_subst_comp_total {Γ Δ Θ : C} (u : hom Θ Δ) (s : hom Δ Γ) {A B : Ty Γ}
    (f : ty_hom M Γ A B) (a : Tm (Δ; ty_subst Ty s A)) (a' : Tm (Θ; ty_subst Ty (cat_comp u s) A))
    (h : ((ty_subst Ty u (ty_subst Ty s A); tm_subst Ty Tm u a) : total_tm_ob M Θ)
         = (ty_subst Ty (cat_comp u s) A; a'))
    : total_tm_fmor M u ((ty_subst Ty s B; tm_along M Δ (ty_subst_hom M s f) a) : total_tm_ob M Δ)
      = (ty_subst Ty (cat_comp u s) B; tm_along M Θ (ty_subst_hom M (cat_comp u s) f) a').
  Proof.
    refine (tm_along_subst_total M u _ a @ _).
    exact (tm_along_total_path _ _ _ _ (ty_subst_hom_cat_comp M u s f) _ _ h).
  Qed.

End Along.

Section Lift.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    {Γ : C} {X : D} (φ : hom Γ (pm_fun P X)) (A : cwf_ty M Γ) (B : cwf_ty N X)
    (ψ : Iso (C := ty_precategory M Γ) A (ty_subst (cwf_ty M) φ (pm_ty P B))).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation QB := (pm_ty P B).
  Local Notation pA := (cwf_p M Γ A).
  Local Notation ρ := (pm_rho P X B).
  Local Notation ρinv := (iso_inv (iso_is_iso (pm_rho P X B))).

  (** * 2. The map φ⁺ and its terms *)

  (** [ψ[p](q)], a term of [Q(B)[p · φ]]. *)
  Definition glue_plus_tm : TmM (cwf_ext M Γ A; ty_subst TyM (cat_comp pA φ) QB)
    := transport (fun T => TmM (cwf_ext M Γ A; T)) (ty_subst_comp TyM pA φ QB)^
         (tm_along M _ (ty_subst_hom M pA (iso_mor ψ)) (cwf_q M Γ A)).

  Definition cwf_glue_pair : hom (cwf_ext M Γ A) (cwf_ext M (F X) QB)
    := cwf_pair M (cat_comp pA φ) glue_plus_tm.

  Example cwf_glue_pair_p : cat_comp cwf_glue_pair (cwf_p M (F X) QB) = cat_comp pA φ
    := cwf_p_pair M _ _.

  Definition glue_plus : hom (cwf_ext M Γ A) (F (cwf_ext N X B)) := cat_comp cwf_glue_pair ρinv.

  Example glue_plus_def : glue_plus = cat_comp cwf_glue_pair ρinv := idpath.

  Lemma glue_plus_rho : cat_comp glue_plus (iso_mor ρ) = cwf_glue_pair.
  Proof.
    unfold glue_plus. refine (assoc' _ _ _ @ _). rewrite (iso_retr (iso_is_iso ρ)). apply id_right.
  Qed.

  (** [φ⁺] lies over [φ]. *)
  Lemma glue_plus_p : cat_comp pA φ = cat_comp glue_plus (fmor F (cwf_p N X B)).
  Proof.
    unfold glue_plus. refine ((cwf_p_pair M _ _)^ @ _ @ assoc _ _ _).
    exact (ap (cat_comp cwf_glue_pair) (pm_rho_inv_p P X B)^).
  Qed.

  (** The term of [v · ⟨p · φ, ψ[p](q)⟩] is [ψ[v · p]] of the term of [v]. *)
  Lemma cwf_glue_pair_tm {Δ : C} (v : hom Δ (cwf_ext M Γ A))
    : cwf_ext_tm M (cat_comp v cwf_glue_pair)
      = (ty_subst TyM (cat_comp v pA) (ty_subst TyM φ QB);
         tm_along M Δ (ty_subst_hom M (cat_comp v pA) (iso_mor ψ)) (cwf_ext_mor M v).2).
  Proof.
    refine (cwf_ext_tm_comp M v cwf_glue_pair @ ap (total_tm_fmor M v) (cwf_ext_tm_pair M _ _) @ _).
    refine (ap (total_tm_fmor M v) (total_transport M (ty_subst_comp TyM pA φ QB) _) @ _).
    exact (tm_along_subst_comp_total M v pA (iso_mor ψ) _ _ (cwf_ext_tm_subst M v)^).
  Qed.

  (** Since [ψ[s]] is an isomorphism, the term [a] is determined by [ψ[s](a)]. *)
  Lemma glue_along_inj {Δ : C} {s s' : hom Δ Γ} (e : s = s') (a : TmM (Δ; ty_subst TyM s A))
    (a' : TmM (Δ; ty_subst TyM s' A))
    (h : ((ty_subst TyM s (ty_subst TyM φ QB); tm_along M Δ (ty_subst_hom M s (iso_mor ψ)) a)
           : total_tm_ob M Δ)
         = (ty_subst TyM s' (ty_subst TyM φ QB); tm_along M Δ (ty_subst_hom M s' (iso_mor ψ)) a'))
    : ((ty_subst TyM s A; a) : total_tm_ob M Δ) = (ty_subst TyM s' A; a').
  Proof.
    destruct e. pose proof (total_path_transport M idpath _ _ h) as h'.
    apply ap. exact (equiv_inj (ty_iso_tm M Δ (functor_on_iso (ty_subst_functor M s) ψ)) h').
  Qed.

  (** A map into [Γ.A] is determined by its projection and its composite with [φ⁺]. *)
  Lemma glue_plus_unique {Δ : C} (v w : hom Δ (cwf_ext M Γ A)) (e : cat_comp v pA = cat_comp w pA)
    (h : cat_comp v glue_plus = cat_comp w glue_plus)
    : v = w.
  Proof.
    apply (path_cwf_ext M v w e).
    refine (glue_along_inj e _ _ ((cwf_glue_pair_tm v)^ @ _ @ cwf_glue_pair_tm w)).
    apply ap.
    exact (ap (cat_comp v) glue_plus_rho^ @ assoc _ _ _ @ ap (fun u => cat_comp u _) h
           @ assoc' _ _ _ @ ap (cat_comp w) glue_plus_rho).
  Qed.

  (** * 3. The lift through φ⁺ *)

  Section Over.

    Context {Δ : C} (m : hom Δ Γ) (k : hom Δ (F (cwf_ext N X B)))
      (hk : cat_comp k (fmor F (cwf_p N X B)) = cat_comp m φ).

    (** [k · ρ] lies over [m · φ]. *)
    Definition glue_lift_path : cat_comp (cat_comp k (iso_mor ρ)) (cwf_p M (F X) QB) = cat_comp m φ
      := assoc' _ _ _ @ ap (cat_comp k) (pm_rho_p P X B) @ hk.

    (** [ψ[m]⁻¹] of the term of [k · ρ]. *)
    Definition glue_lift_tm : TmM (Δ; ty_subst TyM m A)
      := (ty_iso_tm M Δ (functor_on_iso (ty_subst_functor M m) ψ))^-1
           (transport (fun T => TmM (Δ; T))
              (ap (fun w => ty_subst TyM w QB) glue_lift_path @ ty_subst_comp TyM m φ QB)
              (cwf_ext_mor M (cat_comp k (iso_mor ρ))).2).

    Definition glue_lift : hom Δ (cwf_ext M Γ A) := cwf_pair M m glue_lift_tm.

    Example glue_lift_def : glue_lift = cwf_pair M m glue_lift_tm := idpath.

    Lemma glue_lift_p : cat_comp glue_lift pA = m.
    Proof. exact (cwf_p_pair M _ _). Qed.

    Lemma glue_lift_plus : cat_comp glue_lift glue_plus = k.
    Proof.
      apply (cancel_iso_r _ _ (iso_sect (iso_is_iso ρ))).
      refine (assoc' _ _ _ @ ap (cat_comp glue_lift) glue_plus_rho @ _).
      snapply path_cwf_ext.
      - refine (assoc' _ _ _ @ ap (cat_comp glue_lift) (cwf_p_pair M _ _) @ assoc _ _ _ @ _).
        exact (ap (fun u => cat_comp u φ) glue_lift_p @ glue_lift_path^).
      - refine (cwf_glue_pair_tm glue_lift @ _).
        refine (ap (fun w : {s : hom Δ Γ & TmM (Δ; ty_subst TyM s A)} =>
                      ((ty_subst TyM w.1 (ty_subst TyM φ QB);
                        tm_along M Δ (ty_subst_hom M w.1 (iso_mor ψ)) w.2) : total_tm_ob M Δ))
                  (cwf_ext_mor_pair M m glue_lift_tm) @ _).
        cbn [proj1 proj2]. unfold glue_lift_tm.
        refine (ap (fun t => ((_; t) : total_tm_ob M Δ))
                  (eisretr (ty_iso_tm M Δ (functor_on_iso (ty_subst_functor M m) ψ)) _) @ _).
        generalize (ap (fun w => ty_subst TyM w QB) glue_lift_path @ ty_subst_comp TyM m φ QB).
        intro e. exact (path_sigma' _ e^ (transport_Vp _ e _)).
    Qed.

    (** The lift is the only map over [m] whose composite with [φ⁺] is [k]. *)
    Lemma glue_lift_unique (v : hom Δ (cwf_ext M Γ A)) (hv : cat_comp v pA = m)
      (hv' : cat_comp v glue_plus = k)
      : v = glue_lift.
    Proof. exact (glue_plus_unique v glue_lift (hv @ glue_lift_p^) (hv' @ glue_lift_plus^)). Qed.

  End Over.

End Lift.
