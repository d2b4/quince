(** The condition of a glued Π-term, read through abstraction. For a
    pseudo cwf-morphism [Q : N -> M] preserving Π-types by isomorphisms
    [i_{B,B₂}] ([PseudoPreservesPi]), a glued type [z = (A, B, ψ)] over
    [(Γ, X, φ)] and [z₂ = (A₂, B₂, ψ₂)] over [(Γ.A, X.B, φ⁺)], a term
    [c] of [Π(A, A₂)] and a term [d] of [Π(B, B₂)] satisfy the condition
    of a glued term of the glued Π-type, [ψ_Π(c) = Q(d)[φ]], exactly
    when [⟨id, λ⁻¹c⟩ · φ⁺⁺ = φ⁺ · F⟨id, λ⁻¹d⟩] ([glue_pi_cond]): both
    sides of the condition, moved by [i_{B,B₂}[φ]], are read as maps of
    terms ([CwFPiMaps.pi_tm_map]) at [φ] and followed by
    [R = (ρ⁻¹)⁺ · ρ⁻¹]; the side of [c] gives [ψ⁻¹ · ⟨id, λ⁻¹c⟩ · φ⁺⁺]
    by [CwFGluePiMap.glue_pi_map] at the identity
    ([glue_pi_cond_m]), and the side of [d] gives
    [φ_w · ρ⁻¹ · F⟨id, λ⁻¹d⟩] by the equation [ppi_unlam] of [i]
    ([glue_pi_cond_n]). The map [⟨id, a⟩ · φ⁺⁺ = φ⁺ · F⟨id, b⟩] is in turn
    the condition [ψ₂(a) = Q(b)[φ⁺]] of a glued term of [z₂]
    ([glue_sect_cond]), so [(λa, λb)] is a glued term of [Π(z, z₂)]
    exactly when [(a, b)] is one of [z₂] ([glue_pi_cond_lam]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    abstraction on the glued Π-type, whose isomorphism [ψ_{Π(A,B)}] is
    that of section 4.4.1 (page 22).

    Contents:
    1. Tools: maps of substituted terms and of images of terms, the
       condition of a glued term as a square
    2. The two sides of the condition
    3. The condition

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful Comma.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFTySubstLaws CwFPseudoMor CwFPi CwFPiMaps CwFPiIsoTy CwFPseudoPreserves CwFPseudoPiStable
  CwFPseudoSigmaTm CwFGlueTy CwFGlueTm CwFGlueLift CwFGlueExt CwFGlue CwFGlueId
  CwFGlueSigmaPair CwFGluePiTy CwFGluePiMap.

(** * 1. Tools: maps of substituted terms and of images of terms, the condition of a glued
      term as a square *)

(** The map of [c[s]], a term of [Π(A, B)[s]], is [s⁺ · ⟨id, λ⁻¹c⟩]. *)
Lemma pi_tm_map_subst_tm `{Funext} {C : PreCategory} (M : CwF C) (Q : PiStr M) {Γ Δ : C}
  {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)} (s : hom Δ Γ) (c : cwf_tm M (Γ; pi_ty Q A B))
  : (pi_tm_map M Q B s (tm_subst (cwf_ty M) (cwf_tm M) s c)).1
    = cat_comp (cwf_weaken M s A) (cwf_inst M (pi_unlam M Q c)).
Proof.
  apply path_cwf_ext.
  - refine (cwf_p_pair M _ _ @ _).
    exact ((ap (cat_comp _) (cwf_p_inst M _) @ id_right _)^ @ assoc _ _ _).
  - refine (cwf_ext_tm_pair M _ _ @ _).
    refine (_ @ (cwf_ext_tm_comp M _ _)^).
    refine (_ @ ap (total_tm_fmor M _) (cwf_ext_tm_inst M _)^).
    exact (ap (exist (fun T => cwf_tm M (_; T)) _) (pi_unlam_subst M Q s c)).
Qed.

(** [⟨id, σ(t)[ρ⁻¹]⟩ · R = ρ⁻¹ · F⟨id, t⟩], for [R = (ρ⁻¹)⁺ · ρ⁻¹]. *)
Lemma pm_inst_unrho `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D}
  (P : PseudoCwFData M N) `{!IsPseudoCwFMor P}
  {Γ : C} {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)} (t : cwf_tm M (cwf_ext M Γ A; B))
  : cat_comp (cwf_inst N (tm_subst (cwf_ty N) (cwf_tm N) (pm_rho_inv P Γ A) (pm_tm P t)))
      (pm_pi_unrho P A B)
    = cat_comp (pm_rho_inv P Γ A) (fmor (pm_fun P) (cwf_inst M t)).
Proof.
  unfold pm_pi_unrho. refine (assoc _ _ _ @ _).
  refine (ap (fun w => cat_comp w _) (cwf_inst_subst N _ _)^ @ assoc' _ _ _ @ _).
  exact (ap (cat_comp _) (pm_inst_rho_inv P t)).
Qed.

(** [e · e⁻¹ = id] on comprehensions, and a path of types cancelled on the left. *)
Lemma ext_along_pV `{Funext} {C : PreCategory} (M : CwF C) {Δ : C} {Y Y' : cwf_ty M Δ}
  (e : Y = Y')
  : cat_comp (ext_along M e) (ext_along M e^) = cat_id _.
Proof. destruct e. exact (id_left _). Qed.

Lemma tymor_cancel `{Funext} {C : PreCategory} (M : CwF C) {Δ Θ : C} {Y Y' : cwf_ty M Δ}
  (e : Y = Y') (f g : hom (cwf_ext M Δ Y') Θ)
  (E : cat_comp (iso_mor (idtoiso (C := ty_precategory M Δ) e)).1 f
       = cat_comp (iso_mor (idtoiso (C := ty_precategory M Δ) e)).1 g)
  : f = g.
Proof. destruct e. exact ((id_left _)^ @ E @ id_left _). Qed.

Section GlueSect.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).

  (** The condition [ψ(a) = Q(b)[φ]] of a glued term is the square
      [⟨id, a⟩ · φ⁺ = φ · F⟨id, b⟩] of the map [(⟨id, a⟩, ⟨id, b⟩)] of glued contexts. *)
  Lemma glue_sect_cond {y : glue_ctx P} (w : GlueTy P y) (a : TmM (y.1; w.1))
    (b : cwf_tm N (y.2.1; w.2.1))
    : ty_iso_tm M y.1 w.2.2 a = tm_subst TyM TmM y.2.2 (pm_tm P b)
      <-> cat_comp (cwf_inst M a) (glue_plus P y.2.2 w.1 w.2.1 w.2.2)
          = cat_comp y.2.2 (fmor F (cwf_inst N b)).
  Proof.
    split.
    - intro K.
      set (t := ((w; (a; (b; K))); idpath) : cwf_tm (cwf_glue P) (y; w)).
      pose proof ((cwf_inst (cwf_glue P) t).2) as Sq. cbn in Sq.
      rewrite (glue_inst_m P t), (glue_inst_n P t) in Sq. exact Sq.
    - intro K.
      exact (glue_cond_of_sect P (((cwf_inst M a, cwf_inst N b); K)
                                    : hom y (cwf_ext (cwf_glue P) y w)) a b idpath idpath).
  Qed.

End GlueSect.

Section GluePiCond.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QN : PiStr N) (QM : PiStr M) (h : PseudoPreservesPi P QN QM).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  Context {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation Γ := x.1.
  Local Notation X := x.2.1.
  Local Notation φ := x.2.2.
  Local Notation A := z.1.
  Local Notation B := z.2.1.
  Local Notation ψ := z.2.2.
  Local Notation A₂ := z₂.1.
  Local Notation B₂ := z₂.2.1.
  Local Notation QB := (pm_ty P B).
  Local Notation QB₂ := (pm_ty P B₂).
  Local Notation φw := (cwf_weaken M φ QB).
  Local Notation φp := (glue_plus P φ A B ψ).
  Local Notation TQ := (pi_ty QM QB (pm_ty_ext P B₂)).

  (** * 2. The two sides of the condition *)

  (** The side of [d]: the map of [i(Q(d))[φ]], followed by [R], is [φ_w · ρ⁻¹ · F⟨id, λ⁻¹d⟩]. *)
  Lemma glue_pi_cond_n (d : cwf_tm N (X; pi_ty QN B B₂))
    : cat_comp (pi_tm_map M QM (pm_ty_ext P B₂) φ
                  (tm_subst TyM TmM φ (ty_iso_tm M (F X) (ppi_iso h X B B₂) (pm_tm P d)))).1
        (pm_pi_unrho P B B₂)
      = cat_comp φw (cat_comp (pm_rho_inv P X B) (fmor F (cwf_inst N (pi_unlam N QN d)))).
  Proof.
    refine (ap (fun w => cat_comp w _) (pi_tm_map_subst_tm M QM φ _) @ assoc' _ _ _ @ _).
    apply ap.
    refine (ap (fun t => cat_comp (cwf_inst M t) _) (ppi_unlam h X B B₂ d)^ @ _).
    pose proof (pcm_coh _ _ P).
    exact (pm_inst_unrho P _).
  Qed.

  (** The side of [c]: the map of its image in [Π(QB, QB₂[ρ⁻¹])[φ]], followed by [R], is
      [ψ⁻¹ · ⟨id, λ⁻¹c⟩ · φ⁺⁺]. *)
  Lemma glue_pi_cond_m (c : TmM (Γ; pi_ty QM A A₂))
    : cat_comp (pi_tm_map M QM (pm_ty_ext P B₂) φ
                  (tm_along M Γ (tymor Γ (glue_pi_cmp_path P QM z z₂))
                     (tm_along M Γ (iso_mor (glue_pi_iso_m P QM z z₂)) c))).1
        (pm_pi_unrho P B B₂)
      = cat_comp (iso_inv (iso_is_iso ψ)).1
          (cat_comp (cwf_inst M (pi_unlam M QM c)) (glue_plus P φp A₂ B₂ z₂.2.2)).
  Proof.
    pose proof (glue_pi_map P QM z z₂ (cat_id Γ) (tm_subst TyM TmM (cat_id Γ) c)) as G.
    rewrite <- !(tm_along_subst M) in G.
    set (T1 := tm_along M Γ (tymor Γ (glue_pi_cmp_path P QM z z₂))
                 (tm_along M Γ (iso_mor (glue_pi_iso_m P QM z z₂)) c)) in *.
    rewrite (pi_tm_map_subst M QM (pm_ty_ext P B₂) (cat_id Γ) φ T1 _ (total_transport M _ _))
      in G.
    rewrite (pi_tm_map_subst_tm M QM (cat_id Γ) c) in G.
    cbn [ext_over_restr pr1] in G. unfold pi_restr in G.
    rewrite !assoc in G. rewrite (ext_along_pV M), id_left in G.
    rewrite (ty_subst_hom_weaken M (cat_id Γ) (iso_inv (iso_is_iso ψ))) in G.
    rewrite !(cwf_weaken_cat_id M) in G.
    apply (tymor_cancel M (ty_subst_id TyM (ty_subst TyM φ QB))).
    unfold pm_pi_unrho, glue_plus. rewrite !assoc. exact G.
  Qed.

  (** * 3. The condition *)

  (** [ψ_Π(c) = Q(d)[φ]] exactly when [⟨id, λ⁻¹c⟩ · φ⁺⁺ = φ⁺ · F⟨id, λ⁻¹d⟩]. *)
  Theorem glue_pi_cond (c : TmM (Γ; pi_ty QM A A₂)) (d : cwf_tm N (X; pi_ty QN B B₂))
    : ty_iso_tm M Γ (glue_pi_iso P QN QM h z z₂) c = tm_subst TyM TmM φ (pm_tm P d)
      <-> cat_comp (cwf_inst M (pi_unlam M QM c)) (glue_plus P φp A₂ B₂ z₂.2.2)
          = cat_comp φp (fmor F (cwf_inst N (pi_unlam N QN d))).
  Proof.
    set (J := functor_on_iso (ty_subst_functor M φ) (ppi_iso h X B B₂)).
    set (T1 := tm_along M Γ (tymor Γ (glue_pi_cmp_path P QM z z₂))
                 (tm_along M Γ (iso_mor (glue_pi_iso_m P QM z z₂)) c)).
    set (T2 := tm_subst TyM TmM φ (ty_iso_tm M (F X) (ppi_iso h X B B₂) (pm_tm P d))).
    (* Move both sides by [i[φ]]: [T1 = T2]. *)
    assert (E1 : ty_iso_tm M Γ (glue_pi_iso P QN QM h z z₂) c = (ty_iso_tm M Γ J)^-1 T1).
    { change (tm_along M Γ (ty_comp M Γ (iso_mor (glue_pi_iso_m P QM z z₂))
                (ty_comp M Γ (tymor Γ (glue_pi_cmp_path P QM z z₂)) (iso_inv (iso_is_iso J))))
                c
              = (ty_iso_tm M Γ J)^-1 T1).
      rewrite !(tm_along_comp M). reflexivity. }
    assert (E2 : ty_iso_tm M Γ J (tm_subst TyM TmM φ (pm_tm P d)) = T2)
      by exact (tm_along_subst M φ _ _)^.
    assert (I1 : ty_iso_tm M Γ (glue_pi_iso P QN QM h z z₂) c = tm_subst TyM TmM φ (pm_tm P d)
                 <-> T1 = T2).
    { rewrite E1, <- E2. split.
      - intro K. rewrite <- K. symmetry. apply eisretr.
      - intro K. rewrite K. apply eissect. }
    (* Read them as maps of terms at [φ]. *)
    set (mp := pi_tm_map M QM (pm_ty_ext P B₂) φ).
    assert (I2 : T1 = T2 <-> (mp T1).1 = (mp T2).1).
    { split.
      - intro K. exact (ap (fun t => (mp t).1) K).
      - intro K. exact (equiv_inj mp (path_ext_over M _ _ K)). }
    (* Followed by [R], which cancels: [ρ⁻¹] is an isomorphism, and the maps agree after [p]. *)
    assert (I3 : (mp T1).1 = (mp T2).1
                 <-> cat_comp (mp T1).1 (pm_pi_unrho P B B₂)
                     = cat_comp (mp T2).1 (pm_pi_unrho P B B₂)).
    { split.
      - intro K. exact (ap (fun w => cat_comp w _) K).
      - intro K. unfold pm_pi_unrho in K. rewrite !assoc in K.
        apply (weaken_cancel M (pm_rho_inv P X B) QB₂).
        + exact ((mp T1).2 @ ((mp T2).2)^).
        + pose proof (ap (fun w => cat_comp w (iso_mor (pm_rho P (cwf_ext N X B) B₂))) K) as K'.
          cbn beta in K'. rewrite !assoc' in K'.
          rewrite (iso_retr (iso_is_iso (pm_rho P _ _))) in K'.
          rewrite !id_right in K'. exact K'. }
    (* The two sides, and [φ⁺ = ψ · φ_w · ρ⁻¹]. *)
    assert (Eφ : φp = cat_comp (iso_mor ψ).1 (cat_comp φw (pm_rho_inv P X B))).
    { unfold glue_plus. rewrite (cwf_glue_pair_iso P φ A B ψ), (glue_pair_id_weaken P φ B).
      apply assoc'. }
    assert (S : cat_comp (iso_mor ψ).1 (iso_inv (iso_is_iso ψ)).1 = cat_id _)
      by exact (ap pr1 (iso_sect (iso_is_iso ψ))).
    assert (I4 : cat_comp (mp T1).1 (pm_pi_unrho P B B₂) = cat_comp (mp T2).1 (pm_pi_unrho P B B₂)
                 <-> cat_comp (cwf_inst M (pi_unlam M QM c)) (glue_plus P φp A₂ B₂ z₂.2.2)
                     = cat_comp φp (fmor F (cwf_inst N (pi_unlam N QN d)))).
    { unfold mp, T1, T2. rewrite (glue_pi_cond_m c), (glue_pi_cond_n d).
      set (pp := glue_plus P φp A₂ B₂ z₂.2.2). rewrite Eφ. split.
      - intro K. pose proof (ap (cat_comp (iso_mor ψ).1) K) as K'. cbn beta in K'.
        rewrite assoc, S, id_left in K'. rewrite K'. rewrite !assoc. reflexivity.
      - intro K. rewrite K. rewrite !assoc.
        rewrite (ap pr1 (iso_retr (iso_is_iso ψ))
                 : cat_comp (iso_inv (iso_is_iso ψ)).1 (iso_mor ψ).1 = cat_id _).
        rewrite id_left. reflexivity. }
    exact (iff_compose I1 (iff_compose I2 (iff_compose I3 I4))).
  Qed.

  (** [(λa, λb)] satisfies the condition of [Π(z, z₂)] exactly when [(a, b)] satisfies that of
      [z₂]. *)
  Corollary glue_pi_cond_lam (a : TmM (cwf_ext M Γ A; A₂)) (b : cwf_tm N (cwf_ext N X B; B₂))
    : ty_iso_tm M Γ (glue_pi_iso P QN QM h z z₂) (pi_lam QM a)
      = tm_subst TyM TmM φ (pm_tm P (pi_lam QN b))
      <-> ty_iso_tm M (cwf_ext M Γ A) z₂.2.2 a = tm_subst TyM TmM φp (pm_tm P b).
  Proof.
    refine (iff_compose (glue_pi_cond (pi_lam QM a) (pi_lam QN b)) _).
    rewrite (eissect (pi_lam QM) a : pi_unlam M QM (pi_lam QM a) = a).
    rewrite (eissect (pi_lam QN) b : pi_unlam N QN (pi_lam QN b) = b).
    exact (iff_inverse (glue_sect_cond P z₂ a b)).
  Qed.

End GluePiCond.

