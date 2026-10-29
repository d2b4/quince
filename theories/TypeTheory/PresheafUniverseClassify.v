(** Small families are maps into the lifted presheaf. A small family
    over a presheaf [Γ], a presheaf of small codes on the elements of
    [Γ], is classified by the natural transformation [hs_char] that
    takes [ρ : Γ c] to the family along the map [y c → Γ] that [ρ]
    names; a natural transformation [τ : Γ → U] gives back the generic
    family [hs_el] along [τ]. The two are inverse, so the small families
    over [Γ] are equivalent to the maps [Γ → U], and the classification
    is natural in [Γ].

    Original over PresheafUniverse; the statements are Hofmann and
    Streicher, "Lifting Grothendieck universes" (unpublished note,
    spring 1997), p. 2: [sf(F) ≅ Ĉ(F, U)] naturally in [F], with
    [χ_I(x)(f : J → I) := G(⟨J, F(f)(x)⟩)] and [G(⟨I, x⟩) :=
    χ_I(x)(id_I)], which the note calls straightforward to check
    inverse.

    Contents:
    1. Small families are maps into the lifted presheaf
    2. Naturality in the context

    Layer: TypeTheory.
    Dependencies: PresheafUniverse, PresheafTypes; Categories Category,
    Functor, NaturalTransformation, FunctorCategory, Presheaf, Elements,
    Yoneda; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Presheaf Elements Yoneda.
From Quince.TypeTheory Require Import PresheafTypes PresheafUniverse.

Section Classification.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet) (K : PreCategory).

  Local Notation hs_ob := (hs_ob U0 El0 K).
  Local Notation hs_mor := (hs_mor U0 El0 K).
  Local Notation hs_presheaf := (hs_presheaf U0 El0 K).
  Local Notation hs_el := (hs_el U0 El0 K).
  Local Notation hs_slice_mor := (hs_slice_mor K).
  Local Notation hs_el_transport := (hs_el_transport U0 El0 K).
  Local Notation path_codepsh_pointwise := (path_codepsh_pointwise U0 El0).
  Local Notation cpsh_mor_elem := (cpsh_mor_elem U0 El0).
  Local Notation cpsh_mor_path := (cpsh_mor_path U0 El0).

  (** * 1. Small families are maps into the lifted presheaf *)

  Section Classify.

    Context (Γ : Functor (opposite K) hset_precategory).

    (** [χ_I(x)(f : J → I) := G(⟨J, F(f)(x)⟩)]: the family along the
        map [y I → Γ] that [x] names. *)
    Definition hs_char_at (A : CodePsh U0 El0 (elements Γ)) (c : opposite K) (ρ : Γ c)
      : hs_ob c
      := codepsh_pre U0 El0 (elements_on_nattrans (yoneda_inv K Γ c ρ)) A.

    Example hs_char_at_ob (A : CodePsh U0 El0 (elements Γ)) (c : opposite K) (ρ : Γ c)
      (e : elements (yoneda_obj K c))
      : cpsh_ob (hs_char_at A c ρ) e = cpsh_ob A (e.1; fmor Γ e.2 ρ) := idpath.

    Lemma hs_char_natural (A : CodePsh U0 El0 (elements Γ)) {c d : opposite K} (u : hom c d)
      (ρ : Γ c)
      : hs_char_at A d (fmor Γ u ρ) = hs_mor u (hs_char_at A c ρ).
    Proof.
      unshelve refine (path_codepsh_pointwise (hs_char_at A d (fmor Γ u ρ))
        (hs_mor u (hs_char_at A c ρ))
        (fun e : elements (yoneda_obj K d)
         => ap (fun v => cpsh_ob A (e.1; v)) (ap10 (fmor_comp Γ u e.2) ρ)^) _).
      intros a b f z.
      exact (cpsh_mor_elem A (ap10 (fmor_comp Γ u a.2) ρ)^ (ap10 (fmor_comp Γ u b.2) ρ)^
        (fmor (elements_on_nattrans (yoneda_inv K Γ d (fmor Γ u ρ))) f)
        (fmor (elements_on_nattrans (yoneda_inv K Γ c ρ))
           (fmor (elements_on_nattrans (yoneda_mor K u)) f))
        idpath _ _ z).
    Qed.

    Definition hs_char (A : CodePsh U0 El0 (elements Γ)) : NatTrans Γ hs_presheaf
      := Build_NatTrans _ _ Γ hs_presheaf (hs_char_at A)
           (fun c d u => path_forall _ _ (fun ρ => hs_char_natural A u ρ)).

    (** [G(⟨I, x⟩) := χ_I(x)(id_I)]: the generic family along [χ]. *)
    Definition hs_unchar (τ : NatTrans Γ hs_presheaf) : CodePsh U0 El0 (elements Γ)
      := codepsh_pre U0 El0 (elements_on_nattrans τ) hs_el.

    Example hs_unchar_ob (τ : NatTrans Γ hs_presheaf) (a : elements Γ)
      : cpsh_ob (hs_unchar τ) a = cpsh_ob (τ a.1 a.2) (a.1; cat_id a.1) := idpath.

    Lemma hs_unchar_char (A : CodePsh U0 El0 (elements Γ)) : hs_unchar (hs_char A) = A.
    Proof.
      unshelve refine (path_codepsh_pointwise (hs_unchar (hs_char A)) A
        (fun e : elements Γ => ap (fun v => cpsh_ob A (e.1; v)) (ap10 (fmor_id Γ e.1) e.2)) _).
      intros a b f z.
      cbn [hs_unchar codepsh_pre cpsh_mor hs_el]. unfold hs_el_mor.
      rewrite (transport_compose El0 (fun B : hs_ob (elements_on_nattrans (hs_char A) b).1
        => cpsh_ob B ((elements_on_nattrans (hs_char A) b).1;
                      cat_id (elements_on_nattrans (hs_char A) b).1))).
      rewrite <- transport_pp.
      unshelve refine (cpsh_mor_elem A (ap10 (fmor_id Γ a.1) a.2) _
        (fmor (elements_on_nattrans (yoneda_inv K Γ a.1 a.2)) (hs_slice_mor f.1)) f idpath _ _ z).
      exact (ap (fun h => fmor Γ h a.2) (@id_left K _ _ _ _ b.1 a.1 f.1) @ f.2).
    Qed.

    (** The codes of [hs_char (hs_unchar τ)] and of [τ] agree, by the
        naturality of [τ]. *)
    Lemma hs_char_unchar_ob (τ : NatTrans Γ hs_presheaf) (c : opposite K) (ρ : Γ c)
      (e : elements (yoneda_obj K c))
      : cpsh_ob (hs_char_at (hs_unchar τ) c ρ) e = cpsh_ob (τ c ρ) e.
    Proof.
      pose proof (ap (fun B : hs_ob e.1 => cpsh_ob B (e.1; cat_id e.1))
                    (ap10 (nt_natural τ e.2) ρ)) as P1.
      exact (P1 @ ap (fun v => cpsh_ob (τ c ρ) (e.1; v)) (@id_left K _ _ _ _ e.1 c e.2)).
    Defined. (* computes: hs_char_unchar_at unfolds it into its two paths *)

    Lemma hs_char_unchar_at (τ : NatTrans Γ hs_presheaf) (c : opposite K) (ρ : Γ c)
      : hs_char_at (hs_unchar τ) c ρ = τ c ρ.
    Proof.
      unshelve refine (path_codepsh_pointwise (hs_char_at (hs_unchar τ) c ρ) (τ c ρ)
        (hs_char_unchar_ob τ c ρ) _).
      intros a b f z.
      cbn [hs_char_at hs_unchar codepsh_pre cpsh_mor hs_el]. unfold hs_el_mor.
      refine (hs_el_transport _ _ _ @ _).
      refine (cpsh_mor_path (ap10 (nt_natural τ a.2) ρ) _ _ _
        (ap (fun B : hs_ob a.1 => cpsh_ob B (a.1; cat_id a.1)) (ap10 (nt_natural τ a.2) ρ)) z
        @ _).
      unfold hs_char_unchar_ob. cbv zeta.
      refine (_ @ ap (cpsh_mor (τ c ρ) f) (transport_pp El0 _ _ z)^).
      pose (pw := ap (fun k => cat_comp k a.2) (@id_left K _ _ _ _ b.1 a.1 f.1) @ f.2).
      exact (cpsh_mor_elem (τ c ρ) (@id_left K _ _ _ _ a.1 c a.2) pw
        (fmor (elements_on_nattrans (yoneda_mor K a.2)) (hs_slice_mor f.1)) f idpath _
        (ap (fun v => cpsh_ob (τ c ρ) (b.1; v)) pw) _).
    Qed.

    (** Hofmann and Streicher: [sf(F) ≅ Ĉ(F, U)]. *)
    Theorem hs_classify : CodePsh U0 El0 (elements Γ) <~> NatTrans Γ hs_presheaf.
    Proof.
      refine (equiv_adjointify hs_char hs_unchar _ hs_unchar_char).
      intro τ. apply path_nattrans; intro c. apply path_forall; intro ρ.
      exact (hs_char_unchar_at τ c ρ).
    Defined. (* data: an equivalence, applied as hs_char *)

    Example hs_classify_apply (A : CodePsh U0 El0 (elements Γ))
      : hs_classify A = hs_char A := idpath.

  End Classify.

  (** * 2. Naturality in the context *)

  (** The classification is natural in [Γ]: a family substituted along
      [σ] is classified by [σ] followed by its classifying map. *)
  Lemma hs_char_subst {Γ Δ : Functor (opposite K) hset_precategory} (σ : NatTrans Δ Γ)
    (A : CodePsh U0 El0 (elements Γ))
    : hs_char Δ (codepsh_pre U0 El0 (elements_on_nattrans σ) A)
      = nattrans_comp σ (hs_char Γ A).
  Proof.
    apply path_nattrans; intro c. apply path_forall; intro ρ.
    unshelve refine (path_codepsh_pointwise
      (hs_char_at Δ (codepsh_pre U0 El0 (elements_on_nattrans σ) A) c ρ) (hs_char_at Γ A c (σ c ρ))
      (fun e : elements (yoneda_obj K c)
       => ap (fun v => cpsh_ob A (e.1; v)) (ap10 (nt_natural σ e.2) ρ)) _).
    intros a b f z.
    exact (cpsh_mor_elem A (ap10 (nt_natural σ a.2) ρ) (ap10 (nt_natural σ b.2) ρ)
      (fmor (elements_on_nattrans σ) (fmor (elements_on_nattrans (yoneda_inv K Δ c ρ)) f))
      (fmor (elements_on_nattrans (yoneda_inv K Γ c (σ c ρ))) f) idpath _ _ z).
  Qed.

End Classification.
