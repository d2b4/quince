(** Substitution as a functor between categories of types of a cwf.
    For [s : Δ -> Γ] and [B] over [Γ] the weakening square
    [s⁺ : Δ · B[s] -> Γ · B] over [s] is a pullback: a substitution
    [h : X -> Γ · B] over [t · s] restricts to a unique
    [X -> Δ · B[s]] over [t] whose composite with [s⁺] is [h], since
    both are determined by their projection and term, and [q[g · s⁺]]
    is [q[g]]. A morphism [f : Γ · A -> Γ · B] over [Γ] restricts in
    this way along [s⁺ · f], giving [f[s] : Δ · A[s] -> Δ · B[s]] over
    [Δ] with [f[s] · s⁺ = s⁺ · f]; by uniqueness this is a functor
    [Ty(Γ) -> Ty(Δ)], on objects [A ↦ A[s]].

    Original, following Clairambault and Dybjer, "The biequivalence of
    locally cartesian closed categories and Martin-Löf type theories",
    arXiv 1112.3456v1, Proposition 1 (page 6), the functor
    [T : C^op -> Cat] whose [T(γ)] sends [A] to [A[γ]] and
    [δ : Γ · A -> Γ · B] to [⟨p, q[δ⟨γ ∘ p, q⟩]⟩]: that is the
    restriction here of [s⁺ · f], written in composition order, and
    [ty_subst_hom_weaken] its characterization. The functor laws of
    each [T(γ)] are proved here; the paper's laws of [T] itself hold
    only up to the paths [A[id] = A] and [A[u · s] = A[s][u]], which
    [CwFPseudoMor] uses. Also Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, Definition 23 (page 34), whose
    isomorphisms [θ : FA[Fγ] ≅ F(A[γ])] live in these categories.

    Contents:
    1. Restriction along the weakening square
    2. Substitution as a functor

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFTypeCat.

Section TySubst.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Restriction along the weakening square *)

  (** [q[g · s⁺] = q[g]], as terms with their types. *)
  Lemma cwf_ext_tm_weaken_comp {Γ Δ X : C} (s : hom Δ Γ) (B : Ty Γ)
    (g : hom X (cwf_ext M Δ (ty_subst Ty s B)))
    : cwf_ext_tm M (cat_comp g (cwf_weaken M s B)) = cwf_ext_tm M g.
  Proof.
    refine (cwf_ext_tm_comp M g _ @ ap (total_tm_fmor M g) (cwf_ext_tm_weaken M s B) @ _).
    exact (cwf_ext_tm_subst M g)^.
  Qed.

  (** Maps into [Δ · B[s]] are equal when their projections and their composites with [s⁺] are. *)
  Lemma weaken_cancel {Γ Δ X : C} (s : hom Δ Γ) (B : Ty Γ)
    (g g' : hom X (cwf_ext M Δ (ty_subst Ty s B)))
    (e : cat_comp g (cwf_p M Δ _) = cat_comp g' (cwf_p M Δ _))
    (e' : cat_comp g (cwf_weaken M s B) = cat_comp g' (cwf_weaken M s B))
    : g = g'.
  Proof.
    apply (path_cwf_ext M g g' e).
    exact ((cwf_ext_tm_weaken_comp s B g)^ @ ap (cwf_ext_tm M) e' @ cwf_ext_tm_weaken_comp s B g').
  Qed.

  (** The restriction of [h] over [t · s]: [⟨t, q[h]⟩]. *)
  Definition ext_over_restrict {Γ Δ X : C} (s : hom Δ Γ) (B : Ty Γ) {t : hom X Δ}
    (h : ExtOver M (cat_comp t s) B) : ExtOver M t (ty_subst Ty s B)
    := let b := transport (fun B' => Tm (X; B'))
                  (ap (fun u => ty_subst Ty u B) h.2 @ ty_subst_comp Ty t s B)
                  (cwf_ext_mor M h.1).2 in
       (cwf_pair M t b; cwf_p_pair M t b).

  Example ext_over_restrict_mor {Γ Δ X : C} (s : hom Δ Γ) (B : Ty Γ) {t : hom X Δ}
    (h : ExtOver M (cat_comp t s) B)
    : (ext_over_restrict s B h).1
      = cwf_pair M t (transport (fun B' => Tm (X; B'))
                        (ap (fun u => ty_subst Ty u B) h.2 @ ty_subst_comp Ty t s B)
                        (cwf_ext_mor M h.1).2)
    := idpath.

  Lemma ext_over_restrict_weaken {Γ Δ X : C} (s : hom Δ Γ) (B : Ty Γ) {t : hom X Δ}
    (h : ExtOver M (cat_comp t s) B)
    : cat_comp (ext_over_restrict s B h).1 (cwf_weaken M s B) = h.1.
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M s B) @ assoc _ _ _ @ _).
      exact (ap (fun u => cat_comp u s) (ext_over_restrict s B h).2 @ h.2^).
    - refine (cwf_ext_tm_weaken_comp s B _ @ cwf_ext_tm_pair M t _ @ _).
      exact (total_transport_fwd M _ _).
  Qed.

  (** It is the only map over [t] whose composite with [s⁺] is [h]. *)
  Lemma ext_over_restrict_unique {Γ Δ X : C} (s : hom Δ Γ) (B : Ty Γ) {t : hom X Δ}
    (h : ExtOver M (cat_comp t s) B) (g : ExtOver M t (ty_subst Ty s B))
    (e : cat_comp g.1 (cwf_weaken M s B) = h.1)
    : g = ext_over_restrict s B h.
  Proof.
    apply path_ext_over. apply (weaken_cancel s B).
    - exact (g.2 @ (ext_over_restrict s B h).2^).
    - exact (e @ (ext_over_restrict_weaken s B h)^).
  Qed.

  (** * 2. Substitution as a functor *)

  Section Functor.

    Context {Γ Δ : C} (s : hom Δ Γ).

    (** [f[s]], the restriction of [s⁺ · f]. *)
    Definition ty_subst_hom {A B : Ty Γ} (f : ty_hom M Γ A B)
      : ty_hom M Δ (ty_subst Ty s A) (ty_subst Ty s B)
      := ext_over_restrict s B (t := cwf_p M Δ (ty_subst Ty s A))
           (cat_comp (cwf_weaken M s A) f.1;
            assoc' _ _ _ @ ap (cat_comp (cwf_weaken M s A)) f.2 @ cwf_p_weaken M s A).

    (** [f[s] · s⁺ = s⁺ · f]. *)
    Lemma ty_subst_hom_weaken {A B : Ty Γ} (f : ty_hom M Γ A B)
      : cat_comp (ty_subst_hom f).1 (cwf_weaken M s B) = cat_comp (cwf_weaken M s A) f.1.
    Proof. exact (ext_over_restrict_weaken s B _). Qed.

    Lemma ty_subst_hom_unique {A B : Ty Γ} (f : ty_hom M Γ A B)
      (g : ty_hom M Δ (ty_subst Ty s A) (ty_subst Ty s B))
      (e : cat_comp g.1 (cwf_weaken M s B) = cat_comp (cwf_weaken M s A) f.1)
      : g = ty_subst_hom f.
    Proof. unfold ty_subst_hom. apply ext_over_restrict_unique. exact e. Qed.

    Lemma ty_subst_hom_id (A : Ty Γ) : ty_subst_hom (ty_id M Γ A) = ty_id M Δ (ty_subst Ty s A).
    Proof.
      symmetry. apply ty_subst_hom_unique. exact (id_left _ @ (id_right _)^).
    Qed.

    Lemma ty_subst_hom_comp {A B D : Ty Γ} (f : ty_hom M Γ A B) (g : ty_hom M Γ B D)
      : ty_subst_hom (ty_comp M Γ f g) = ty_comp M Δ (ty_subst_hom f) (ty_subst_hom g).
    Proof.
      symmetry. apply ty_subst_hom_unique. cbn.
      refine (assoc' _ _ _ @ ap (cat_comp _) (ty_subst_hom_weaken g) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w g.1) (ty_subst_hom_weaken f) @ assoc' _ _ _).
    Qed.

    (** [A ↦ A[s]], [f ↦ f[s]]. *)
    Definition ty_subst_functor : Functor (ty_precategory M Γ) (ty_precategory M Δ)
      := Build_Functor (ty_precategory M Γ) (ty_precategory M Δ) (ty_subst Ty s)
           (fun A B f => ty_subst_hom f) ty_subst_hom_id (fun A B D f g => ty_subst_hom_comp f g).

    Example ty_subst_functor_ob (A : Ty Γ) : ty_subst_functor A = ty_subst Ty s A := idpath.

    Example ty_subst_functor_mor {A B : Ty Γ} (f : ty_hom M Γ A B)
      : fmor ty_subst_functor f = ty_subst_hom f
      := idpath.

  End Functor.

End TySubst.
