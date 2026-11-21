(** The category of types over a context of a cwf. For [s : Δ -> Γ] and
    [B] over [Γ], the substitutions [f : Δ -> Γ · B] with [f · p = s]
    are the terms of [B[s]] over [Δ], by the universal property of
    comprehension. The types over [Γ] form a precategory [Ty(Γ)] whose
    morphisms from [A] to [B] are the substitutions [Γ · A -> Γ · B]
    over [Γ], so the terms of [B[p]] over [Γ · A]; composition is
    composition of substitutions and the identity the identity, so the
    laws are those of the base category. The sections of [p_A] are the
    terms of [A]; postcomposing a section with a morphism moves terms
    along it, functorially, and an isomorphism of types moves them by
    an equivalence.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 14 (page 21), the category [Ty(Γ)] of types
    and terms in context of an scwf, whose morphisms from [A] to [B] are
    the terms of [B] over [Γ · A], composed by [c ∘ b = c[⟨p, b⟩]], and
    the category [TyD(FΓ)] of types over a context that Definition 23
    (page 34) names for a cwf. In a cwf [B] must be weakened to
    [B[p]]; the morphisms here are the substitutions over [Γ], with
    [ty_hom_tm] the equivalence to Definition 14's terms.

    Contents:
    1. Substitutions over a substitution
    2. The category of types over a context
    3. Moving terms along morphisms of types

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFDemocratic.

Section TypeCat.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation p := (cwf_p M _).

  (** * 1. Substitutions over a substitution *)

  (** [f : Δ -> Γ · B] with [f · p = s]. *)
  Definition ExtOver {Γ Δ : C} (s : hom Δ Γ) (B : Ty Γ) : Type
    := {f : hom Δ (cwf_ext M Γ B) & cat_comp f (cwf_p M Γ B) = s}.

  Global Instance ishset_ext_over {Γ Δ : C} (s : hom Δ Γ) (B : Ty Γ) : IsHSet (ExtOver s B).
  Proof. unfold ExtOver. exact _. Qed.

  Definition path_ext_over {Γ Δ : C} {s : hom Δ Γ} {B : Ty Γ} (f g : ExtOver s B)
    : f.1 = g.1 -> f = g
    := fun e => path_sigma_hprop f g e.

  (** They are the terms of [B[s]]: [f ↦ q[f]]. *)
  Definition ext_over_tm {Γ Δ : C} (s : hom Δ Γ) (B : Ty Γ) : ExtOver s B <~> Tm (Δ; ty_subst Ty s B).
  Proof.
    srapply equiv_adjointify.
    - exact (fun f => transport (fun t => Tm (Δ; ty_subst Ty t B)) f.2 (cwf_ext_mor M f.1).2).
    - exact (fun b => (cwf_pair M s b; cwf_p_pair M s b)).
    - intro b. exact (cwf_q_pair M s b).
    - intros [f e]. apply path_ext_over. cbn. destruct e. exact (cwf_pair_ext_mor M f).
  Defined. (* data: its inverse computes to [cwf_pair] *)

  Example ext_over_tm_pair {Γ Δ : C} (s : hom Δ Γ) (B : Ty Γ) (b : Tm (Δ; ty_subst Ty s B))
    : ((ext_over_tm s B)^-1 b).1 = cwf_pair M s b
    := idpath.

  (** * 2. The category of types over a context *)

  Section Over.

    Context (Γ : C).

    (** Definition 14's morphisms [A -> B], as substitutions over [Γ]. *)
    Definition ty_hom (A B : Ty Γ) : Type := ExtOver (cwf_p M Γ A) B.

    Definition ty_id (A : Ty Γ) : ty_hom A A := (cat_id _; id_left _).

    Definition ty_comp {A B D : Ty Γ} (f : ty_hom A B) (g : ty_hom B D) : ty_hom A D
      := (cat_comp f.1 g.1; assoc' f.1 g.1 _ @ ap (cat_comp f.1) g.2 @ f.2).

    Example ty_comp_mor {A B D : Ty Γ} (f : ty_hom A B) (g : ty_hom B D)
      : (ty_comp f g).1 = cat_comp f.1 g.1
      := idpath.

    Definition ty_precategory : PreCategory.
    Proof.
      srefine (@Build_PreCategory (Ty Γ) ty_hom ty_id (fun A B D f g => ty_comp f g) _).
      srapply Build_IsPreCategory.
      - intros A B f. apply path_ext_over. exact (id_left f.1).
      - intros A B f. apply path_ext_over. exact (id_right f.1).
      - intros A B D E f g h. apply path_ext_over. exact (assoc f.1 g.1 h.1).
    Defined. (* data: its morphisms and composition compute *)

    Example ty_precategory_hom (A B : Ty Γ) : @hom ty_precategory _ A B = ty_hom A B
      := idpath.

    (** Definition 14's form: the terms of [B[p]] over [Γ · A]. *)
    Definition ty_hom_tm (A B : Ty Γ) : ty_hom A B <~> Tm (cwf_ext M Γ A; ty_subst Ty (cwf_p M Γ A) B)
      := ext_over_tm (cwf_p M Γ A) B.

    (** The identity is the term [q]. *)
    Lemma ty_hom_tm_id (A : Ty Γ) : ty_hom_tm A A (ty_id A) = cwf_q M Γ A.
    Proof.
      cbn. refine (transport_compose (fun B => Tm (_; B)) (fun t => ty_subst Ty t A) _ _ @ _).
      refine (ap (fun e => transport (fun B => Tm (_; B)) e _)
                (path_ishprop _ (cwf_ext_tm_id M A)..1) @ _).
      exact (cwf_ext_tm_id M A)..2.
    Qed.

    (** * 3. Moving terms along morphisms of types *)

    (** The sections of [p_A] are the terms of [A]. *)
    Definition sec_tm (A : Ty Γ) : ExtOver (cat_id Γ) A <~> Tm (Γ; A)
      := equiv_transport (fun X => Tm (Γ; X)) (ty_subst_id Ty A) oE ext_over_tm (cat_id Γ) A.

    (** Postcomposition with a morphism of types. *)
    Definition sec_post {A B : Ty Γ} (f : ty_hom A B) (x : ExtOver (cat_id Γ) A)
      : ExtOver (cat_id Γ) B
      := (cat_comp x.1 f.1; assoc' x.1 f.1 _ @ ap (cat_comp x.1) f.2 @ x.2).

    Example sec_post_mor {A B : Ty Γ} (f : ty_hom A B) (x : ExtOver (cat_id Γ) A)
      : (sec_post f x).1 = cat_comp x.1 f.1
      := idpath.

    (** [a ↦ q[⟨id, a⟩ · f]], up to [B[id] = B]. *)
    Definition tm_along {A B : Ty Γ} (f : ty_hom A B) (a : Tm (Γ; A)) : Tm (Γ; B)
      := sec_tm B (sec_post f ((sec_tm A)^-1 a)).

    Lemma tm_along_id (A : Ty Γ) (a : Tm (Γ; A)) : tm_along (ty_id A) a = a.
    Proof.
      unfold tm_along. refine (ap (sec_tm A) (path_ext_over _ _ (id_right _)) @ _). apply eisretr.
    Qed.

    Lemma tm_along_comp {A B D : Ty Γ} (f : ty_hom A B) (g : ty_hom B D) (a : Tm (Γ; A))
      : tm_along (ty_comp f g) a = tm_along g (tm_along f a).
    Proof.
      unfold tm_along. rewrite eissect. apply ap. apply path_ext_over. exact (assoc _ _ _).
    Qed.

    (** An isomorphism of types moves terms by an equivalence. *)
    Definition ty_iso_tm {A B : Ty Γ} (i : Iso (C := ty_precategory) A B) : Tm (Γ; A) <~> Tm (Γ; B).
    Proof.
      srapply (equiv_adjointify (tm_along (iso_mor i)) (tm_along (iso_inv (iso_is_iso i)))).
      - intro b. refine ((tm_along_comp _ _ b)^ @ _).
        refine (ap (fun h => tm_along h b) (iso_retr (iso_is_iso i)) @ _). apply tm_along_id.
      - intro a. refine ((tm_along_comp _ _ a)^ @ _).
        refine (ap (fun h => tm_along h a) (iso_sect (iso_is_iso i)) @ _). apply tm_along_id.
    Defined. (* data: the equivalence computes to [tm_along] *)

    Example ty_iso_tm_fun {A B : Ty Γ} (i : Iso (C := ty_precategory) A B) (a : Tm (Γ; A))
      : ty_iso_tm i a = tm_along (iso_mor i) a
      := idpath.

  End Over.

End TypeCat.
