(** Morphisms of types from maps of terms. In a category with families,
    a morphism of types [f : A -> B] over [Γ] acts on the terms of every
    [A[s]], by [f[s]] ([tm_along]), and that action determines it
    ([path_ty_hom_act]): its generic term is [f[p](q)]. Conversely a
    family of maps [Φ_s : Tm(Δ, A[s]) -> Tm(Δ, B[s])], natural in [s],
    is the action of the morphism whose generic term is [Φ_p(q)]
    ([ty_hom_of_nat], [ty_hom_of_nat_act]); two such families inverse to
    each other give an isomorphism of types ([ty_iso_of_nat]). This is
    the Yoneda lemma for the presheaf of terms over the slice over [Γ].

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the glued Π-type needs Π-types to respect isomorphisms of types,
    which are built by their action on terms.

    Contents:
    1. A morphism of types determined by its action on terms
    2. Morphisms of types from natural maps of terms

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFPseudoWeaken CwFPseudoMorId.

Section TyHomTm.

  Context `{Funext} {C : PreCategory} (M : CwF C) {Γ : C}.

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT Δ := (total_tm_ob M Δ).

  (** [f[s](a)], the action of [f] on a term of [A[s]]. *)
  Local Notation act f s a := (tm_along M _ (ty_subst_hom M s f) a).

  (** * 1. A morphism of types determined by its action on terms *)

  Lemma path_ty_hom_act {A B : Ty Γ} (f g : ty_hom M Γ A B)
    (h : forall (Δ : C) (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A)), act f s a = act g s a)
    : f = g.
  Proof.
    apply path_ext_over.
    refine ((id_left f.1)^ @ ap (fun w => cat_comp w f.1) (cwf_pair_pq M Γ A)^ @ _).
    refine (cwf_pair_ty_hom M f _ _ @ ap (cwf_pair M _) (h _ _ _) @ _).
    refine ((cwf_pair_ty_hom M g _ _)^ @ _).
    exact (ap (fun w => cat_comp w g.1) (cwf_pair_pq M Γ A) @ id_left g.1).
  Qed.

  (** * 2. Morphisms of types from natural maps of terms *)

  (** A family of maps [Tm(Δ, A[s]) -> Tm(Δ, B[s])] natural in [s], with the terms read with
      their types. *)
  Definition IsNatTm {A B : Ty Γ}
    (Φ : forall (Δ : C) (s : hom Δ Γ), Tm (Δ; ty_subst Ty s A) -> Tm (Δ; ty_subst Ty s B))
    : Type
    := forall (Δ Δ' : C) (s : hom Δ Γ) (u : hom Δ' Δ) (a : Tm (Δ; ty_subst Ty s A))
         (a' : Tm (Δ'; ty_subst Ty (cat_comp u s) A))
         (ea : ((ty_subst Ty (cat_comp u s) A; a') : TT Δ')
               = total_tm_fmor M u (ty_subst Ty s A; a)),
       ((ty_subst Ty (cat_comp u s) B; Φ Δ' (cat_comp u s) a') : TT Δ')
       = total_tm_fmor M u (ty_subst Ty s B; Φ Δ s a).

  (** The identity family is natural. *)
  Example isnattm_id (A : Ty Γ) : IsNatTm (fun Δ s (a : Tm (Δ; ty_subst Ty s A)) => a)
    := fun Δ Δ' s u a a' ea => ea.

  Section Nat.

    Context {A B : Ty Γ}
      (Φ : forall (Δ : C) (s : hom Δ Γ), Tm (Δ; ty_subst Ty s A) -> Tm (Δ; ty_subst Ty s B))
      (hΦ : IsNatTm Φ).

    (** The morphism whose generic term is [Φ_p(q)]. *)
    Definition ty_hom_of_nat : ty_hom M Γ A B
      := (ty_hom_tm M Γ A B)^-1 (Φ _ (cwf_p M Γ A) (cwf_q M Γ A)).

    Example ty_hom_of_nat_mor
      : ty_hom_of_nat.1 = cwf_pair M (cwf_p M Γ A) (Φ _ (cwf_p M Γ A) (cwf_q M Γ A))
      := idpath.

    (** [Φ] along a path of substitutions. *)
    Lemma nat_tm_along {Δ : C} {s s' : hom Δ Γ} (e : s = s') (a : Tm (Δ; ty_subst Ty s A))
      (a' : Tm (Δ; ty_subst Ty s' A))
      (ea : ((ty_subst Ty s A; a) : TT Δ) = (ty_subst Ty s' A; a'))
      : ((ty_subst Ty s B; Φ Δ s a) : TT Δ) = (ty_subst Ty s' B; Φ Δ s' a').
    Proof. destruct e. destruct (total_path_transport M idpath _ _ ea). reflexivity. Qed.

    (** Its action on terms is [Φ]. *)
    Theorem ty_hom_of_nat_act {Δ : C} (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A))
      : act ty_hom_of_nat s a = Φ Δ s a.
    Proof.
      apply (total_path_transport M idpath).
      refine ((cwf_ext_tm_pair M s _)^ @ ap (cwf_ext_tm M) (cwf_pair_ty_hom M ty_hom_of_nat s a)^
              @ _).
      refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_pair M _ _) @ _).
      refine ((hΦ _ _ (cwf_p M Γ A) (cwf_pair M s a) (cwf_q M Γ A)
                 (cwf_ext_mor M (cwf_pair M s a)).2 (cwf_ext_tm_subst M (cwf_pair M s a)))^ @ _).
      exact (nat_tm_along (cwf_p_pair M s a) _ a (cwf_ext_tm_pair M s a)).
    Qed.

  End Nat.

  (** The identity family gives the identity. *)
  Example ty_hom_of_nat_id (A : Ty Γ)
    : ty_hom_of_nat (fun Δ s (a : Tm (Δ; ty_subst Ty s A)) => a) = ty_id M Γ A.
  Proof.
    apply path_ty_hom_act. intros Δ s a.
    refine (ty_hom_of_nat_act _ (isnattm_id A) s a @ _).
    exact ((tm_along_id M Δ _ a)^ @ ap (fun w => tm_along M Δ w a) (ty_subst_hom_id M s A)^).
  Qed.

  (** Two natural families inverse to each other give an isomorphism of types. *)
  Definition ty_iso_of_nat {A B : Ty Γ}
    (Φ : forall (Δ : C) (s : hom Δ Γ), Tm (Δ; ty_subst Ty s A) -> Tm (Δ; ty_subst Ty s B))
    (Ψ : forall (Δ : C) (s : hom Δ Γ), Tm (Δ; ty_subst Ty s B) -> Tm (Δ; ty_subst Ty s A))
    (hΦ : IsNatTm Φ) (hΨ : IsNatTm Ψ)
    (hs : forall (Δ : C) (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A)), Ψ Δ s (Φ Δ s a) = a)
    (hr : forall (Δ : C) (s : hom Δ Γ) (b : Tm (Δ; ty_subst Ty s B)), Φ Δ s (Ψ Δ s b) = b)
    : Iso (C := ty_precategory M Γ) A B.
  Proof.
    snapply (Build_Iso (ty_precategory M Γ) A B (ty_hom_of_nat Φ)).
    snapply (Build_IsIso (ty_precategory M Γ) A B _ (ty_hom_of_nat Ψ)).
    - apply path_ty_hom_act. intros Δ s a.
      change (act (ty_comp M Γ (ty_hom_of_nat Φ) (ty_hom_of_nat Ψ)) s a = act (ty_id M Γ A) s a).
      refine (ap (fun w => tm_along M Δ w a) (ty_subst_hom_comp M s _ _) @ _).
      refine (tm_along_comp M Δ _ _ a @ _).
      refine (ap (fun t => act (ty_hom_of_nat Ψ) s t) (ty_hom_of_nat_act Φ hΦ s a)
              @ ty_hom_of_nat_act Ψ hΨ s _ @ hs Δ s a @ _).
      exact ((tm_along_id M Δ _ a)^ @ ap (fun w => tm_along M Δ w a) (ty_subst_hom_id M s A)^).
    - apply path_ty_hom_act. intros Δ s b.
      change (act (ty_comp M Γ (ty_hom_of_nat Ψ) (ty_hom_of_nat Φ)) s b = act (ty_id M Γ B) s b).
      refine (ap (fun w => tm_along M Δ w b) (ty_subst_hom_comp M s _ _) @ _).
      refine (tm_along_comp M Δ _ _ b @ _).
      refine (ap (fun t => act (ty_hom_of_nat Φ) s t) (ty_hom_of_nat_act Ψ hΨ s b)
              @ ty_hom_of_nat_act Φ hΦ s _ @ hr Δ s b @ _).
      exact ((tm_along_id M Δ _ b)^ @ ap (fun w => tm_along M Δ w b) (ty_subst_hom_id M s B)^).
  Defined. (* data: its maps are used *)

  Example ty_iso_of_nat_mor {A B : Ty Γ}
    (Φ : forall (Δ : C) (s : hom Δ Γ), Tm (Δ; ty_subst Ty s A) -> Tm (Δ; ty_subst Ty s B))
    (Ψ : forall (Δ : C) (s : hom Δ Γ), Tm (Δ; ty_subst Ty s B) -> Tm (Δ; ty_subst Ty s A))
    hΦ hΨ hs hr
    : iso_mor (ty_iso_of_nat Φ Ψ hΦ hΨ hs hr) = ty_hom_of_nat Φ := idpath.

End TyHomTm.
