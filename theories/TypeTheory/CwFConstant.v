(** The category with families of the closed types of a category with
    families, with constant types. For a category with families [M] on
    [C], the closed types [Ty(1)] form a constant presheaf on [C]; a
    term of a closed type [A] in [Γ] is a term of [A[⟨⟩]] in [Γ],
    substituted as [closed_tm_subst] does, and [Γ · A] is
    [Γ · A[⟨⟩]]. This is a category with families [closed_cwf M] whose
    types do not depend on the context, as Definition 9 asks of a
    simply typed one, and there is a strict morphism from it to [M],
    the identity on contexts, substitutions and terms, sending [A] to
    [A[⟨⟩]]. When [M] is simply typed, every type is closed up to
    equivalence ([IsSimplyTyped]), and the morphism is an equivalence
    on the types of every context too: [M] is isomorphic to a category
    with families with constant types.

    Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, section 4.1 (pages 17-18): before
    Definition 9, a simply typed cwf "is a cwf where the presheaf of
    types [Ty : Cᵒᵖ → Set] is constant", and after Remark 5, "An scwf
    is a particular kind of cwf". The isomorphism is stated as a strict morphism of
    [CwFMorphism] that is the identity functor on contexts and an
    equivalence on types and on terms; [CwFMorphism] has no inverse
    morphisms, so no inverse is built.

    Contents:
    1. Substitution in closed terms is functorial
    2. The category with families of closed types
    3. The strict morphism to [M]

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements Presheaf.
From Quince.TypeTheory Require Import CwF SimplyTyped CwFMorphism NaturalModelCwF.

Section Constant.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation Ty1 := (Ty (cwf_empty M)).
  Local Notation cty := (closed_ty M).
  Local Notation csub := (closed_tm_subst M).

  (** * 1. Substitution in closed terms is functorial *)

  (** Types form a set, so two transports between the same types agree. *)
  Lemma transport_tm_set {Δ : C} {X Y : Ty Δ} (p q : X = Y) (y : Tm (Δ; X))
    : transport (fun B => Tm (Δ; B)) p y = transport (fun B => Tm (Δ; B)) q y.
  Proof. exact (ap (fun e => transport (fun B => Tm (Δ; B)) e y) (path_ishprop p q)). Qed.

  Lemma tm_subst_transport_ty {Γ Δ : C} (s : hom Δ Γ) {A A' : Ty Γ} (e : A = A') (a : Tm (Γ; A))
    : tm_subst Ty Tm s (transport (fun B => Tm (Γ; B)) e a)
      = transport (fun B => Tm (Δ; B)) (ap (ty_subst Ty s) e) (tm_subst Ty Tm s a).
  Proof. destruct e. reflexivity. Qed.

  (** [a[id] = a]. *)
  Lemma closed_tm_subst_id {Γ : C} {A : Ty1} (a : Tm (Γ; cty Γ A)) : csub (cat_id Γ) a = a.
  Proof.
    refine (_ @ ap10 (fmor_id Tm (Γ; cty Γ A)) a).
    refine (_ @ (tm_fmor_transport Ty Tm _ _ a)^).
    apply transport_tm_set.
  Qed.

  (** [a[s][u] = a[s ∘ u]]. *)
  Lemma closed_tm_subst_comp {Γ Δ Θ : C} (u : hom Θ Δ) (s : hom Δ Γ) {A : Ty1}
    (a : Tm (Γ; cty Γ A)) : csub u (csub s a) = csub (cat_comp u s) a.
  Proof.
    unfold closed_tm_subst at 1 2.
    refine (ap (transport (fun B => Tm (Θ; B)) _) (tm_subst_transport_ty u _ _) @ _).
    refine ((transport_pp (fun B => Tm (_; B)) _ _ _)^ @ _).
    refine (ap (transport (fun B => Tm (Θ; B)) _)
              ((ap10 (@fmor_comp _ _ Tm (Γ; cty Γ A) (Δ; ty_subst Ty s (cty Γ A))
                         (Θ; ty_subst Ty u (ty_subst Ty s (cty Γ A))) (s; idpath) (u; idpath)) a)^
               @ tm_fmor_transport Ty Tm _ _ a) @ _).
    refine ((transport_pp (fun B => Tm (_; B)) _ _ _)^ @ _).
    apply transport_tm_set.
  Qed.

  (** * 2. The category with families of closed types *)

  Local Notation Tyc := (constant_presheaf C Ty1).

  Definition ctm_fmor {a b : elements Tyc} (f : hom a b)
    : Tm (a.1; cty a.1 a.2) -> Tm (b.1; cty b.1 b.2)
    := fun x => transport (fun B => Tm (b.1; cty b.1 B)) f.2 (csub f.1 x).

  Definition closed_tm : Functor (elements Tyc) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Tyc) hset_precategory
               (fun a => Tm (a.1; cty a.1 a.2)) (@ctm_fmor) _ _).
    - intros [Γ A]. apply path_forall. intro x. exact (closed_tm_subst_id x).
    - intros [Γ A] [Δ B] [Θ K] [s e] [u e']. cbn in s, u, e, e'.
      destruct e, e'. apply path_forall. intro x. exact (closed_tm_subst_comp u s x)^.
  Defined. (* data: substitution is [closed_tm_subst] *)

  Example closed_tm_subst_eq {Γ Δ : C} (s : hom Δ Γ) (A : Ty1) (x : Tm (Γ; cty Γ A))
    : tm_subst Tyc closed_tm s (A := A) x = csub s x := idpath.

  (** [q] of [Γ · A[⟨⟩]], a term of the closed type [A]. *)
  Definition closed_q (Γ : C) (A : Ty1) : Tm (cwf_ext M Γ (cty Γ A); cty _ A)
    := transport (fun B => Tm (_; B)) (closed_ty_subst M (cwf_p M Γ (cty Γ A)) A)
         (cwf_q M Γ (cty Γ A)).

  (** [(s, a) ↦ (s, a)] along [A[⟨⟩][s] = A[⟨⟩]]. *)
  Definition closed_ext_fix (Γ : C) (A : Ty1) (Δ : C)
    : {s : hom Δ Γ & Tm (Δ; ty_subst Ty s (cty Γ A))} -> {s : hom Δ Γ & Tm (Δ; cty Δ A)}
    := fun sa => (sa.1; transport (fun B => Tm (Δ; B)) (closed_ty_subst M sa.1 A) sa.2).

  Lemma isequiv_closed_ext_fix (Γ : C) (A : Ty1) (Δ : C) : IsEquiv (closed_ext_fix Γ A Δ).
  Proof.
    snapply (isequiv_functor_sigma (P := fun s => Tm (Δ; ty_subst Ty s (cty Γ A)))
               (Q := fun s => Tm (Δ; cty Δ A)) (f := idmap)
               (g := fun s => transport (fun B => Tm (Δ; B)) (closed_ty_subst M s A))).
    - exact _.
    - intro s. exact (isequiv_transport (fun B => Tm (Δ; B)) _).
  Qed.

  Lemma isequiv_closed_ext_map (Γ : C) (A : Ty1) (Δ : C)
    : IsEquiv (cwf_ext_map Tyc closed_tm (E := cwf_ext M Γ (cty Γ A)) (A := A)
                 (cwf_p M Γ (cty Γ A)) (closed_q Γ A) Δ).
  Proof.
    snrefine (isequiv_homotopic (closed_ext_fix Γ A Δ o cwf_ext_map Ty Tm (cwf_p M Γ (cty Γ A))
                                   (cwf_q M Γ (cty Γ A)) Δ) _).
    - pose proof (cwf_ext_equiv M Γ (cty Γ A) Δ). pose proof (isequiv_closed_ext_fix Γ A Δ).
      exact _.
    - intro u. snapply path_sigma; [reflexivity|]. cbn.
      unfold closed_q, closed_tm_subst.
      refine ((transport_pp (fun B => Tm (_; B)) _ _ _)^ @ _).
      refine (_ @ ap (transport (fun B => Tm (Δ; B)) _) (tm_subst_transport_ty u _ _)^).
      refine (_ @ transport_pp (fun B => Tm (_; B)) _ _ _).
      apply transport_tm_set.
  Qed.

  Definition closed_cwf : CwF C
    := Build_CwF _ C Tyc closed_tm (cwf_empty M) (cwf_empty_terminal M)
         (fun Γ A => cwf_ext M Γ (cty Γ A)) (fun Γ A => cwf_p M Γ (cty Γ A)) closed_q
         isequiv_closed_ext_map.

  (** Its types are the closed types in every context, and [Γ · A = Γ · A[⟨⟩]]. *)
  Example closed_cwf_ty (Γ : C) : cwf_ty closed_cwf Γ = Ty1 := idpath.

  Example closed_cwf_ext (Γ : C) (A : Ty1)
    : cwf_ext closed_cwf Γ A = cwf_ext M Γ (cty Γ A) := idpath.

  (** * 3. The strict morphism to [M] *)

  Definition closed_cwfmor : CwFMor closed_cwf M.
  Proof.
    snrefine (@Build_CwFMor _ _ _ closed_cwf M (functor_identity C) (fun Γ A => cty Γ A)
                (fun Γ Δ s A => (closed_ty_subst M s A)^) (fun Γ A x => x) _ idpath
                (fun Γ A => idpath) _).
    - intros Γ Δ s A a. cbn. unfold closed_tm_subst.
      exact (transport_Vp (fun B => Tm (_; B)) _ _).
    - intros Γ A. cbn. snapply path_sigma; [reflexivity|]. cbn.
      unfold closed_q. exact (transport_Vp (fun B => Tm (_; B)) _ _).
  Defined. (* data: the identity on contexts and terms, [A ↦ A[⟨⟩]] on types *)

  Example closed_cwfmor_ty (Γ : C) (A : Ty1) : cm_ty closed_cwfmor (Γ := Γ) A = cty Γ A
    := idpath.

  (** The morphism is the identity on terms, so an equivalence on them. *)
  Lemma isequiv_closed_cwfmor_tm (Γ : C) (A : Ty1)
    : IsEquiv (@cm_tm _ _ _ _ _ closed_cwfmor Γ A).
  Proof. exact (isequiv_idmap _). Qed.

  (** A simply typed category with families is isomorphic to one with
      constant types: the morphism is the identity functor on contexts
      and an equivalence on the types of every context and on terms. *)
  Theorem simplytyped_closed_cwfmor (hM : IsSimplyTyped M)
    : (cm_fun closed_cwfmor = functor_identity C)
      * (forall Γ : C, IsEquiv (@cm_ty _ _ _ _ _ closed_cwfmor Γ))
      * (forall (Γ : C) (A : Ty1), IsEquiv (@cm_tm _ _ _ _ _ closed_cwfmor Γ A)).
  Proof.
    refine (idpath, _, isequiv_closed_cwfmor_tm).
    intro Γ. exact (hM Γ).
  Qed.

End Constant.

Arguments closed_cwf {_ C} M.
Arguments closed_cwfmor {_ C} M.
