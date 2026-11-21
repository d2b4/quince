(** Function types on closed types in a category with families, in the
    form of term formers and equations. A ⇒-structure in this form gives
    closed types [A ⇒ A'], abstraction [λ] from the terms of [A'] in
    [Γ.A] to the terms of [A ⇒ A'] in [Γ], and application
    [ap(c, a)], with four equations: [λ(b)[s] = λ(b[s⁺])],
    [ap(c, a)[s] = ap(c[s], a[s])], β [ap(λ(b), a) = b[⟨id, a⟩]] and η
    [λ(ap(c[p], q)) = c]. These make [λ] an isomorphism
    [Tm(− · A, A') ≅ Tm(−, A ⇒ A')] natural in the context, with inverse
    [c ↦ ap(c[p], q)], which is [CwFArrow]'s form of the structure.
    Conversely, by [CwFArrowLaws], [CwFArrow]'s structure satisfies the
    four equations with application [ap(c, a) = λ⁻¹(c)[⟨id, a⟩]], and the
    two passages are inverse: the types of the two forms of structure
    are equivalent.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 22 and Remark 8 (pages 26-27): Definition
    22's [λ] and [ap] with their four equations, and the converse
    direction of Remark 8, the equivalence of that data with a binary
    type former and a natural isomorphism [Tm(− · A, B) ≅ Tm(−, A ⇒ B)]
    (the forward direction is [CwFArrowLaws]). The structure is on the
    closed types of any category with families, as in [CwFArrow]; in a
    simply typed one every type is closed. The substitution [⟨γ ∘ p, q⟩]
    of Definition 22's first equation is the weakening [cweaken].

    Contents:
    1. ⇒-structures by equations
    2. The natural isomorphism from the equations
    3. The two forms of a ⇒-structure equivalent

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF SimplyTyped NaturalModelCwF CwFWeaken CwFConstant
  CwFArrow CwFArrowLaws.

Section ArrowEquations.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation Ty1 := (Ty (cwf_empty M)).
  Local Notation cty := (closed_ty M).
  Local Notation csub := (closed_tm_subst M).

  (** * 1. ⇒-structures by equations *)

  Record ArrowEqStr := {
    arreq_ty : Ty1 -> Ty1 -> Ty1 ;
    arreq_lam : forall (Γ : C) (A A' : Ty1),
      Tm (cext M Γ A; cty (cext M Γ A) A') -> Tm (Γ; cty Γ (arreq_ty A A')) ;
    arreq_app : forall (Γ : C) (A A' : Ty1),
      Tm (Γ; cty Γ (arreq_ty A A')) -> Tm (Γ; cty Γ A) -> Tm (Γ; cty Γ A') ;
    arreq_lam_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A A' : Ty1)
      (b : Tm (cext M Γ A; cty (cext M Γ A) A')),
      csub s (arreq_lam Γ A A' b) = arreq_lam Δ A A' (csub (cweaken M s A) b) ;
    arreq_app_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A A' : Ty1)
      (c : Tm (Γ; cty Γ (arreq_ty A A'))) (a : Tm (Γ; cty Γ A)),
      csub s (arreq_app Γ A A' c a) = arreq_app Δ A A' (csub s c) (csub s a) ;
    arreq_beta : forall (Γ : C) (A A' : Ty1) (b : Tm (cext M Γ A; cty (cext M Γ A) A'))
      (a : Tm (Γ; cty Γ A)),
      arreq_app Γ A A' (arreq_lam Γ A A' b) a = csub (cinst M a) b ;
    arreq_eta : forall (Γ : C) (A A' : Ty1) (c : Tm (Γ; cty Γ (arreq_ty A A'))),
      arreq_lam Γ A A' (arreq_app (cext M Γ A) A A' (csub (cwf_p M Γ (cty Γ A)) c) (cq M Γ A))
      = c }.

  (** [q[⟨id, a⟩] = a]. *)
  Lemma cq_cinst {Γ : C} {A : Ty1} (a : Tm (Γ; cty Γ A)) : csub (cinst M a) (cq M Γ A) = a.
  Proof.
    apply ctot_inj. refine (ctot_subst M _ _ @ ap (sub _) (ctot_cq M Γ A) @ _).
    exact ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_inst M a).
  Qed.

  (** [c[p][⟨id, a⟩] = c]. *)
  Lemma csub_p_cinst {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ A')) (a : Tm (Γ; cty Γ A))
    : csub (cinst M a) (csub (cwf_p M Γ (cty Γ A)) c) = c.
  Proof.
    refine (closed_tm_subst_comp M _ _ c @ _).
    exact (ap (fun u => csub u c) (cwf_p_inst M a) @ closed_tm_subst_id M c).
  Qed.

  (** * 2. The natural isomorphism from the equations *)

  Context (E : ArrowEqStr).

  (** [λ⁻¹(c) = ap(c[p], q)]. *)
  Definition arreq_unlam {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arreq_ty E A A')))
    : Tm (cext M Γ A; cty (cext M Γ A) A')
    := arreq_app E (cext M Γ A) A A' (csub (cwf_p M Γ (cty Γ A)) c) (cq M Γ A).

  Example arreq_unlam_app {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arreq_ty E A A')))
    : arreq_unlam c = arreq_app E _ A A' (csub (cwf_p M Γ (cty Γ A)) c) (cq M Γ A)
    := idpath.

  Theorem arreq_unlam_lam {Γ : C} {A A' : Ty1} (b : Tm (cext M Γ A; cty (cext M Γ A) A'))
    : arreq_unlam (arreq_lam E Γ A A' b) = b.
  Proof.
    unfold arreq_unlam. refine (ap (fun c => arreq_app E _ A A' c _) (arreq_lam_subst E _ _ _ _ _ b) @ _).
    refine (arreq_beta E _ _ _ _ _ @ closed_tm_subst_comp M _ _ b @ _).
    exact (ap (fun u => csub u b) (cinst_cq_cweaken M Γ A) @ closed_tm_subst_id M b).
  Qed.

  Global Instance isequiv_arreq_lam (Γ : C) (A A' : Ty1) : IsEquiv (arreq_lam E Γ A A').
  Proof.
    exact (isequiv_adjointify _ arreq_unlam (arreq_eta E Γ A A') arreq_unlam_lam).
  Defined. (* data: the inverse is [arreq_unlam], computed with in [equiv_arreq_lam_inv] *)

  (** Remark 8's [Tm(− · A, A') ≅ Tm(−, A ⇒ A')]; it is natural by [arreq_lam_subst]. *)
  Definition equiv_arreq_lam (Γ : C) (A A' : Ty1)
    : Tm (cext M Γ A; cty (cext M Γ A) A') <~> Tm (Γ; cty Γ (arreq_ty E A A'))
    := Build_Equiv _ _ (arreq_lam E Γ A A') _.

  Example equiv_arreq_lam_inv (Γ : C) (A A' : Ty1) (c : Tm (Γ; cty Γ (arreq_ty E A A')))
    : (equiv_arreq_lam Γ A A')^-1 c = arreq_unlam c
    := idpath.

  (** The structure of [CwFArrow]. *)
  Definition arrow_of_eqstr : ArrowStr M
    := Build_ArrowStr M (arreq_ty E) (arreq_lam E) isequiv_arreq_lam (arreq_lam_subst E).

  Example arrow_of_eqstr_ty : arr_ty arrow_of_eqstr = arreq_ty E := idpath.

  (** Its application, [λ⁻¹(c)[⟨id, a⟩]], is [ap]. *)
  Theorem arr_app_arrow_of_eqstr {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arreq_ty E A A')))
    (a : Tm (Γ; cty Γ A))
    : arr_app arrow_of_eqstr c a = arreq_app E Γ A A' c a.
  Proof.
    refine (arreq_app_subst E _ _ _ _ _ _ _ @ _).
    exact (ap011 (arreq_app E Γ A A') (csub_p_cinst c a) (cq_cinst a)).
  Qed.

End ArrowEquations.

Arguments arreq_ty {_ C M} E A A' : rename.
Arguments arreq_lam {_ C M} E {Γ A A'} b : rename.
Arguments arreq_app {_ C M} E {Γ A A'} c a : rename.

Section Equivalence.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty1 := (cwf_ty M (cwf_empty M)).
  Local Notation cty := (closed_ty M).

  (** * 3. The two forms of a ⇒-structure equivalent *)

  (** [CwFArrow]'s structure with Definition 22's equations. *)
  Definition eqstr_of_arrow (P : ArrowStr M) : ArrowEqStr M
    := Build_ArrowEqStr M (arr_ty P) (fun Γ A A' b => arr_lam P b)
         (fun Γ A A' c a => arr_app P c a)
         (arr_lam_subst M P)
         (fun Γ Δ s A A' c a => arr_app_subst M P s c a)
         (fun Γ A A' b a => arr_beta M P b a)
         (fun Γ A A' c => arr_eta M P c).

  Example eqstr_of_arrow_app (P : ArrowStr M) {Γ : C} {A A' : Ty1}
    (c : cwf_tm M (Γ; cty Γ (arr_ty P A A'))) (a : cwf_tm M (Γ; cty Γ A))
    : arreq_app (eqstr_of_arrow P) c a = arr_app P c a
    := idpath.

  Lemma path_arrowstr_lam (ty : Ty1 -> Ty1 -> Ty1)
    (lam : forall (Γ : C) (A A' : Ty1),
       cwf_tm M (cext M Γ A; cty (cext M Γ A) A') -> cwf_tm M (Γ; cty Γ (ty A A')))
    e e' s s'
    : Build_ArrowStr M ty lam e s = Build_ArrowStr M ty lam e' s'.
  Proof.
    destruct (path_ishprop e e'), (path_ishprop s s'). reflexivity.
  Qed.

  Lemma path_arreqstr_app (ty : Ty1 -> Ty1 -> Ty1)
    (lam : forall (Γ : C) (A A' : Ty1),
       cwf_tm M (cext M Γ A; cty (cext M Γ A) A') -> cwf_tm M (Γ; cty Γ (ty A A')))
    (app app' : forall (Γ : C) (A A' : Ty1),
       cwf_tm M (Γ; cty Γ (ty A A')) -> cwf_tm M (Γ; cty Γ A) -> cwf_tm M (Γ; cty Γ A'))
    (h : forall Γ A A' c a, app Γ A A' c a = app' Γ A A' c a)
    ls ls' aps aps' b b' et et'
    : Build_ArrowEqStr M ty lam app ls aps b et = Build_ArrowEqStr M ty lam app' ls' aps' b' et'.
  Proof.
    assert (p : app = app').
    { do 5 (apply path_forall; intro). apply h. }
    destruct p, (path_ishprop ls ls'), (path_ishprop aps aps'), (path_ishprop b b'),
      (path_ishprop et et').
    reflexivity.
  Qed.

  (** Remark 8: the two forms of a ⇒-structure are equivalent. *)
  Theorem equiv_arrow_eqstr : ArrowStr M <~> ArrowEqStr M.
  Proof.
    snapply (equiv_adjointify eqstr_of_arrow (arrow_of_eqstr M)).
    - intros [ty lam app ls aps b et]. apply path_arreqstr_app.
      intros Γ A A' c a.
      exact (arr_app_arrow_of_eqstr M (Build_ArrowEqStr M ty lam app ls aps b et) c a).
    - intros [ty lam e s]. apply path_arrowstr_lam.
  Defined. (* data: the map is [eqstr_of_arrow], computed with in [equiv_arrow_eqstr_fun] *)

  Example equiv_arrow_eqstr_fun (P : ArrowStr M) : equiv_arrow_eqstr P = eqstr_of_arrow P
    := idpath.

End Equivalence.
