(** Extensional identity types in the glued cwf. In a cwf with an
    [Iₑₓₜ]-structure, a morphism of types [X -> I_A(a, a')] is the same
    as a path [a[p] = a'[p]] over [Γ.X] ([id_ty_hom_of_path]), and over
    [Γ.I_A(a, a')] that path holds ([id_ty_wk_path]). An isomorphism of
    types [i : A ≅ A'] preserves and reflects such paths, so
    [I_A(a, a') ≅ I_{A'}(i a, i a')] ([id_ty_iso]); every morphism of
    types into a type isomorphic to an identity type is unique
    ([ishprop_ty_hom_iso_id]), so the inverses need no computation.

    For a pseudo cwf-morphism [Q : N -> M] preserving identity types up
    to isomorphism, [Q(I_B(b, b')) ≅ I_{QB}(Qb, Qb')], the glued identity
    type of two terms [(a, b)] and [(a', b')] of a glued type [(A, B, ψ)]
    over [(Γ, X, φ)] is [(I_A(a, a'), I_B(b, b'), ψ_I)], with [ψ_I] the
    composite [I_A(a, a') ≅ I(Q(B)[φ], Q(b)[φ], Q(b')[φ])
    = I(Q(B), Q(b), Q(b'))[φ] ≅ Q(I_B(b, b'))[φ]] ([glue_id_iso]), the
    first step along [ψ(a) = Q(b)[φ]]. Its glued terms form a
    proposition, since each of its parts does; a term of it gives
    [a = a'] and [b = b'], hence the two glued terms are equal
    ([path_glue_tm_mn]). This is an [Iₑₓₜ]-structure on [Gl(Q)]
    ([glue_id]), which both projections preserve on the nose.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. Morphisms into identity types
    2. The glued identity type
    3. The identity structure on Gl(Q)

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFTySubst CwFPseudoMor CwFIdentity
  CwFMorUnitId CwFPseudoPreserves CwFGlueTy CwFGlueTm CwFGlue.

(** * 1. Morphisms into identity types *)

Section IdIso.

  Context `{Funext} {C : PreCategory} {M : CwF C} (J : IdStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TyIso Γ := (Iso (C := ty_precategory M Γ)).
  Local Notation wk X a := (tm_subst Ty Tm (cwf_p M _ X) a).

  (** [X -> I_A(a, a')] from [a[p] = a'[p]] over [Γ.X], by reflexivity transported. *)
  Definition id_ty_hom_of_path {Γ : C} (X : Ty Γ) {A : Ty Γ} {a a' : Tm (Γ; A)}
    (e : wk X a = wk X a')
    : ty_hom M Γ X (id_ty J A a a')
    := (ty_hom_tm M Γ X _)^-1
         (transport (fun B => Tm (cwf_ext M Γ X; B)) (id_ty_subst J (cwf_p M Γ X) A a a')^
            (id_of_path M J e)).

  Example id_ty_hom_of_path_tm {Γ : C} (X : Ty Γ) {A : Ty Γ} {a a' : Tm (Γ; A)}
    (e : wk X a = wk X a')
    : ty_hom_tm M Γ X _ (id_ty_hom_of_path X e)
      = transport (fun B => Tm (cwf_ext M Γ X; B)) (id_ty_subst J (cwf_p M Γ X) A a a')^
          (id_of_path M J e)
    := eisretr _ _.

  (** Over [Γ.I_A(a, a')], [a[p] = a'[p]], reflecting the generic term [q]. *)
  Lemma id_ty_wk_path {Γ : C} {A : Ty Γ} (a a' : Tm (Γ; A))
    : wk (id_ty J A a a') a = wk (id_ty J A a a') a'.
  Proof.
    exact (id_reflect M J (transport (fun B => Tm (_; B)) (id_ty_subst J _ A a a')
                             (cwf_q M Γ (id_ty J A a a')))).
  Qed.

  (** An isomorphism [i] preserves and reflects [a[p] = a'[p]], as [i(a)[p] = i[p](a[p])]. *)
  Definition tm_wk_iso_path {Γ : C} (X : Ty Γ) {A A' : Ty Γ} (i : TyIso Γ A A')
    (a a' : Tm (Γ; A))
    : (wk X a = wk X a') <~> (wk X (ty_iso_tm M Γ i a) = wk X (ty_iso_tm M Γ i a'))
    := equiv_concat_l (tm_along_subst M _ (iso_mor i) a) _
       oE equiv_concat_r (tm_along_subst M _ (iso_mor i) a')^ _
       oE equiv_ap' (ty_iso_tm M _ (functor_on_iso (ty_subst_functor M (cwf_p M Γ X)) i)) _ _.

  Example tm_wk_iso_path_app {Γ : C} (X : Ty Γ) {A A' : Ty Γ} (i : TyIso Γ A A')
    (a a' : Tm (Γ; A)) (e : wk X a = wk X a')
    : tm_wk_iso_path X i a a' e
      = tm_along_subst M _ (iso_mor i) a
        @ (ap (ty_iso_tm M _ (functor_on_iso (ty_subst_functor M (cwf_p M Γ X)) i)) e
           @ (tm_along_subst M _ (iso_mor i) a')^)
    := idpath.

  (** A type isomorphic to an identity type has at most one term. *)
  Lemma ishprop_tm_iso_id {Γ : C} {T A : Ty Γ} {a a' : Tm (Γ; A)}
    (j : TyIso Γ T (id_ty J A a a'))
    : IsHProp (Tm (Γ; T)).
  Proof. exact (istrunc_equiv_istrunc _ (ty_iso_tm M Γ j)^-1). Qed.

  (** [T[s] ≅ I_A(a, a')[s] = I_{A[s]}(a[s], a'[s])]. *)
  Definition id_iso_subst {Γ Δ : C} (s : hom Δ Γ) {T A : Ty Γ} {a a' : Tm (Γ; A)}
    (j : TyIso Γ T (id_ty J A a a'))
    : TyIso Δ (ty_subst Ty s T)
        (id_ty J (ty_subst Ty s A) (tm_subst Ty Tm s a) (tm_subst Ty Tm s a'))
    := iso_comp (functor_on_iso (ty_subst_functor M s) j)
         (idtoiso (C := ty_precategory M Δ) (id_ty_subst J s A a a')).

  Example id_iso_subst_mor {Γ Δ : C} (s : hom Δ Γ) {T A : Ty Γ} {a a' : Tm (Γ; A)}
    (j : TyIso Γ T (id_ty J A a a'))
    : iso_mor (id_iso_subst s j)
      = ty_comp M Δ (ty_subst_hom M s (iso_mor j))
          (iso_mor (idtoiso (C := ty_precategory M Δ) (id_ty_subst J s A a a')))
    := idpath.

  (** At most one morphism of types into a type isomorphic to an identity type. *)
  Lemma ishprop_ty_hom_iso_id {Γ : C} (X : Ty Γ) {T A : Ty Γ} {a a' : Tm (Γ; A)}
    (j : TyIso Γ T (id_ty J A a a'))
    : IsHProp (ty_hom M Γ X T).
  Proof.
    refine (istrunc_equiv_istrunc _ (ty_hom_tm M Γ X T)^-1).
    exact (ishprop_tm_iso_id (id_iso_subst (cwf_p M Γ X) j)).
  Qed.

  (** [I_A(a, a') ≅ I_{A'}(i a, i a')]; both composites are identities, being unique. *)
  Definition id_ty_iso {Γ : C} {A A' : Ty Γ} (i : TyIso Γ A A') (a a' : Tm (Γ; A))
    : TyIso Γ (id_ty J A a a') (id_ty J A' (ty_iso_tm M Γ i a) (ty_iso_tm M Γ i a')).
  Proof.
    snapply Build_Iso.
    - exact (id_ty_hom_of_path _ (tm_wk_iso_path _ i a a' (id_ty_wk_path a a'))).
    - snapply Build_IsIso.
      + exact (id_ty_hom_of_path _ ((tm_wk_iso_path _ i a a')^-1 (id_ty_wk_path _ _))).
      + exact (@path_ishprop _ (ishprop_ty_hom_iso_id _ (iso_id _)) _ _).
      + exact (@path_ishprop _ (ishprop_ty_hom_iso_id _ (iso_id _)) _ _).
  Defined. (* data: the isomorphism of identity types *)

  Example id_ty_iso_mor {Γ : C} {A A' : Ty Γ} (i : TyIso Γ A A') (a a' : Tm (Γ; A))
    : iso_mor (id_ty_iso i a a')
      = id_ty_hom_of_path _ (tm_wk_iso_path _ i a a' (id_ty_wk_path a a'))
    := idpath.

  (** [I_A(a, a') ≅ I_{A'}(c, c')] along [i(a) = c] and [i(a') = c']. *)
  Definition id_ty_iso_along {Γ : C} {A A' : Ty Γ} (i : TyIso Γ A A') {a a' : Tm (Γ; A)}
    {c c' : Tm (Γ; A')} (e : ty_iso_tm M Γ i a = c) (e' : ty_iso_tm M Γ i a' = c')
    : TyIso Γ (id_ty J A a a') (id_ty J A' c c')
    := iso_comp (id_ty_iso i a a')
         (idtoiso (C := ty_precategory M Γ) (ap011 (id_ty J A') e e')).

  Example id_ty_iso_along_idpath {Γ : C} {A A' : Ty Γ} (i : TyIso Γ A A') (a a' : Tm (Γ; A))
    : iso_mor (id_ty_iso_along i (idpath (ty_iso_tm M Γ i a)) (idpath (ty_iso_tm M Γ i a')))
      = ty_comp M Γ (iso_mor (id_ty_iso i a a')) (iso_mor (iso_id (C := ty_precategory M Γ) _))
    := idpath.

End IdIso.

Section Glue.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (J : IdStr N) (J' : IdStr M) (h : PseudoPreservesId P J J').

  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation TmN := (cwf_tm N).
  Local Notation TyIso Γ := (Iso (C := ty_precategory M Γ)).
  Local Notation GTm x z := (cwf_tm (cwf_glue P) (x; z)).
  Local Notation GSub m t := (tm_subst (cwf_ty (cwf_glue P)) (cwf_tm (cwf_glue P)) m t).

  (** * 2. The glued identity type *)

  (** [ψ(a) = Q(b)[φ]] for a term of [Gl(Q)], through its typing path. *)
  Lemma glue_tm_cond_gen {x : glue_ctx P} (t : GlueTm P x) (z : GlueTy P x) (e : t.1 = z)
    : ty_iso_tm M x.1 z.2.2 (transport (fun z' : GlueTy P x => TmM (x.1; z'.1)) e t.2.1)
      = tm_subst TyM TmM x.2.2
          (pm_tm P (transport (fun z' : GlueTy P x => TmN (x.2.1; z'.2.1)) e t.2.2.1)).
  Proof. destruct e. exact t.2.2.2. Qed.

  Lemma glue_tm_cond {x : glue_ctx P} {z : GlueTy P x} (t : GTm x z)
    : ty_iso_tm M x.1 z.2.2 (glue_tm_m P t) = tm_subst TyM TmM x.2.2 (pm_tm P (glue_tm_n P t)).
  Proof. exact (glue_tm_cond_gen t.1 z t.2). Qed.

  (** [I(A, a, a') ≅ I(Q(B)[φ], Q(b)[φ], Q(b')[φ]) = I(Q(B), Q(b), Q(b'))[φ]
      ≅ Q(I(B, b, b'))[φ]]. *)
  Definition glue_id_iso {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : TyIso x.1 (id_ty J' z.1 (glue_tm_m P t) (glue_tm_m P t'))
        (ty_subst TyM x.2.2 (pm_ty P (id_ty J z.2.1 (glue_tm_n P t) (glue_tm_n P t'))))
    := iso_comp (id_ty_iso_along J' z.2.2 (glue_tm_cond t) (glue_tm_cond t'))
         (iso_comp (idtoiso (C := ty_precategory M x.1) (id_ty_subst J' x.2.2 _ _ _)^)
            (functor_on_iso (ty_subst_functor M x.2.2) (iso_inverse (h _ _ _ _)))).

  Example glue_id_iso_mor {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : iso_mor (glue_id_iso t t')
      = ty_comp M x.1 (iso_mor (id_ty_iso_along J' z.2.2 (glue_tm_cond t) (glue_tm_cond t')))
          (ty_comp M x.1
             (iso_mor (idtoiso (C := ty_precategory M x.1) (id_ty_subst J' x.2.2 _ _ _)^))
             (ty_subst_hom M x.2.2 (iso_mor (iso_inverse (h _ _ _ _)))))
    := idpath.

  Definition glue_id_ty {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z) : GlueTy P x
    := (id_ty J' z.1 (glue_tm_m P t) (glue_tm_m P t');
        (id_ty J z.2.1 (glue_tm_n P t) (glue_tm_n P t'); glue_id_iso t t')).

  Example glue_id_ty_base {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : (glue_id_ty t t').2.1 = id_ty J z.2.1 (glue_tm_n P t) (glue_tm_n P t') := idpath.

  (** Stable under substitution: both parts are, and [ψ_I] is unique. *)
  Lemma glue_id_subst {x y : glue_ctx P} (m : hom y x) {z : GlueTy P x} (t t' : GTm x z)
    : cwf_glue_subst P m (glue_id_ty t t') = glue_id_ty (GSub m t) (GSub m t').
  Proof.
    srapply path_glue_ty.
    - exact (id_ty_subst J' (fst m.1) z.1 _ _
             @ ap011 (id_ty J' _) (glue_tm_m_subst P m z t)^ (glue_tm_m_subst P m z t')^).
    - exact (id_ty_subst J (snd m.1) z.2.1 _ _
             @ ap011 (id_ty J _) (glue_tm_n_subst P m z t)^ (glue_tm_n_subst P m z t')^).
    - exact (@path_ishprop _ (ishprop_ty_hom_iso_id J' _ (iso_inverse (glue_id_iso _ _))) _ _).
  Qed.

  (** * 3. The identity structure on Gl(Q) *)

  (** The glued terms of a glued identity type form a proposition. *)
  Global Instance ishprop_glue_id_tm {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : IsHProp (GTm x (glue_id_ty t t')).
  Proof. exact (istrunc_equiv_istrunc _ (hfiber_fibration (glue_id_ty t t') (GlueEl P x))). Qed.

  Definition glue_id_refl {x : glue_ctx P} {z : GlueTy P x} (t : GTm x z)
    : GTm x (glue_id_ty t t)
    := ((glue_id_ty t t; (id_refl J' (glue_tm_m P t); (id_refl J (glue_tm_n P t);
          @path_ishprop _ (ishprop_tm_iso_id J' (iso_inverse (glue_id_iso t t))) _ _))); idpath).

  Example glue_id_refl_n {x : glue_ctx P} {z : GlueTy P x} (t : GTm x z)
    : glue_tm_n P (glue_id_refl t) = id_refl J (glue_tm_n P t) := idpath.

  (** Two terms of [Gl(Q)] are equal when their terms in [M] and in [N] are. *)
  Lemma path_glue_tm_mn_gen {x : glue_ctx P} (t t' : GlueTm P x) (z : GlueTy P x)
    (e : t.1 = z) (e' : t'.1 = z)
    (ea : transport (fun z' : GlueTy P x => TmM (x.1; z'.1)) e t.2.1
          = transport (fun z' : GlueTy P x => TmM (x.1; z'.1)) e' t'.2.1)
    (eb : transport (fun z' : GlueTy P x => TmN (x.2.1; z'.2.1)) e t.2.2.1
          = transport (fun z' : GlueTy P x => TmN (x.2.1; z'.2.1)) e' t'.2.2.1)
    : ((t; e) : {t : GlueTm P x & t.1 = z}) = (t'; e').
  Proof.
    destruct t as [z0 [a [b c]]], t' as [z1 [a' [b' c']]]; cbn in *.
    destruct e'. destruct e. cbn in ea, eb. destruct ea, eb.
    exact (ap (fun w => ((z0; (a; (b; w))); idpath)) (path_ishprop c c')).
  Qed.

  Lemma path_glue_tm_mn {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    (ea : glue_tm_m P t = glue_tm_m P t') (eb : glue_tm_n P t = glue_tm_n P t')
    : t = t'.
  Proof. exact (path_glue_tm_mn_gen t.1 t'.1 z t.2 t'.2 ea eb). Qed.

  (** A term of [I(t, t')] reflects to [t = t'], so the singletons are propositions. *)
  Lemma glue_id_contr {x : glue_ctx P} {z : GlueTy P x} (t : GTm x z)
    : Contr {t' : GTm x z & GTm x (glue_id_ty t t')}.
  Proof.
    assert (e : forall t' (c : GTm x (glue_id_ty t t')), t = t').
    { intros t' c. apply path_glue_tm_mn.
      - exact (id_reflect M J' (glue_tm_m P c)).
      - exact (id_reflect N J (glue_tm_n P c)). }
    snapply contr_inhabited_hprop.
    2: exact (t; glue_id_refl t).
    apply hprop_allpath. intros [t1 c1] [t2 c2].
    srapply path_sigma_hprop. exact ((e t1 c1)^ @ e t2 c2).
  Qed.

  Definition glue_id : IdStr (cwf_glue P)
    := @Build_IdStr _ _ (cwf_glue P) (fun x z t t' => glue_id_ty t t')
         (fun x z t => glue_id_refl t) (fun x z t => glue_id_contr t)
         (fun x y m z t t' => glue_id_subst m t t').

  Example glue_id_ty_def {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : id_ty glue_id z t t' = glue_id_ty t t' := idpath.

  Definition glue_pr_m_preserves_id : PreservesId (cwf_glue_pr_m P) glue_id J'
    := fun x z t t' => idpath.

  Definition glue_pr_n_preserves_id : PreservesId (cwf_glue_pr_n P) glue_id J
    := fun x z t t' => idpath.

  Example glue_pr_m_preserves_id_app {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : glue_pr_m_preserves_id x z t t' = idpath := idpath.

  Example glue_pr_n_preserves_id_app {x : glue_ctx P} {z : GlueTy P x} (t t' : GTm x z)
    : glue_pr_n_preserves_id x z t t' = idpath := idpath.

End Glue.
