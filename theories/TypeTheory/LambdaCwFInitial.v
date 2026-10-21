(** The λ-terms up to βη are initial among categories with families
    with a ⇒-structure and an interpretation [I] of the base types.
    [LambdaCwFMor] gives the strict morphism to such an [M]; here any
    strict morphism [G] from the λ-terms that preserves the structure
    agrees with it. [G] preserves it when, with [G₀ A] its type [A] in
    the empty context carried along [G]'s path [G [] = []], it sends
    each base type [b] to [I b], [A ⇒ A'] to [G₀ A ⇒ G₀ A'], and the
    application of the λ-terms to [arr_app]:
    [G (c a) = ap (G c, G a)].

    Composing [G] with [FreeLambdaMor]'s morphism from the free scwf
    gives one out of the free scwf that sends each base type to
    [⟦A⟧], so [FreeSCwFInitial] gives the paths [G Γ = ⟦Γ⟧] and [G] on
    variables. On the other terms, application is preserved by
    hypothesis, and abstraction follows by η: [λ (ap (c[p], q)) = c],
    with [c[p]] the image of a substitution and [q] of a variable.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 22 and Proposition 7 (page 27): the
    category of scwfs with a ⇒-structure and an interpretation of the
    base types, with the strict morphisms preserving both, has an
    initial object. As in [FreeSCwFInitial], uniqueness is stated along
    the paths of contexts, objects not forming a set.

    Contents:
    1. Morphisms preserving the structure
    2. Their action on terms
    3. Uniqueness

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFTransport, NaturalModelCwF,
    SimplyTyped, CwFArrow, CwFArrowLaws, FreeSCwF, SimplyTypedTuples,
    FreeSCwFInitial, SimpleTypes, SimpleLambda, SimpleLambdaQuot,
    LambdaCwF, LambdaInterp, LambdaCwFMor, FreeLambdaMor; Categories
    Category, Functor, Elements; Hierarchy Operations, Notations; HoTT
    Basics, Types, Truncations.Core, Colimits.Quotient, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFTransport NaturalModelCwF SimplyTyped
  CwFArrow CwFArrowLaws FreeSCwF SimplyTypedTuples FreeSCwFInitial SimpleTypes SimpleLambda
  SimpleLambdaQuot LambdaCwF LambdaInterp LambdaCwFMor FreeLambdaMor.

Section Initial.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : ArrowStr M) {B : HSet}
    (I : B -> cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation Ty1 := (Ty (cwf_empty M)).
  Local Notation cty := (closed_ty M).
  Local Notation T := (stype_hset B).
  Local Notation L := (lctx_precategory B).
  Local Notation ity := (ity P I).
  Local Notation sctx := (sctx M (B := T) ity).
  Local Notation svar := (svar M (B := T) ity).
  Local Notation stot := (stot M (B := T) ity).
  Local Notation qinterp := (qinterp M P I).

  (** * 1. Morphisms preserving the structure *)

  Context (G : CwFMor (lambda_cwf B) M).

  Local Notation G0 := (cm_fun G).

  (** [G₀ A], the type [A] in the empty context sent by [G]. *)
  Definition lmor_ty1 (A : T) : Ty1
    := transport (fun Z => Ty Z) (cm_empty G) (cm_ty G (Γ := nil) A).

  Example lmor_ty1_unfold (A : T)
    : lmor_ty1 A = transport (fun Z => Ty Z) (cm_empty G) (cm_ty G (Γ := nil) A) := idpath.

  (** In any context [G] sends [A] to the closed type [G₀ A]. *)
  Lemma lmor_ty_closed (Γ : L) (A : T) : cm_ty G (Γ := Γ) A = cty (G0 Γ) (lmor_ty1 A).
  Proof.
    refine (cm_ty_subst G (cwf_bang (lambda_cwf B) Γ) (A : cwf_ty (lambda_cwf B) nil) @ _).
    refine (ty_subst_transport M idpath (cm_empty G) _ _ @ _).
    exact (ap (fun s => ty_subst Ty s _) (cwf_bang_unique M _)).
  Qed.

  (** [G t] as a term of the closed type [G₀ A]. *)
  Definition lmor_tm {Γ : L} {A : T} (t : qtm B Γ A) : Tm (G0 Γ; cty (G0 Γ) (lmor_ty1 A))
    := transport (fun Y => Tm (G0 Γ; Y)) (lmor_ty_closed Γ A) (cm_tm G t).

  Example lmor_tm_unfold {Γ : L} {A : T} (t : qtm B Γ A)
    : lmor_tm t = transport (fun Y => Tm (G0 Γ; Y)) (lmor_ty_closed Γ A) (cm_tm G t) := idpath.

  Context (hbase : forall b : B, lmor_ty1 (tbase b) = I b)
    (harr : forall A A' : T, lmor_ty1 (tarr A A') = arr_ty P (lmor_ty1 A) (lmor_ty1 A'))
    (happ : forall (Γ : L) (A A' : T) (c : qtm B Γ (tarr A A')) (a : qtm B Γ A),
        lmor_tm (qapp c a)
        = arr_app P (transport (fun X => Tm (G0 Γ; cty (G0 Γ) X)) (harr A A') (lmor_tm c))
            (lmor_tm a)).

  (** [G₀ A = ⟦A⟧]. *)
  Fixpoint lmor_ty1_ity (A : T) : lmor_ty1 A = ity A
    := match A with
       | tbase b => hbase b
       | tarr A A' => harr A A' @ ap011 (arr_ty P) (lmor_ty1_ity A) (lmor_ty1_ity A')
       end.

  Example lmor_ty1_ity_arr (A A' : T)
    : lmor_ty1_ity (tarr A A') = harr A A' @ ap011 (arr_ty P) (lmor_ty1_ity A) (lmor_ty1_ity A')
    := idpath.

  (** [G] after the morphism from the free scwf. *)
  Definition lmor_free : CwFMor (free_scwf T) M := cwfmor_compose (free_lambda_mor B) G.

  Example lmor_free_tm (Γ : L) (A : T) (v : fvar Γ A)
    : cm_tm lmor_free (A := A) v = cm_tm G (A := A) (qcl (lvar v)) := idpath.

  Lemma lmor_free_interp (A : T)
    : transport (fun Z => Ty Z) (cm_empty lmor_free) (cm_ty lmor_free (Γ := nil) A) = ity A.
  Proof.
    exact (ap (fun e => transport (fun Z => Ty Z) e _) (concat_1p _) @ lmor_ty1_ity A).
  Qed.

  (** [G Γ = ⟦Γ⟧], from [FreeSCwFInitial]. *)
  Definition lmor_ctx_path (Γ : L) : G0 Γ = sctx Γ
    := free_cm_ctx_path M ity lmor_free lmor_free_interp Γ.

  Example lmor_ctx_path_nil
    : lmor_ctx_path nil = free_cm_ctx_path M ity lmor_free lmor_free_interp nil := idpath.

  (** * 2. Their action on terms *)

  (** [G t] carried to [⟦Γ⟧] and [⟦A⟧]. *)
  Definition lmor_val {Γ : L} {A : T} (t : qtm B Γ A) : Tm (sctx Γ; cty (sctx Γ) (ity A))
    := ctm_move M (lmor_ctx_path Γ) (lmor_ty1_ity A) (lmor_tm t).

  Example lmor_val_unfold {Γ : L} {A : T} (t : qtm B Γ A)
    : lmor_val t = ctm_move M (lmor_ctx_path Γ) (lmor_ty1_ity A) (lmor_tm t) := idpath.

  Lemma lmor_val_tot {Γ : L} {A : T} (t : qtm B Γ A)
    : ctot M (lmor_val t) = transport TT (lmor_ctx_path Γ) (cm_ty G A; cm_tm G t).
  Proof.
    refine (ctm_move_ctot M _ _ _ @ _). apply ap. exact (total_transport_fwd M _ _).
  Qed.

  Lemma lmor_val_var {Γ : L} {A : T} (v : fvar Γ A) : lmor_val (qcl (lvar v)) = svar Γ A v.
  Proof.
    apply (ctot_inj M). refine (lmor_val_tot _ @ _).
    exact (free_cm_var_unique M ity lmor_free lmor_free_interp Γ A v).
  Qed.

  Lemma lmor_val_app {Γ : L} {A A' : T} (c : qtm B Γ (tarr A A')) (a : qtm B Γ A)
    : lmor_val (qapp c a) = arr_app P (lmor_val c) (lmor_val a).
  Proof.
    refine (ap (ctm_move M _ _) (happ Γ A A' c a) @ _).
    refine (ctm_move_app M P _ (lmor_ty1_ity A) _ _ _ @ _).
    exact (ap (fun x => arr_app P x _) (ctm_move_pp M _ _ _ _)).
  Qed.

  Lemma lmor_tot_subst {Γ Δ : L} (σ : hom Δ Γ) {A : T} (t : qtm B Γ A)
    : ((cm_ty G A; cm_tm G (qsubst t σ)) : TT (G0 Δ)) = sub (fmor G0 σ) (cm_ty G A; cm_tm G t).
  Proof.
    refine ((total_transport_fwd M (cm_ty_subst G σ A) _)^ @ _).
    exact (ap (fun x => (_; x) : TT _) (cm_tm_subst G σ A t)).
  Qed.

  Lemma lmor_val_subst {Γ Δ : L} (σ : hom Δ Γ) {A : T} (t : qtm B Γ A)
    : lmor_val (qsubst t σ)
      = closed_tm_subst M (hom_transport (lmor_ctx_path Δ) (lmor_ctx_path Γ) (fmor G0 σ))
          (lmor_val t).
  Proof.
    apply (ctot_inj M). refine (lmor_val_tot _ @ _ @ (ctot_subst M _ _)^).
    refine (ap (transport TT _) (lmor_tot_subst σ t) @ sub_transport M _ _ _ _ @ _).
    exact (ap (sub _) (lmor_val_tot t)^).
  Qed.

  (** [G p] is carried to the projection [⟦Γ⟧.⟦A⟧ -> ⟦Γ⟧]. *)
  Lemma lmor_p_path (Γ : L) (A : T)
    : hom_transport (lmor_ctx_path (cons A Γ)) (lmor_ctx_path Γ) (fmor G0 (lp B Γ A))
      = sp M ity Γ A.
  Proof.
    refine (_ @ free_cm_p_path M ity lmor_free lmor_free_interp Γ A).
    apply (ap (hom_transport _ _)). refine (ap (fmor G0) _).
    apply path_forall; intro A'; apply path_forall; intro v.
    exact (ap (fun w => qcl (lvar w)) (fproj_ftab T _ A' v))^.
  Qed.

  (** In the λ-terms, [ap ((λ b)[p], q) = b]. *)
  Lemma lambda_app_wk_qlam {Γ : L} {A A' : T} (b : qtm B (cons A Γ) A')
    : qapp (qsubst (qlam b) (lp B Γ A)) (qcl lzero) = b.
  Proof.
    refine (ap (fun x => qapp x _) (qren_as_qsubst _ _)^ @ _).
    exact (lambda_unlam_qlam B b).
  Qed.

  (** * 3. Uniqueness *)

  (** [G] sends each term to its interpretation. *)
  Theorem lmor_val_unique {Γ : L} {A : T} (t : qtm B Γ A) : lmor_val t = qinterp t.
  Proof.
    revert t. srapply Quotient_ind_hprop. intro t.
    induction t as [Γ A v | Γ A A' b IH | Γ A A' c IHc a IHa].
    - exact (lmor_val_var v).
    - refine ((arr_eta M P (lmor_val (qlam (qcl b))))^ @ ap (arr_lam P) (_ @ IH)).
      refine (ap011 (arr_app P) _ (lmor_val_var (inr idpath : fvar (cons A Γ) A))^ @ _).
      + exact (ap (fun s => closed_tm_subst M s (lmor_val (qlam (qcl b)))) (lmor_p_path Γ A)^
               @ (lmor_val_subst (lp B Γ A) (qlam (qcl b)))^).
      + exact ((lmor_val_app _ _)^ @ ap lmor_val (lambda_app_wk_qlam (qcl b))).
    - exact (lmor_val_app (qcl c) (qcl a) @ ap011 (arr_app P) IHc IHa).
  Qed.

  (** [G] sends each type to its interpretation. *)
  Corollary lambda_cm_ty_unique (Γ : L) (A : T)
    : transport (fun Z => Ty Z) (lmor_ctx_path Γ) (cm_ty G A) = cty (sctx Γ) (ity A).
  Proof. exact (free_cm_ty_unique M ity lmor_free lmor_free_interp Γ A). Qed.

  (** [G] sends each term to its interpretation, with its type. *)
  Theorem lambda_cm_tm_unique {Γ : L} {A : T} (t : qtm B Γ A)
    : transport TT (lmor_ctx_path Γ) (cm_ty G A; cm_tm G t) = stot (qinterp t).
  Proof. exact ((lmor_val_tot t)^ @ ap (ctot M) (lmor_val_unique t)). Qed.

  (** [G] sends each substitution to the tuple of the interpretations. *)
  Theorem lambda_cm_subst_unique {Δ Γ : L} (σ : hom Δ Γ)
    : hom_transport (lmor_ctx_path Δ) (lmor_ctx_path Γ) (fmor G0 σ) = qtuple M P I σ.
  Proof.
    apply stuple_unique. intros A v.
    refine (ap (sub _) (ap (ctot M) (lmor_val_var v))^ @ (ctot_subst M _ _)^ @ _).
    apply ap.
    exact ((lmor_val_subst σ (qcl (lvar v)))^ @ lmor_val_unique (qsubst (qcl (lvar v)) σ)).
  Qed.

End Initial.
