(** The free simply typed category with families over [B] is initial
    among categories with families with an interpretation of [B]. For a
    category with families [M] and [I] sending each base type to a
    closed type of [M], the strict morphism from the free one sends a
    list [Γ] to [⟦Γ⟧], the base type [A] in [Γ] to the closed type
    [I A] in [⟦Γ⟧], a variable to its projection and a substitution, a
    tuple of variables, to the tuple of their projections; it preserves
    the empty context and comprehension on the nose and sends each base
    type in the empty context to [I A]. Any strict morphism [G] from the
    free one that sends each base type in the empty context to [I A]
    agrees with it: there are paths [G Γ = ⟦Γ⟧], built from [G]'s
    preservation of the empty context and of comprehension, along which
    [G] sends each type to [I A], each variable to its projection and
    each substitution to its tuple.

    [M] need not be simply typed: the initial object of the category of
    simply typed ones with an interpretation of [B] is initial among
    all, and it is simply typed ([FreeSCwF.issimplytyped_free]).

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 4 (page 18): the category of small simply
    typed cwfs with an interpretation of a set [B] of base types, and
    strict morphisms commuting with it, has an initial object. As in
    [CwFRenamingInitial], uniqueness is stated along the paths of
    contexts, objects not forming a set.

    Contents:
    1. The morphism from the free one
    2. Uniqueness

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFTransport, CwFWeaken,
    NaturalModelCwF, SimplyTyped, FreeSCwF, SimplyTypedTuples;
    Categories Category, Functor, Elements; HoTT Basics, Types,
    Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFTransport CwFWeaken NaturalModelCwF
  SimplyTyped FreeSCwF SimplyTypedTuples.

Section Initial.

  Context `{Funext} {C : PreCategory} (M : CwF C) {B : HSet} (I : B -> cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation sty Γ A := (closed_ty M Γ (I A)).
  Local Notation F := (fctx_precategory B).
  Local Notation stot := (stot M I).
  Local Notation svar := (svar M I).
  Local Notation stuple := (stuple M I).
  Local Notation sctx := (sctx M I).

  (** * 1. The morphism from the free one *)

  (** A tuple of variables as the tuple of their projections. *)
  Definition free_tuple {Δ Γ : F} (σ : hom Δ Γ) : hom (sctx Δ) (sctx Γ)
    := stuple Γ (fun A v => svar Δ A (fproj σ A v)).

  Definition free_functor : Functor F C.
  Proof.
    snapply (Build_Functor F C sctx (@free_tuple)).
    - intro Γ. symmetry. apply stuple_unique. intros A v.
      refine (total_tm_fmor_id M _ _ @ _). exact (ap (fun w => stot (svar Γ A w)) (fproj_ftab B _ A v))^.
    - intros Θ Δ Γ u s. symmetry. apply stuple_unique. intros A v.
      refine (total_tm_fmor_comp M _ _ _ @ ap (sub _) (stuple_svar M I Γ _ A v) @ _).
      refine (stuple_svar M I Δ _ A _ @ _).
      exact (ap (fun w => stot (svar Θ A w)) (fproj_ftab B _ A v))^.
  Defined. (* data: the morphism's action on substitutions *)

  Example free_functor_ob (Γ : F) (A : B)
    : free_functor (cons A Γ) = cwf_ext M (sctx Γ) (sty (sctx Γ) A)
    := idpath.

  Lemma free_mor_tm_subst (Γ Δ : F) (s : hom Δ Γ) (A : B) (v : fvar Γ A)
    : transport (fun T => Tm (sctx Δ; T)) (closed_ty_subst M (free_tuple s) (I A))^
        (svar Δ A (fproj s A v))
      = tm_subst Ty Tm (free_tuple s) (svar Γ A v).
  Proof.
    apply (total_path_transport M).
    exact (stuple_svar M I Γ _ A v)^.
  Qed.

  Definition free_mor : CwFMor (free_scwf B) M.
  Proof.
    snapply (@Build_CwFMor _ _ _ (free_scwf B) M free_functor (fun Γ A => sty (sctx Γ) A)
               (fun Γ Δ s A => (closed_ty_subst M _ _)^) svar free_mor_tm_subst idpath
               (fun Γ A => idpath)).
    intros Γ A. cbn. apply (path_cwf_ext_data M); cbn.
    - refine (_ @ (sp_stuple M I Γ A)^). unfold free_tuple. apply ap.
      apply path_forall. intro A'. apply path_forall. intro v.
      exact (ap (svar (cons A Γ) A') (fproj_ftab B _ A' v)).
    - refine (total_transport_fwd M _ _ @ _). exact (stot_sq M I Γ A).
  Defined. (* data: the morphism's maps are computed with *)

  (** It sends the base type [A] in the empty context to [I A]. *)
  Lemma free_mor_interp (A : B) : cm_ty free_mor (Γ := nil) A = I A.
  Proof. exact (closed_ty_empty M (I A)). Qed.

  Example free_mor_ext (Γ : F) (A : B)
    : cm_ext free_mor Γ A = idpath := idpath.

  (** * 2. Uniqueness *)

  Section Unique.

    Context (G : CwFMor (free_scwf B) M)
      (hG : forall A : B, transport (fun Z => Ty Z) (cm_empty G) (cm_ty G (Γ := nil) A) = I A).

    (** Along any path [G Γ = X], [G] sends [A] to [I A]. *)
    Lemma free_cm_ty_closed {Γ : F} {X : C} (e : cm_fun G Γ = X) (A : B)
      : transport (fun Z => Ty Z) e (cm_ty G A) = sty X A.
    Proof.
      refine (ap (transport (fun Z => Ty Z) e)
                (cm_ty_subst G (cwf_bang (free_scwf B) Γ) (A : cwf_ty (free_scwf B) nil)) @ _).
      refine (ty_subst_transport M e (cm_empty G) _ _ @ _).
      refine (ap011 (ty_subst Ty) (cwf_bang_unique M _) (hG A)).
    Qed.

    (** The variable [v] sent by [G], with its type. *)
    Definition free_cm_var {Γ : F} {A : B} (v : fvar Γ A) : TT (cm_fun G Γ)
      := (cm_ty G A; cm_tm G (A := A) v).

    Lemma free_cm_var_subst {Γ Δ : F} (s : hom Δ Γ) {A : B} (v : fvar Γ A)
      : sub (fmor (cm_fun G) s) (free_cm_var v) = free_cm_var (fproj s A v).
    Proof.
      refine (ap (fun t => (_; t) : TT _) (cm_tm_subst G s A v)^ @ _).
      exact (total_transport_fwd M _ _).
    Qed.

    (** [G Γ = ⟦Γ⟧]. *)
    Fixpoint free_cm_ctx_path (Γ : F) : cm_fun G Γ = sctx Γ
      := match Γ with
         | nil => cm_empty G
         | cons A Γ =>
             cm_ext G Γ A @ ext_path M (free_cm_ctx_path Γ) (cm_ty G A) (sty _ A)
                              (free_cm_ty_closed (free_cm_ctx_path Γ) A)
         end.

    (** [G] sends each type to its interpretation. *)
    Corollary free_cm_ty_unique (Γ : F) (A : B)
      : transport (fun Z => Ty Z) (free_cm_ctx_path Γ) (cm_ty G A) = sty (sctx Γ) A.
    Proof. exact (free_cm_ty_closed _ A). Qed.

    (** [(G p, G q)], the pair [cm_ext_pq] carries to [(p, q)]. *)
    Definition free_cm_pq (Γ : F) (A : B)
      : cwf_ext_data M (cm_fun G Γ) (cm_ty G A) (cm_fun G (cons A Γ))
      := (fmor (cm_fun G) (cwf_p (free_scwf B) Γ A);
          transport (fun T => Tm (cm_fun G (cons A Γ); T))
            (cm_ty_subst G (cwf_p (free_scwf B) Γ A) A) (cm_tm G (cwf_q (free_scwf B) Γ A))).

    Example free_cm_pq_fst (Γ : F) (A : B)
      : (free_cm_pq Γ A).1 = fmor (cm_fun G) (cwf_p (free_scwf B) Γ A) := idpath.

    Lemma free_cm_p_path (Γ : F) (A : B)
      : hom_transport (free_cm_ctx_path (cons A Γ)) (free_cm_ctx_path Γ)
          (fmor (cm_fun G) (cwf_p (free_scwf B) Γ A))
        = sp M I Γ A.
    Proof.
      apply (ext_path_p M).
      exact ((fst (transport_cwf_ext_data M (cm_ext G Γ A) (free_cm_pq Γ A)))^
             @ ap pr1 (cm_ext_pq G Γ A)).
    Qed.

    Lemma free_cm_q_path (Γ : F) (A : B)
      : transport TT (free_cm_ctx_path (cons A Γ)) (free_cm_var (Γ := cons A Γ) (inr idpath))
        = cwf_total_el M (sctx Γ) (sty (sctx Γ) A).
    Proof.
      apply (ext_path_q M).
      refine (ap (transport TT _) (total_transport_fwd M (cm_ty_subst G (cwf_p (free_scwf B) Γ A) A) _)^
                @ _).
      refine ((snd (transport_cwf_ext_data M (cm_ext G Γ A) (free_cm_pq Γ A)))^ @ _).
      exact (ap (fun x : cwf_ext_data M (cm_fun G Γ) (cm_ty G A) _ =>
                   (ty_subst Ty x.1 (cm_ty G A); x.2) : TT _) (cm_ext_pq G Γ A)).
    Qed.

    (** [G] sends each variable to its projection. *)
    Theorem free_cm_var_unique (Γ : F) (A : B) (v : fvar Γ A)
      : transport TT (free_cm_ctx_path Γ) (free_cm_var v) = stot (svar Γ A v).
    Proof.
      induction Γ as [|A' Γ IH].
      - destruct v.
      - destruct v as [v | e].
        + refine (ap (fun w => transport TT _ (free_cm_var w))
                    (fproj_ftab B (fun A'' (w : fvar Γ A'') => inl w : fvar (cons A' Γ) A'') A v)^
                  @ _).
          refine (ap (transport TT _) (free_cm_var_subst (cwf_p (free_scwf B) Γ A') v)^ @ _).
          refine (sub_transport M _ (free_cm_ctx_path Γ) _ _ @ _).
          refine (ap011 sub (free_cm_p_path Γ A') (IH v) @ _).
          exact (stot_subst M I _ _)^.
        + destruct e. exact (free_cm_q_path Γ A' @ (stot_sq M I Γ A')^).
    Qed.

    (** [G] sends each substitution to the tuple of the projections. *)
    Theorem free_cm_subst_unique {Δ Γ : F} (σ : hom Δ Γ)
      : hom_transport (free_cm_ctx_path Δ) (free_cm_ctx_path Γ) (fmor (cm_fun G) σ) = free_tuple σ.
    Proof.
      apply stuple_unique. intros A v.
      refine (ap (sub _) (free_cm_var_unique Γ A v)^ @ (sub_transport M _ _ _ _)^ @ _).
      exact (ap (transport TT _) (free_cm_var_subst σ v) @ free_cm_var_unique Δ A _).
    Qed.

  End Unique.

  (** The morphism of section 1 is one such [G]. *)
  Example free_mor_interp_transport (A : B)
    : transport (fun Z => Ty Z) (cm_empty free_mor) (cm_ty free_mor (Γ := nil) A) = I A
    := free_mor_interp A.

End Initial.
