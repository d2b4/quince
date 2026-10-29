(** Soundness of normalisation by evaluation for simply typed λ-terms.
    Over a set [B] of base types, a Kripke logical relation glues terms
    to the semantic values of [SimpleNbEModel]: at a base type a term is
    related to a neutral term it converts to, and at an arrow a term is
    related to a family when every renaming of it, applied to a related
    argument, is related to the family's value there. The relation is
    closed under conversion and renaming; it lies between reflection and
    reification; and every term, substituted by related terms, is related
    to its value in the related environment. So every term converts to
    its normal form, which is Fiore's property (2). Hence βη-conversion
    is decidable, terms up to conversion have decidable paths, and they
    are equivalent to normal forms.

    Original, following Abel, *Normalization by Evaluation: Dependent
    Types and Impredicativity*, Habilitationsschrift, LMU München,
    section 2.6, printed pp. 15-16: the relation [Γ ⊢ t : T ® a] by
    induction on [T], its sandwich between reflection and reification,
    the relation of substitutions to environments and the fundamental
    lemma; here the base case relates a term to a neutral term
    directly, its closure under renaming being proved, and the arrow
    case quantifies over renamings rather than context extensions; and
    Fiore, "Semantic analysis of normalisation by evaluation for typed
    lambda calculus", PPDP 2002, as the section 17 hint records its
    reading: property (2), [nf(t) =βη t].

    Contents:
    1. The logical relation
    2. Reflection and reification
    3. The fundamental lemma
    4. Soundness and decidability

    Layer: TypeTheory.
    Dependencies: SimpleNbE, SimpleNbEModel, SimpleTypes, SimpleLambda,
    SimpleLambdaSubst, SimpleConversion, SimpleLambdaQuot, SimpleNormal,
    FreeSCwF; Hierarchy List; HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF SimpleLambda SimpleLambdaSubst
  SimpleConversion SimpleLambdaQuot SimpleNormal SimpleNbEModel SimpleNbE.

Section Sound.

  Context `{Funext} {B : HSet}.

  Local Notation T := (stype_hset B).

  (** * 1. The logical relation *)

  Fixpoint Glued (A : T) : forall Γ : list T, ltm B Γ A -> Sem A Γ -> Type
    := match A with
       | tbase b => fun Γ t (n : ne B Γ (tbase b)) => lconv t (ne_emb n)
       | tarr A A' => fun Γ t f =>
           forall Δ (ρ : Ren Γ Δ) (u : ltm B Δ A) (x : Sem A Δ),
             Glued A Δ u x -> Glued A' Δ (lapp (lren t ρ) u) (f.1 Δ ρ x)
       end.

  Arguments Glued A {Γ} t x.

  Example glued_base (b : B) {Γ : list T} (t : ltm B Γ (tbase b)) (n : ne B Γ (tbase b))
    : Glued (tbase b) t n = lconv t (ne_emb n)
    := idpath.

  Lemma glued_conv {A : T} {Γ : list T} {t t' : ltm B Γ A} (h : lconv t t') (x : Sem A Γ)
    : Glued A t x -> Glued A t' x.
  Proof.
    induction A as [b | A IHA A' IHA'] in Γ, t, t', h, x |- *; cbn.
    - exact (cv_trans (cv_sym h)).
    - intros r Δ ρ u y g. exact (IHA' _ _ _ (cv_app (lconv_ren h ρ) (cv_refl u)) _ (r Δ ρ u y g)).
  Qed.

  Lemma glued_ren {A : T} {Γ Δ : list T} (ρ : Ren Γ Δ) (t : ltm B Γ A) (x : Sem A Γ)
    : Glued A t x -> Glued A (lren t ρ) (sren ρ x).
  Proof.
    destruct A as [b | A A']; cbn.
    - intro r. exact (cv_trans (lconv_ren r ρ) (lconv_path (ne_emb_ren x ρ)^)).
    - intros r Θ ρ' u y g.
      exact (glued_conv (cv_app (lconv_path (lren_lren t ρ ρ')^) (cv_refl u)) _
               (r Θ (ren_comp ρ ρ') u y g)).
  Qed.

  (** * 2. Reflection and reification *)

  (** A term convertible to a neutral term is related to its reflection,
      and a term related to a value converts to the value's reification. *)
  Theorem glued_reflect_reify (A : T)
    : (forall Γ (t : ltm B Γ A) (n : ne B Γ A), lconv t (ne_emb n) -> Glued A t (reflect n))
      * (forall Γ (t : ltm B Γ A) (x : Sem A Γ), Glued A t x -> lconv t (nf_emb (reify x))).
  Proof.
    induction A as [b | A [rA iA] A' [rA' iA']].
    - exact (fun Γ t n h => h, fun Γ t x r => r).
    - split.
      + intros Γ t n h Δ ρ u x g. apply rA'. cbn.
        exact (cv_app (cv_trans (lconv_ren h ρ) (lconv_path (ne_emb_ren n ρ)^)) (iA _ _ _ g)).
      + intros Γ t f r. cbn.
        refine (cv_trans (cv_sym (cv_eta t)) (cv_lam (iA' _ _ _ (r _ (wk_ren Γ A) lzero _ _)))).
        exact (rA (cons A Γ) lzero (ne_var (inr idpath : fvar (cons A Γ) A)) (cv_refl _)).
  Defined. (* data: conversion derivations, which [gluedsub_id_zero] computes *)

  Definition glued_reflect {A : T} {Γ : list T} {t : ltm B Γ A} {n : ne B Γ A}
    : lconv t (ne_emb n) -> Glued A t (reflect n)
    := fst (glued_reflect_reify A) Γ t n.

  Definition glued_reify {A : T} {Γ : list T} {t : ltm B Γ A} {x : Sem A Γ}
    : Glued A t x -> lconv t (nf_emb (reify x))
    := snd (glued_reflect_reify A) Γ t x.

  (** * 3. The fundamental lemma *)

  (** A substitution related to an environment, variable by variable. *)
  Definition GluedSub {Γ Δ : list T} (σ : Sub Γ Δ) (γ : Env Γ Δ) : Type
    := forall A (v : fvar Γ A), Glued A (σ A v) (γ A v).

  (** The identity substitution is related to the reflected variables. *)
  Definition gluedsub_id (Γ : list T) : GluedSub (fun A v => lvar v) (env_id Γ)
    := fun A v => @glued_reflect A Γ (lvar v) (ne_var v) (cv_refl _).

  Example gluedsub_id_zero (b : B) (Γ : list T)
    : gluedsub_id (cons (tbase b) Γ) (tbase b) (inr idpath) = cv_refl lzero
    := idpath.

  (** The renamed substitution, extended by [u] for the last variable,
      composed in the form a β-step gives. *)
  Lemma lsubst_beta_sub {Γ Δ Θ : list T} {A A' : T} (σ : Sub Γ Δ) (ρ : Ren Δ Θ)
    (u : ltm B Θ A) (v : fvar Γ A')
    : lsubst (lren (llift_sub σ A A' (inl v)) (llift_ren ρ A)) (linst_sub u) = lren (σ A' v) ρ.
  Proof.
    cbn. refine (ap (fun s => lsubst s _) (lren_lren _ _ _) @ lsubst_lren _ _ _ @ _).
    exact (lren_as_lsubst _ _)^.
  Qed.

  Theorem glued_fund {Γ : list T} {A : T} (t : ltm B Γ A)
    : forall {Δ : list T} (σ : Sub Γ Δ) (γ : Env Γ Δ),
        GluedSub σ γ -> Glued A (lsubst t σ) (seval t γ).
  Proof.
    induction t as [Γ A v | Γ A A' b IH | Γ A A' t IHt u IHu]; intros Δ σ γ g.
    - exact (g A v).
    - intros Θ ρ u x gx. cbn.
      refine (glued_conv (cv_sym (cv_beta _ u)) _ _).
      unfold linst.
      refine (glued_conv (lconv_path (ap (fun s => lsubst s _) (lren_lsubst _ _ _)
                                      @ lsubst_lsubst _ _ _)^) _ _).
      apply IH. intros A0 [v | e].
      + refine (glued_conv (lconv_path (lsubst_beta_sub σ ρ u v)^) _ _).
        exact (glued_ren ρ _ _ (g A0 v)).
      + destruct e. exact gx.
    - refine (glued_conv (cv_app (lconv_path (lren_id _)) (cv_refl _)) _
                (IHt _ σ γ g Δ (fun A v => v) _ _ (IHu _ σ γ g))).
  Qed.

  (** * 4. Soundness and decidability *)

  (** Fiore's property (2): a term converts to its normal form. *)
  Theorem nbe_sound {Γ : list T} {A : T} (t : ltm B Γ A) : lconv t (nf_emb (nbe t)).
  Proof.
    apply glued_reify.
    exact (glued_conv (lconv_path (lsubst_lvar t)) _ (glued_fund t _ _ (gluedsub_id Γ))).
  Qed.

  Theorem nbe_complete {Γ : list T} {A : T} {t t' : ltm B Γ A} (h : lconv t t')
    : nbe t = nbe t'.
  Proof. exact (ap reify (eval_conv h (env_id Γ))). Qed.

  (** βη-conversion is decidable. *)
  Theorem decidable_lconv {Γ : list T} {A : T} (t t' : ltm B Γ A) : Decidable (lconv t t').
  Proof.
    destruct (dec_paths (nbe t) (nbe t')) as [p | np].
    - left. exact (cv_trans (nbe_sound t)
                     (cv_trans (lconv_path (ap nf_emb p)) (cv_sym (nbe_sound t')))).
    - right. exact (fun h => np (nbe_complete h)).
  Qed.

  Theorem normalise_sound {Γ : list T} {A : T} (t : qtm B Γ A) : qcl (nf_emb (normalise t)) = t.
  Proof.
    revert t. srapply Quotient_ind_hprop. intro t.
    exact (qcl_conv (cv_sym (nbe_sound t))).
  Qed.

  (** Terms up to conversion are the normal forms. *)
  Definition equiv_qtm_nf (Γ : list T) (A : T) : qtm B Γ A <~> nf B Γ A
    := equiv_adjointify normalise (fun m => qcl (nf_emb m)) normalise_nf normalise_sound.

  Example equiv_qtm_nf_beta (b : B)
    : equiv_qtm_nf (cons (tbase b) nil) (tbase b) (qcl (lapp (llam lzero) lzero))
      = nf_ne (ne_var (inr idpath : fvar (cons (tbase b) nil) (tbase b)))
    := idpath.

  Global Instance decidablepaths_qtm (Γ : list T) (A : T) : DecidablePaths (qtm B Γ A).
  Proof.
    intros x y. destruct (dec_paths (normalise x) (normalise y)) as [p | np].
    - left. exact ((normalise_sound x)^ @ ap (fun m => qcl (nf_emb m)) p @ normalise_sound y).
    - right. exact (fun e => np (ap normalise e)).
  Qed.

End Sound.
