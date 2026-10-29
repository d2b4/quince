(** Normalisation by evaluation for simply typed λ-terms, the
    normaliser. Over a set [B] of base types, a term is evaluated in an
    environment of semantic values of [SimpleNbEModel], naturally in the
    environment. Evaluation respects renaming, substitution, β and η, so
    βη-convertible terms have one value. Normalising a term reifies its
    value in the environment of reflected variables; it is defined on
    terms up to conversion, and it fixes normal forms.

    Original, following Abel, *Normalization by Evaluation: Dependent
    Types and Impredicativity*, Habilitationsschrift, LMU München,
    section 2.3, printed p. 11: [nf(t) = ↓(⟦t⟧(↑Γ))]; and Fiore,
    "Semantic analysis of normalisation by evaluation for typed lambda
    calculus", PPDP 2002, pp. 9-10, as the section 17 hint records its
    reading: properties (1), [nf(N) = N], and (3), [t =βη t'] implies
    [nf(t) = nf(t')].

    Contents:
    1. Evaluation
    2. Evaluation respects conversion
    3. The normaliser

    Layer: TypeTheory.
    Dependencies: SimpleNbEModel, SimpleTypes, SimpleLambda,
    SimpleLambdaSubst, SimpleConversion, SimpleLambdaQuot, SimpleNormal,
    FreeSCwF; Hierarchy List; HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF SimpleLambda SimpleLambdaSubst
  SimpleConversion SimpleLambdaQuot SimpleNormal SimpleNbEModel.

Section NbE.

  Context `{Funext} {B : HSet}.

  Local Notation T := (stype_hset B).

  (** * 1. Evaluation *)

  Definition Env (Γ Δ : list T) : Type := forall A, fvar Γ A -> Sem A Δ.

  Definition env_ren {Γ Δ Θ : list T} (ρ : Ren Δ Θ) (γ : Env Γ Δ) : Env Γ Θ
    := fun A v => sren ρ (γ A v).

  Definition env_cons {Γ Δ : list T} {A'' : T} (γ : Env Γ Δ) (x : Sem A'' Δ)
    : Env (cons A'' Γ) Δ
    := fun A v => match v with
                  | inl v => γ A v
                  | inr e => transport (fun A => Sem A Δ) e x
                  end.

  (** An evaluation of terms of [A] in [Γ], natural in the environment. *)
  Definition IsEnvNatural {Γ : list T} {A : T} (e : forall Δ, Env Γ Δ -> Sem A Δ) : Type
    := forall Δ Θ (γ : Env Γ Δ) (ρ : Ren Δ Θ), sren ρ (e Δ γ) = e Θ (env_ren ρ γ).

  Lemma env_ren_cons {Γ Δ Θ Ξ : list T} {A'' : T} (γ : Env Γ Δ) (ρ : Ren Δ Θ) (ρ' : Ren Θ Ξ)
    (x : Sem A'' Θ)
    : env_ren ρ' (env_cons (env_ren ρ γ) x) = env_cons (env_ren (ren_comp ρ ρ') γ) (sren ρ' x).
  Proof.
    funext A v. destruct v as [v | e].
    - exact (sren_comp ρ ρ' _).
    - destruct e. reflexivity.
  Qed.

  Section Lam.

    Context {Γ : list T} {A A' : T} (e : forall Δ, Env (cons A Γ) Δ -> Sem A' Δ)
      (he : IsEnvNatural e).

    Definition eval_lam_fam {Δ : list T} (γ : Env Γ Δ) : forall Θ, Ren Δ Θ -> Sem A Θ -> Sem A' Θ
      := fun Θ ρ x => e Θ (env_cons (env_ren ρ γ) x).

    Lemma eval_lam_fam_nat {Δ : list T} (γ : Env Γ Δ)
      : IsRenNatural (sem A) (sem A') (eval_lam_fam γ).
    Proof.
      intros Θ Ξ ρ ρ' x. unfold eval_lam_fam.
      exact (he _ _ _ ρ' @ ap (e Ξ) (env_ren_cons γ ρ ρ' x)).
    Qed.

    Definition eval_lam (Δ : list T) (γ : Env Γ Δ) : Sem (tarr A A') Δ
      := (eval_lam_fam γ; eval_lam_fam_nat γ).

    Lemma eval_lam_nat : IsEnvNatural eval_lam.
    Proof.
      intros Δ Θ γ ρ. apply path_sem_arr. intros Ξ ρ' x. cbn. unfold eval_lam_fam.
      apply (ap (fun γ' => e Ξ (env_cons γ' x))). funext A0 v.
      exact (sren_comp ρ ρ' _)^.
    Qed.

  End Lam.

  Section App.

    Context {Γ : list T} {A A' : T} (e : forall Δ, Env Γ Δ -> Sem (tarr A A') Δ)
      (he : IsEnvNatural e) (e' : forall Δ, Env Γ Δ -> Sem A Δ) (he' : IsEnvNatural e').

    Definition eval_app (Δ : list T) (γ : Env Γ Δ) : Sem A' Δ
      := (e Δ γ).1 Δ (fun A v => v) (e' Δ γ).

    Lemma eval_app_nat : IsEnvNatural eval_app.
    Proof.
      intros Δ Θ γ ρ. unfold eval_app.
      refine ((e Δ γ).2 _ _ _ ρ _ @ _).
      refine (ap (fun f : Sem (tarr A A') Θ => f.1 Θ (fun A v => v) (sren ρ (e' Δ γ)))
                (he _ _ γ ρ) @ _).
      exact (ap _ (he' _ _ γ ρ)).
    Qed.

  End App.

  Fixpoint eval_nat {Γ : list T} {A : T} (t : ltm B Γ A)
    : {e : forall Δ, Env Γ Δ -> Sem A Δ & IsEnvNatural e}
    := match t with
       | lvar _ _ v => ((fun Δ γ => γ _ v); fun Δ Θ γ ρ => idpath)
       | llam _ _ _ t => (eval_lam (eval_nat t).1 (eval_nat t).2;
                          eval_lam_nat (eval_nat t).1 (eval_nat t).2)
       | lapp _ _ _ t u => (eval_app (eval_nat t).1 (eval_nat u).1;
                            eval_app_nat (eval_nat t).1 (eval_nat t).2
                              (eval_nat u).1 (eval_nat u).2)
       end.

  Definition seval {Γ Δ : list T} {A : T} (t : ltm B Γ A) (γ : Env Γ Δ) : Sem A Δ
    := (eval_nat t).1 Δ γ.

  Definition eval_ren_env {Γ Δ Θ : list T} {A : T} (t : ltm B Γ A) (γ : Env Γ Δ) (ρ : Ren Δ Θ)
    : sren ρ (seval t γ) = seval t (env_ren ρ γ)
    := (eval_nat t).2 Δ Θ γ ρ.

  (** The environment of reflected variables. *)
  Definition env_id (Γ : list T) : Env Γ Γ := fun A v => reflect (ne_var v).

  Example seval_var {Γ : list T} {A : T} (v : fvar Γ A)
    : seval (lvar v) (env_id Γ) = reflect (ne_var v)
    := idpath.

  (** * 2. Evaluation respects conversion *)

  Lemma eval_env {Γ Δ : list T} {A : T} (t : ltm B Γ A) (γ γ' : Env Γ Δ)
    (h : forall A v, γ A v = γ' A v)
    : seval t γ = seval t γ'.
  Proof. apply ap. funext A0 v. exact (h A0 v). Qed.

  Lemma eval_lam_path {Γ Γ' Δ : list T} {A A' : T} (b : ltm B (cons A Γ) A')
    (b' : ltm B (cons A Γ') A') (γ : Env Γ Δ) (γ' : Env Γ' Δ)
    (h : forall Θ (ρ : Ren Δ Θ) x,
           seval b (env_cons (env_ren ρ γ) x) = seval b' (env_cons (env_ren ρ γ') x))
    : seval (llam b) γ = seval (llam b') γ'.
  Proof. apply path_sem_arr. exact h. Qed.

  Theorem eval_lren {Γ Γ' Δ : list T} {A : T} (t : ltm B Γ A) (ρ : Ren Γ Γ') (γ : Env Γ' Δ)
    : seval (lren t ρ) γ = seval t (fun A v => γ A (ρ A v)).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Γ', ρ, Δ, γ |- *.
    - reflexivity.
    - apply eval_lam_path. intros Θ ρ' x. refine (IH _ _ _ _ @ _).
      apply eval_env. intros A0 [v | e]; [reflexivity | destruct e; reflexivity].
    - exact (ap011 (fun f y => f.1 Δ (fun A v => v) y) (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  Theorem eval_lsubst {Γ Γ' Δ : list T} {A : T} (t : ltm B Γ A) (σ : Sub Γ Γ') (γ : Env Γ' Δ)
    : seval (lsubst t σ) γ = seval t (fun A v => seval (σ A v) γ).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Γ', σ, Δ, γ |- *.
    - reflexivity.
    - apply eval_lam_path. intros Θ ρ x. refine (IH _ _ _ _ @ _).
      apply eval_env. intros A0 [v | e]; cbn.
      + refine (eval_lren _ _ _ @ _ @ (eval_ren_env (σ A0 v) γ ρ)^). apply eval_env.
        intros; reflexivity.
      + destruct e. reflexivity.
    - exact (ap011 (fun f y => f.1 Δ (fun A v => v) y) (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  Lemma eval_beta {Γ Δ : list T} {A A' : T} (b : ltm B (cons A Γ) A') (a : ltm B Γ A)
    (γ : Env Γ Δ)
    : seval (lapp (llam b) a) γ = seval (linst b a) γ.
  Proof.
    refine (_ @ (eval_lsubst b _ γ)^).
    refine (_ : seval b (env_cons (env_ren (fun A v => v) γ) (seval a γ)) = _). apply eval_env.
    intros A0 [v | e]; cbn.
    - exact (sren_id _).
    - destruct e. reflexivity.
  Qed.

  Lemma eval_eta {Γ Δ : list T} {A A' : T} (c : ltm B Γ (tarr A A')) (γ : Env Γ Δ)
    : seval (llam (lapp (lren c (wk_ren Γ A)) lzero)) γ = seval c γ.
  Proof.
    apply path_sem_arr. intros Θ ρ x. cbn. unfold eval_app.
    refine (ap (fun f : Sem (tarr A A') Θ => f.1 Θ (fun A v => v) x)
              (eval_lren c (wk_ren Γ A) _ @ (eval_ren_env c γ ρ)^)).
  Qed.

  Theorem eval_conv {Γ : list T} {A : T} {t t' : ltm B Γ A} (h : lconv t t')
    : forall {Δ : list T} (γ : Env Γ Δ), seval t γ = seval t' γ.
  Proof.
    induction h as [Γ A t | Γ A t t' h IH | Γ A t t' t'' h IH h' IH' | Γ A A' t t' h IH
                   | Γ A A' t t' u u' h IH h' IH' | Γ A A' b a | Γ A A' c];
      intros Δ γ.
    - reflexivity.
    - exact (IH _ γ)^.
    - exact (IH _ γ @ IH' _ γ).
    - apply eval_lam_path. intros Θ ρ x. exact (IH _ _).
    - exact (ap011 (fun f y => f.1 Δ (fun A v => v) y) (IH _ γ) (IH' _ γ)).
    - exact (eval_beta b a γ).
    - exact (eval_eta c γ).
  Qed.

  (** * 3. The normaliser *)

  Definition nbe {Γ : list T} {A : T} (t : ltm B Γ A) : nf B Γ A := reify (seval t (env_id Γ)).

  Definition normalise {Γ : list T} {A : T} : qtm B Γ A -> nf B Γ A
    := Quotient_rec _ _ nbe (fun t t' h => ap reify (eval_conv h (env_id Γ))).

  (** [(λ x. x) y] normalises to [y]. *)
  Example normalise_beta (b : B)
    : normalise (qcl (lapp (llam lzero) lzero) : qtm B (cons (tbase b) nil) (tbase b))
      = nf_ne (ne_var (inr idpath : fvar (cons (tbase b) nil) (tbase b)))
    := idpath.

  (** Fiore's property (3): convertible terms have one normal form. *)
  Theorem normalise_conv {Γ : list T} {A : T} {t t' : ltm B Γ A} (h : lconv t t')
    : normalise (qcl t) = normalise (qcl t').
  Proof. exact (ap normalise (qcl_conv h)). Qed.

  (** The environment of reflected variables renamed along [ρ]. *)
  Definition env_var {Γ Δ : list T} (ρ : Ren Γ Δ) : Env Γ Δ := fun A v => reflect (ne_var (ρ A v)).

  Fixpoint eval_ne {Γ : list T} {A : T} (n : ne B Γ A) {Δ : list T} (ρ : Ren Γ Δ) {struct n}
    : seval (ne_emb n) (env_var ρ) = reflect (ne_ren n ρ)
  with reify_eval_nf {Γ : list T} {A : T} (m : nf B Γ A) {Δ : list T} (ρ : Ren Γ Δ) {struct m}
    : reify (seval (nf_emb m) (env_var ρ)) = nf_ren m ρ.
  Proof.
    - destruct n as [Γ A v | Γ A A' n m].
      + reflexivity.
      + change ((seval (ne_emb n) (env_var ρ)).1 Δ (fun A v => v) (seval (nf_emb m) (env_var ρ))
                = reflect (ne_ren (ne_app n m) ρ)).
        refine (ap (fun f : Sem (tarr A A') Δ => f.1 Δ (fun A v => v) _) (eval_ne _ _ n _ ρ) @ _).
        exact (ap reflect (ap011 ne_app (ne_ren_id _) (reify_eval_nf _ _ m _ ρ))).
    - destruct m as [Γ b n | Γ A A' m].
      + exact (ap nf_ne (eval_ne _ _ n _ ρ)).
      + change (nf_lam (reify (seval (nf_emb m) (env_cons (env_ren (wk_ren Δ A) (env_var ρ))
                                                  (sem_zero (rr A) Δ))))
                = nf_lam (nf_ren m (llift_ren ρ A))).
        refine (ap nf_lam (ap reify (eval_env _ _ (env_var (llift_ren ρ A)) _)
                           @ reify_eval_nf _ _ m _ _)).
        intros A0 [v | e].
        * exact (reflect_ren _ _).
        * destruct e. reflexivity.
  Qed.

  (** Fiore's property (1): the normaliser fixes normal forms. *)
  Theorem normalise_nf {Γ : list T} {A : T} (m : nf B Γ A) : normalise (qcl (nf_emb m)) = m.
  Proof. exact (reify_eval_nf m (fun A v => v) @ nf_ren_id m). Qed.

End NbE.
