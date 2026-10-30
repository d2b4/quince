(** Completeness of the simply typed λ-calculus with unit, products and
    functions for cartesian closed categories. Interpreted in the term
    model, with each base type read as itself, a type is read as itself
    and a context as the left-nested product of its types; a term [t]
    in [Γ] is read as [t] with each variable replaced by its projection
    from one variable of that product, and substituting the tuple of
    [Γ]'s variables gives [t] back up to conversion. So two terms with
    equal interpretations in every cartesian closed category are
    convertible; with soundness, convertibility is exactly equality in
    every model.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, p. 72: there
    [⟦Γ ⊢ t : T⟧ = [x, t[πᵢ x/xᵢ]]] in the term model, whence
    [t =λ u ⟺ ⟦t⟧ = ⟦u⟧]. Here the reading goes the other way: the
    readback [pread] substitutes the tuple of variables into a
    morphism, and [pread ⟦t⟧ = [t]].

    Contents:
    1. Substitution on classes
    2. The term model's reading of types and contexts
    3. Reading back an interpretation
    4. Completeness

    Layer: Logic.
    Dependencies: ProductLambda, ProductLambdaSubst, ProductConversion,
    ProductLambdaQuot, ProductInterp, ProductSound, ProductTermModel;
    Categories Category, BinProduct, Exponential, CartesianClosed;
    TypeTheory FreeSCwF; Hierarchy List; HoTT Basics, Types,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category BinProduct Exponential CartesianClosed.
From Quince.TypeTheory Require Import FreeSCwF.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst ProductConversion
  ProductLambdaQuot ProductInterp ProductSound ProductTermModel.

Section Complete.

  Context {B : HSet}.

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).
  Local Notation one A := (cons A nil).

  (** * 1. Substitution on classes *)

  Definition pqsubst {Γ Δ : list T} {A : T} (x : pqtm B Γ A) (σ : PSub Γ Δ) : pqtm B Δ A
    := Quotient_rec _ _ (fun t => pqcl (psubst t σ)) (fun t t' h => pqcl_conv (pconv_subst h σ)) x.

  Example pqsubst_pqcl {Γ Δ : list T} {A : T} (t : Tm Γ A) (σ : PSub Γ Δ)
    : pqsubst (pqcl t) σ = pqcl (psubst t σ)
    := idpath.

  Lemma pqsubst_conv {Γ Δ : list T} {A : T} (x : pqtm B Γ A) (σ σ' : PSub Γ Δ)
    (h : forall A v, pconv (σ A v) (σ' A v))
    : pqsubst x σ = pqsubst x σ'.
  Proof.
    revert x. srapply Quotient_ind_hprop. intro t. exact (pqcl_conv (pconv_subst_pointwise t σ σ' h)).
  Qed.

  Lemma pqsubst_pqsubst {Γ Δ Θ : list T} {A : T} (x : pqtm B Γ A) (σ : PSub Γ Δ) (τ : PSub Δ Θ)
    : pqsubst (pqsubst x σ) τ = pqsubst x (fun A v => psubst (σ A v) τ).
  Proof. revert x. srapply Quotient_ind_hprop. intro t. exact (ap pqcl (psubst_psubst t σ τ)). Qed.

  Lemma pqsubst1_pqcl_r {Γ : list T} {A A' : T} (x : pqtm B (one A) A') (u : Tm Γ A)
    : pqsubst1 x (pqcl u) = pqsubst x (psub1 u).
  Proof. revert x. srapply Quotient_ind_hprop. intro t. reflexivity. Qed.

  Lemma pqsubst_pqpair {Γ Δ : list T} {A A' : T} (x : pqtm B Γ A) (y : pqtm B Γ A')
    (σ : PSub Γ Δ)
    : pqsubst (pqpair x y) σ = pqpair (pqsubst x σ) (pqsubst y σ).
  Proof.
    revert x. srapply Quotient_ind_hprop. intro t.
    revert y. srapply Quotient_ind_hprop. intro u. reflexivity.
  Qed.

  Lemma pqsubst_pqfst {Γ Δ : list T} {A A' : T} (x : pqtm B Γ (pprod A A')) (σ : PSub Γ Δ)
    : pqsubst (pqfst x) σ = pqfst (pqsubst x σ).
  Proof. revert x. srapply Quotient_ind_hprop. intro t. reflexivity. Qed.

  Lemma pqsubst_pqsnd {Γ Δ : list T} {A A' : T} (x : pqtm B Γ (pprod A A')) (σ : PSub Γ Δ)
    : pqsubst (pqsnd x) σ = pqsnd (pqsubst x σ).
  Proof. revert x. srapply Quotient_ind_hprop. intro t. reflexivity. Qed.

  Lemma pqsubst_pqapp {Γ Δ : list T} {A A' : T} (x : pqtm B Γ (parr A A')) (y : pqtm B Γ A)
    (σ : PSub Γ Δ)
    : pqsubst (pqapp x y) σ = pqapp (pqsubst x σ) (pqsubst y σ).
  Proof.
    revert x. srapply Quotient_ind_hprop. intro t.
    revert y. srapply Quotient_ind_hprop. intro u. reflexivity.
  Qed.

  Lemma pqsubst_pqlam {Γ Δ : list T} {A A' : T} (x : pqtm B (cons A Γ) A') (σ : PSub Γ Δ)
    : pqsubst (pqlam x) σ = pqlam (pqsubst x (plift_sub σ A)).
  Proof. revert x. srapply Quotient_ind_hprop. intro t. reflexivity. Qed.

  Lemma pqsubst_pren {Γ Δ Θ : list T} {A : T} (x : pqtm B Γ A) (σ : PSub Γ Δ) (ρ : PRen Δ Θ)
    : pqsubst x (fun A v => pren (σ A v) ρ) = pqren (pqsubst x σ) ρ.
  Proof. revert x. srapply Quotient_ind_hprop. intro t. exact (ap pqcl (pren_psubst t σ ρ)^). Qed.

  (** Transport along a path of types, of the result or of the
      variable of a one-variable context, commutes with the term
      formers and with substitution. *)

  Lemma tr_pqfst {Γ : list T} {X X' A A' : T} (e : X = A) (e' : X' = A')
    (m : pqtm B Γ (pprod X X'))
    : transport (pqtm B Γ) e (pqfst m) = pqfst (transport (pqtm B Γ) (ap011 pprod e e') m).
  Proof. destruct e, e'. reflexivity. Qed.

  Lemma tr_pqsnd {Γ : list T} {X X' A A' : T} (e : X = A) (e' : X' = A')
    (m : pqtm B Γ (pprod X X'))
    : transport (pqtm B Γ) e' (pqsnd m) = pqsnd (transport (pqtm B Γ) (ap011 pprod e e') m).
  Proof. destruct e, e'. reflexivity. Qed.

  Lemma tr_pqpair {Γ : list T} {X X' A A' : T} (e : X = A) (e' : X' = A')
    (m : pqtm B Γ X) (n : pqtm B Γ X')
    : transport (pqtm B Γ) (ap011 pprod e e') (pqpair m n)
      = pqpair (transport (pqtm B Γ) e m) (transport (pqtm B Γ) e' n).
  Proof. destruct e, e'. reflexivity. Qed.

  Lemma tr_pqapp {Γ : list T} {X X' A A' : T} (e : X = A) (e' : X' = A')
    (m : pqtm B Γ (parr X X')) (n : pqtm B Γ X)
    : transport (pqtm B Γ) e' (pqapp m n)
      = pqapp (transport (pqtm B Γ) (ap011 parr e e') m) (transport (pqtm B Γ) e n).
  Proof. destruct e, e'. reflexivity. Qed.

  Lemma tr_pqlam {Γ : list T} {X X' A A' : T} (e : X = A) (e' : X' = A')
    (m : pqtm B (cons X Γ) X')
    : transport (pqtm B Γ) (ap011 parr e e') (pqlam m)
      = pqlam (transport (pqtm B (cons A Γ)) e'
                 (transport (fun Z => pqtm B (cons Z Γ) X') e m)).
  Proof. destruct e, e'. reflexivity. Qed.

  Lemma tr_pqsubst {Γ Δ : list T} {X A : T} (e : X = A) (x : pqtm B Γ X) (σ : PSub Γ Δ)
    : transport (pqtm B Δ) e (pqsubst x σ) = pqsubst (transport (pqtm B Γ) e x) σ.
  Proof. destruct e. reflexivity. Qed.

  Lemma tr_ctx_pqsubst {Γ Δ : list T} {X A A' : T} (e : X = A) (x : pqtm B Γ A')
    (σ : PSub Γ (cons X Δ))
    : transport (fun Z => pqtm B (cons Z Δ) A') e (pqsubst x σ)
      = pqsubst x (fun A0 v => transport (fun Z => Tm (cons Z Δ) A0) e (σ A0 v)).
  Proof. destruct e. reflexivity. Qed.

  (** * 2. The term model's reading of types and contexts *)

  Local Notation M := (@pterm_ccc B).
  Local Notation pty A := (pty_interp M pbase A).
  Local Notation pctx Γ := (pctx_interp M pbase Γ).

  (** Each type is read as itself, up to a path. *)
  Fixpoint pty_term (A : ptype B) : pty A = A
    := match A with
       | pbase b => idpath
       | punit => idpath
       | pprod A A' => ap011 pprod (pty_term A) (pty_term A')
       | parr A A' => ap011 parr (pty_term A) (pty_term A')
       end.

  Example pty_term_unit : pty_term punit = idpath := idpath.

  (** The tuple of a context's variables, [⟨⟨⋆, x₁⟩, …, xₖ⟩]. *)
  Fixpoint ptuple (Γ : list T) : Tm Γ (pctx Γ)
    := match Γ with
       | nil => pstar
       | cons A Γ => ppair (pwk (ptuple Γ)) (transport (Tm (cons A Γ)) (pty_term A)^ pzero)
       end.

  Example ptuple_one (b : B) : ptuple (one (pbase b)) = ppair (pwk pstar) pzero := idpath.

  (** * 3. Reading back an interpretation *)

  (** A morphism from [Γ]'s product to [A], with the tuple of [Γ]'s
      variables substituted. *)
  Definition pread {Γ : list T} {A : T} (m : @hom pterm_cat _ (pctx Γ) (pty A)) : pqtm B Γ A
    := pqsubst (transport (pqtm B (one (pctx Γ))) (pty_term A) m) (psub1 (ptuple Γ)).

  Example pread_unit (t : Tm (one punit) punit)
    : pread (Γ := nil) (A := punit) (pqcl t) = pqcl (psubst1 t pstar)
    := idpath.

  Lemma tr_psnd_pair {Γ : list T} {D X A : T} (e : X = A) (w : Tm Γ D) (z : Tm Γ A)
    : pqsubst (transport (pqtm B (one (pprod D X))) e (pqcl (psnd pzero)))
        (psub1 (ppair w (transport (Tm Γ) e^ z)))
      = pqcl z.
  Proof. destruct e. exact (pqcl_conv (pc_snd_beta w z)). Qed.

  Lemma pread_var {Γ : list T} {A : T} (v : fvar Γ A)
    : pread (pvar_interp M pbase v) = pqcl (pvar v).
  Proof.
    induction Γ as [| A' Γ IH]; [destruct v |]. destruct v as [v | e].
    - unfold pread. cbn [pvar_interp].
      change (cat_comp (bp_pr1 (ccc_prods pterm_cat M (pctx Γ) (pty A'))) (pvar_interp M pbase v))
        with (pqsubst1 (pvar_interp M pbase v) (pterm_pr1 (pctx Γ) (pty A'))).
      unfold pterm_pr1. rewrite pqsubst1_pqcl_r, tr_pqsubst, pqsubst_pqsubst.
      (* [π₁ ⟨↑tuple, x⟩ ∼ ↑tuple] *)
      refine (pqsubst_conv _ _ (fun A0 v0 => pren (psub1 (ptuple Γ) A0 v0) (pwk_ren Γ A')) _ @ _).
      { intros A0 [[] | e]. destruct e. exact (pc_fst_beta _ _). }
      rewrite pqsubst_pren. exact (ap (fun x => pqren x _) (IH v)).
    - destruct e. unfold pread. cbn [pvar_interp transport].
      exact (tr_psnd_pair (pty_term A') _ pzero).
  Qed.

  (** Under [λ]: [⟨↑x, y⟩[tuple⁺] = tuple] of the extended context. *)
  Lemma tr_pair_lift {Γ : list T} {D X A : T} (e : X = A) (u : Tm Γ D)
    : psubst (transport (fun Z : T => Tm (cons Z (one D)) (pprod D X)) e (ppair (pwk pzero) pzero))
        (plift_sub (psub1 u) A)
      = ppair (pwk u) (transport (Tm (cons A Γ)) e^ pzero).
  Proof. destruct e. reflexivity. Qed.

  Lemma pterm_app {c A A' : T} (m : pqtm B (one c) (parr A A')) (n : pqtm B (one c) A)
    : @cat_comp pterm_cat _ _ c (pprod (parr A A') A) A' (pqpair m n) (pterm_eval A A')
      = pqapp m n.
  Proof.
    revert m. srapply Quotient_ind_hprop. intro m.
    revert n. srapply Quotient_ind_hprop. intro n.
    exact (pqcl_conv (pc_app (pc_fst_beta _ _) (pc_snd_beta _ _))).
  Qed.

  (** In the term model a term is read back as itself (A–T p. 72). *)
  Theorem pread_interp {Γ : list T} {A : T} (t : Tm Γ A) : pread (ptm_interp M pbase t) = pqcl t.
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu].
    - exact (pread_var v).
    - apply path_contr.
    - unfold pread in *. cbn [ptm_interp pty_term].
      rewrite tr_pqpair, pqsubst_pqpair, IHt, IHu. reflexivity.
    - unfold pread in *. cbn [ptm_interp pty_term]. cbn [pty_term] in IH.
      change (bp_pr1 (ccc_prods pterm_cat M (pty A) (pty A'))) with (pterm_pr1 (pty A) (pty A')).
      rewrite pterm_comp_pr1, (tr_pqfst (pty_term A) (pty_term A')), pqsubst_pqfst, IH.
      reflexivity.
    - unfold pread in *. cbn [ptm_interp pty_term]. cbn [pty_term] in IH.
      change (bp_pr2 (ccc_prods pterm_cat M (pty A) (pty A'))) with (pterm_pr2 (pty A) (pty A')).
      rewrite pterm_comp_pr2, (tr_pqsnd (pty_term A) (pty_term A')), pqsubst_pqsnd, IH.
      reflexivity.
    - unfold pread in *. cbn [ptm_interp pty_term].
      change (exp_lam (ccc_exps pterm_cat M (pty A) (pty A')) (ptm_interp M pbase t))
        with (pterm_curry (c := pctx Γ) (ptm_interp M pbase t)).
      unfold pterm_curry.
      rewrite pqsubst1_pqcl_r, tr_pqlam, tr_ctx_pqsubst, tr_pqsubst, pqsubst_pqlam,
        pqsubst_pqsubst.
      refine (ap pqlam (_ @ IH)). apply pqsubst_conv. intros A0 [[] | e]. destruct e.
      exact (pconv_path (tr_pair_lift (pty_term A) _)).
    - unfold pread in *. cbn [ptm_interp pty_term]. cbn [pty_term] in IHt.
      rewrite (pterm_app (ptm_interp M pbase t) (ptm_interp M pbase u)).
      rewrite (tr_pqapp (pty_term A) (pty_term A')), pqsubst_pqapp, IHt, IHu. reflexivity.
  Qed.

  (** * 4. Completeness *)

  (** Terms with equal interpretations in every cartesian closed
      category are convertible (A–T p. 72). *)
  Theorem ccc_complete {Γ : list T} {A : T} (t t' : Tm Γ A)
    (h : forall (C : PreCategory) (X : CartesianClosed C) (I : B -> C),
           ptm_interp X I t = ptm_interp X I t')
    : pqcl t = pqcl t'.
  Proof.
    exact ((pread_interp t)^ @ ap pread (h pterm_cat M pbase) @ pread_interp t').
  Qed.

  Theorem ccc_complete_iff {Γ : list T} {A : T} (t t' : Tm Γ A)
    : pqcl t = pqcl t'
      <-> forall (C : PreCategory) (X : CartesianClosed C) (I : B -> C),
            ptm_interp X I t = ptm_interp X I t'.
  Proof.
    split.
    - intros e C X I. exact (ap (pqtm_interp X I) e).
    - exact (ccc_complete t t').
  Qed.

End Complete.
