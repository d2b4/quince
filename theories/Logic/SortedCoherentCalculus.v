(** Jacobs's natural deduction for many-typed coherent logic, over the
    formulas of [Logic/SortedCoherentSyntax]. A sequent [Γ | Θ ⊢ χ]
    ([scderiv A Γ Θ χ]) has a type context [Γ], a list of variables,
    and a proposition context [Θ], a list of formulas, kept in the
    eliminations of [⊥], [∨] and [∃]. Jacobs writes contexts left to
    right; here the head of a list is the rightmost entry, so his
    [Θ, φ] is [φ :: Θ] and his [Θ, Θ'] is [Θ' ++ Θ]. The rules are
    - the context rules: axiom, identity, cut, weakening, contraction
      and exchange for propositions, weakening and exchange for types,
      and substitution of a term for a variable; contraction for types
      is derived in [Logic/SortedCoherentDerived];
    - the coherent rules: [⊤], [⊥] on the left, [∧] introduction and
      both eliminations, both [∨] introductions and [∨] elimination,
      [∃] introduction at a term and [∃] elimination;
    - equality: reflexivity, symmetry, transitivity and replacement,
      from [M = M'] and [ψ[M/x]] to [ψ[M'/x]].
    Jacobs keeps every sequent well formed, the free variables of [Θ]
    and [χ] declared in [Γ]; the rules that do not inherit this from a
    premise carry it as a hypothesis, and every derivable sequent is
    well formed ([scderiv_fv]). Derived rules are in
    [Logic/SortedCoherentDerived].

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999): the context rules of Fig. 3.1, p. 172, sequents
    [Γ | Θ ⊢ ψ] and derivability, p. 224, the rules of Fig. 4.1 for the
    coherent connectives, p. 225, and coherent logic and its
    specifications, p. 227 (Definition 4.1.3). Differences: substitution,
    from [Δ, y : σ, Δ' | Θ ⊢ ψ] to [Δ, Γ, Δ' | Θ[M/y] ⊢ ψ[M/y]], asks
    the free variables of [M] to lie anywhere in the new context, not
    only in [Γ], so that contraction for types is an instance, and
    carries [CSubstitutable] for [M] in [Θ] and [ψ], since bound
    variables are not renamed; [∃] introduction and replacement carry
    it as well.
    Jacobs's concatenated contexts have distinct variables; here a
    context may repeat one, and [∃] elimination asks that the bound
    variable not be in [Γ] and that [Ξ] and [χ] be well formed in [Γ],
    which gives Jacobs's "x not free in Ξ, χ". Axioms are a family of
    sequents [A Γ Θ χ], Jacobs's set [A] of Fig. 3.1.

    Contents:
    1. Well-formed sequents
    2. The calculus
    3. Derivable sequents are well formed

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength ListPairs ListForall.
From Quince.Logic Require Import SortedRegularSyntax SortedCoherentSyntax.
Local Open Scope list_scope.

(** * 1. Well-formed sequents *)

Section FvIn.

  Context {Sg : SortedSig}.

  (** [FV(φ) ⊆ Γ]. *)
  Definition CFvIn (φ : scform Sg) (Γ : SortedCtx Sg) : Type
    := forall x : SVar Sg, scfree φ x -> InList x Γ.

  (** [FV(Θ) ⊆ Γ]. *)
  Definition CtxFvIn (Θ : list (scform Sg)) (Γ : SortedCtx Sg) : Type
    := for_all (fun φ => CFvIn φ Γ) Θ.

  (** [FV(M) ⊆ Γ]: Jacobs's [Γ ⊢ M : σ]. *)
  Definition TFvIn {X : ss_sort Sg} (M : sterm Sg X) (Γ : SortedCtx Sg) : Type
    := forall x : SVar Sg, tfree M x -> InList x Γ.

  Lemma cfvin_mono {Γ Γ' : SortedCtx Sg} (k : forall x, InList x Γ -> InList x Γ')
    {φ : scform Sg} : CFvIn φ Γ -> CFvIn φ Γ'.
  Proof. intros h x hx. exact (k x (h x hx)). Qed.

  Lemma ctxfvin_mono {Γ Γ' : SortedCtx Sg} (k : forall x, InList x Γ -> InList x Γ')
    {Θ : list (scform Sg)} : CtxFvIn Θ Γ -> CtxFvIn Θ Γ'.
  Proof. exact (for_all_weaken _ _ (fun φ => cfvin_mono k) Θ). Qed.

  Lemma inlist_exchange (Δ Γ : SortedCtx Sg) (a c x : SVar Sg)
    : InList x (Δ ++ a :: c :: Γ) -> InList x (Δ ++ c :: a :: Γ).
  Proof.
    intro h. apply equiv_inlist_app. destruct ((equiv_inlist_app _ _ _)^-1 h) as [h' | h'].
    - exact (inl h').
    - right. destruct h' as [e | [e | h']].
      + exact (inr (inl e)).
      + exact (inl e).
      + exact (inr (inr h')).
  Qed.

  (** Exchange in a proposition context keeps it well formed. *)
  Lemma ctxfvin_exchange {Γ : SortedCtx Sg} (Ξ Θ : list (scform Sg)) (φ χ : scform Sg)
    : CtxFvIn (Ξ ++ φ :: χ :: Θ) Γ -> CtxFvIn (Ξ ++ χ :: φ :: Θ) Γ.
  Proof.
    intro h. destruct (for_all_app_split _ _ _ h) as [h1 [h2 [h3 h4]]].
    exact (for_all_app _ Ξ (χ :: φ :: Θ) h1 (h3, (h2, h4))).
  Qed.

End FvIn.

Example cfvin_unfold {Sg : SortedSig} (φ : scform Sg) (Γ : SortedCtx Sg)
  : CFvIn φ Γ = forall x, scfree φ x -> InList x Γ := idpath.

Example ctxfvin_nil {Sg : SortedSig} (Γ : SortedCtx Sg) : CtxFvIn nil Γ = Unit := idpath.

(** * 2. The calculus *)

(** A coherent specification's axioms: sequents [Γ | Θ ⊢ χ]. *)
Definition CTheory (Sg : SortedSig) : Type
  := SortedCtx Sg -> list (scform Sg) -> scform Sg -> Type.

Definition cempty_theory (Sg : SortedSig) : CTheory Sg := fun _ _ _ => Empty.

Section Calculus.

  Context {Sg : SortedSig} (A : CTheory Sg).

  Inductive scderiv : SortedCtx Sg -> list (scform Sg) -> scform Sg -> Type :=
  (* Fig. 3.1 *)
  | scd_axiom {Γ Θ χ} : A Γ Θ χ -> CtxFvIn Θ Γ -> CFvIn χ Γ -> scderiv Γ Θ χ
  | scd_ident {Γ ψ} : CFvIn ψ Γ -> scderiv Γ [ψ] ψ
  | scd_cut {Γ Θ Θ' φ ψ} : scderiv Γ Θ φ -> scderiv Γ (φ :: Θ') ψ -> scderiv Γ (Θ' ++ Θ) ψ
  | scd_weaken {Γ Θ ψ φ} : scderiv Γ Θ ψ -> CFvIn φ Γ -> scderiv Γ (φ :: Θ) ψ
  | scd_contract {Γ Θ ψ φ} : scderiv Γ (φ :: φ :: Θ) ψ -> scderiv Γ (φ :: Θ) ψ
  | scd_exchange {Γ} (Ξ Θ : list (scform Sg)) (φ χ : scform Sg) {ψ}
    : scderiv Γ (Ξ ++ φ :: χ :: Θ) ψ -> scderiv Γ (Ξ ++ χ :: φ :: Θ) ψ
  | scd_weaken_ty {Γ Θ ψ} (y : SVar Sg) : scderiv Γ Θ ψ -> scderiv (y :: Γ) Θ ψ
  | scd_exchange_ty (Δ Γ : SortedCtx Sg) (a c : SVar Sg) {Θ ψ}
    : scderiv (Δ ++ a :: c :: Γ) Θ ψ -> scderiv (Δ ++ c :: a :: Γ) Θ ψ
  | scd_subst (Δ' Γ Δ : SortedCtx Sg) {Y : ss_sort Sg} (j : nat) (M : sterm Sg Y) {Θ ψ}
    : scderiv (Δ' ++ (Y, j) :: Δ) Θ ψ
      -> for_all (CSubstitutable j M) Θ -> CSubstitutable j M ψ
      -> TFvIn M (Δ' ++ Γ ++ Δ)
      -> scderiv (Δ' ++ Γ ++ Δ) (list_map (scfsubst j M) Θ) (scfsubst j M ψ)
  (* Fig. 4.1, the coherent connectives *)
  | scd_top {Γ Θ} : CtxFvIn Θ Γ -> scderiv Γ Θ scftop
  | scd_bot {Γ Θ ψ} : CtxFvIn Θ Γ -> CFvIn ψ Γ -> scderiv Γ (scfbot :: Θ) ψ
  | scd_and {Γ Θ φ ψ} : scderiv Γ Θ φ -> scderiv Γ Θ ψ -> scderiv Γ Θ (scfand φ ψ)
  | scd_and_l {Γ Θ φ ψ} : scderiv Γ Θ (scfand φ ψ) -> scderiv Γ Θ φ
  | scd_and_r {Γ Θ φ ψ} : scderiv Γ Θ (scfand φ ψ) -> scderiv Γ Θ ψ
  | scd_or_l {Γ Θ φ ψ} : scderiv Γ Θ φ -> CFvIn ψ Γ -> scderiv Γ Θ (scfor φ ψ)
  | scd_or_r {Γ Θ φ ψ} : scderiv Γ Θ ψ -> CFvIn φ Γ -> scderiv Γ Θ (scfor φ ψ)
  | scd_or_elim {Γ Θ φ ψ χ}
    : scderiv Γ (φ :: Θ) χ -> scderiv Γ (ψ :: Θ) χ -> scderiv Γ (scfor φ ψ :: Θ) χ
  | scd_ex_intro {Γ Θ} (X : ss_sort Sg) (i : nat) (M : sterm Sg X) (ψ : scform Sg)
    : TFvIn M Γ -> CSubstitutable i M ψ -> scderiv Γ Θ (scfsubst i M ψ)
      -> scderiv Γ Θ (scfex X i ψ)
  | scd_ex_elim {Γ Θ Ξ} (X : ss_sort Sg) (i : nat) (ψ χ : scform Sg)
    : scderiv Γ Θ (scfex X i ψ) -> scderiv ((X, i) :: Γ) (ψ :: Ξ) χ
      -> ~ InList ((X, i) : SVar Sg) Γ -> CtxFvIn Ξ Γ -> CFvIn χ Γ
      -> scderiv Γ (Ξ ++ Θ) χ
  (* equality *)
  | scd_eq_refl {Γ Θ} (X : ss_sort Sg) (M : sterm Sg X)
    : TFvIn M Γ -> CtxFvIn Θ Γ -> scderiv Γ Θ (scfeq X M M)
  | scd_eq_sym {Γ Θ X M M'} : scderiv Γ Θ (scfeq X M M') -> scderiv Γ Θ (scfeq X M' M)
  | scd_eq_trans {Γ Θ X M M' M''}
    : scderiv Γ Θ (scfeq X M M') -> scderiv Γ Θ (scfeq X M' M'') -> scderiv Γ Θ (scfeq X M M'')
  | scd_replace {Γ Θ} {X : ss_sort Sg} (i : nat) {M M' : sterm Sg X} (ψ : scform Sg)
    : scderiv Γ Θ (scfeq X M M') -> scderiv Γ Θ (scfsubst i M ψ)
      -> CSubstitutable i M ψ -> CSubstitutable i M' ψ
      -> scderiv Γ Θ (scfsubst i M' ψ).

  (** * 3. Derivable sequents are well formed *)

  Theorem scderiv_fv {Γ Θ χ} (d : scderiv Γ Θ χ) : CtxFvIn Θ Γ * CFvIn χ Γ.
  Proof.
    induction d as [Γ Θ χ _ hΘ hχ | Γ ψ hψ | Γ Θ Θ' φ ψ _ [h1 _] _ [[_ h2] h3]
                   | Γ Θ ψ φ _ [h1 h2] hφ | Γ Θ ψ φ _ [[h1 [_ h2]] h3]
                   | Γ Ξ Θ φ χ ψ _ [h1 h2] | Γ Θ ψ y _ [h1 h2]
                   | Δ Γ a c Θ ψ _ [h1 h2]
                   | Δ' Γ Δ Y j M Θ ψ _ [h1 h2] _ _ hM
                   | Γ Θ hΘ | Γ Θ ψ hΘ hψ | Γ Θ φ ψ _ [h1 h2] _ [_ h3]
                   | Γ Θ φ ψ _ [h1 h2] | Γ Θ φ ψ _ [h1 h2]
                   | Γ Θ φ ψ _ [h1 h2] hψ | Γ Θ φ ψ _ [h1 h2] hφ
                   | Γ Θ φ ψ χ _ [[h1 h2] h3] _ [[h4 _] _]
                   | Γ Θ X i M ψ hM _ _ [h1 h2]
                   | Γ Θ Ξ X i ψ χ _ [h1 _] _ _ _ hΞ hχ
                   | Γ Θ X M hM hΘ | Γ Θ X M M' _ [h1 h2] | Γ Θ X M M' M'' _ [h1 h2] _ [_ h3]
                   | Γ Θ X i M M' ψ _ [h1 h2] _ [_ h3] _ _].
    - exact (hΘ, hχ).
    - exact ((hψ, tt), hψ).
    - exact (for_all_app _ _ _ h2 h1, h3).
    - exact ((hφ, h1), h2).
    - exact ((h1, h2), h3).
    - exact (ctxfvin_exchange Ξ Θ φ χ h1, h2).
    - exact (ctxfvin_mono (Γ' := y :: Γ) (fun x h => inr h) h1,
             cfvin_mono (Γ' := y :: Γ) (fun x h => inr h) h2).
    - exact (ctxfvin_mono (inlist_exchange Δ Γ a c) h1, cfvin_mono (inlist_exchange Δ Γ a c) h2).
    - (* substitution: the free variables of [φ[M/y]] are those of [φ] but [y], and [M]'s *)
      assert (sub : forall φ, CFvIn φ (Δ' ++ (Y, j) :: Δ) -> CFvIn (scfsubst j M φ) (Δ' ++ Γ ++ Δ)).
      { intros φ hφ x hx. destruct (scfree_scfsubst j M φ x hx) as [[h n] | h].
        - apply equiv_inlist_app. destruct ((equiv_inlist_app _ _ _)^-1 (hφ x h)) as [h' | [e | h']].
          + exact (inl h').
          + destruct (n e).
          + right. apply equiv_inlist_app. exact (inr h').
        - exact (hM x h). }
      exact (for_all_list_map _ _ _ sub Θ h1, sub ψ h2).
    - exact (hΘ, fun x h => Empty_rec h).
    - exact ((fun x h => Empty_rec h, hΘ), hψ).
    - exact (h1, fun x h => match h with inl h => h2 x h | inr h => h3 x h end).
    - exact (h1, fun x h => h2 x (inl h)).
    - exact (h1, fun x h => h2 x (inr h)).
    - exact (h1, fun x h => match h with inl h => h2 x h | inr h => hψ x h end).
    - exact (h1, fun x h => match h with inl h => hφ x h | inr h => h2 x h end).
    - exact ((fun x h => match h with inl h => h1 x h | inr h => h4 x h end, h2), h3).
    - refine (h1, _). intros x [hx n]. exact (h2 x (scfree_scfsubst_keep i M ψ x hx n)).
    - exact (for_all_app _ _ _ hΞ h1, hχ).
    - exact (hΘ, fun x h => match h with inl h => hM x h | inr h => hM x h end).
    - exact (h1, fun x h => match h with inl h => h2 x (inr h) | inr h => h2 x (inl h) end).
    - exact (h1, fun x h => match h with inl h => h2 x (inl h) | inr h => h3 x (inr h) end).
    - refine (h1, _). intros x hx. destruct (scfree_scfsubst i M' ψ x hx) as [[h n] | h].
      + exact (h3 x (scfree_scfsubst_keep i M ψ x h n)).
      + exact (h2 x (inr h)).
  Qed.

End Calculus.
