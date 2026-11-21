(** Jacobs's natural deduction for many-typed first-order logic, over
    the formulas of [Logic/SortedFirstOrderSyntax]. A sequent
    [Γ | Θ ⊢ χ] ([sfoderiv A Γ Θ χ]) has a type context [Γ], a list of
    variables, and a proposition context [Θ], a list of formulas, whose
    head is Jacobs's rightmost entry, as in
    [Logic/SortedCoherentCalculus]. The rules are those of
    [Logic/SortedCoherentCalculus]'s [scderiv] (the context rules, the
    coherent connectives and equality) and the rules of [⊃] and [∀]:
    - [⊃] introduction, from [Γ | Θ, φ ⊢ ψ] to [Γ | Θ ⊢ φ ⊃ ψ], and
      elimination, modus ponens;
    - [∀] introduction, from [Γ, x : σ | Θ ⊢ ψ] to [Γ | Θ ⊢ ∀x : σ. ψ],
      and elimination at a term, to [Γ | Θ ⊢ ψ[M/x]].
    Every derivable sequent is well formed ([sfoderiv_fv]), and a
    coherent derivation is a first-order one ([sfoderiv_of_scderiv]),
    under the coherent axioms read as first-order sequents
    ([sfo_of_coh]). Derived rules are in [Logic/SortedFirstOrderDerived].

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999): the context rules of Fig. 3.1, p. 172, sequents
    [Γ | Θ ⊢ ψ] and derivability, p. 224, and the rules of Fig. 4.1,
    p. 225. Differences: those of [Logic/SortedCoherentCalculus], and
    one more: Jacobs's [∀] introduction asks only that [x] not be free
    in [Θ]; here, as for [∃] elimination, it asks that [x] not be in
    [Γ] and that [Θ] be well formed in [Γ], which gives Jacobs's
    condition, and his concatenated context [Γ, x : σ] has [x ∉ Γ]
    anyway.

    Contents:
    1. Well-formed sequents
    2. The calculus
    3. Derivable sequents are well formed
    4. Coherent derivations as first-order ones

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength ListPairs ListForall.
From Quince.Logic Require Import SortedRegularSyntax SortedCoherentSyntax SortedCoherentCalculus
  SortedFirstOrderSyntax.
Local Open Scope list_scope.

(** * 1. Well-formed sequents *)

Section FvIn.

  Context {Sg : SortedSig}.

  (** [FV(φ) ⊆ Γ]. *)
  Definition FoFvIn (φ : sfoform Sg) (Γ : SortedCtx Sg) : Type
    := forall x : SVar Sg, sfofree φ x -> InList x Γ.

  (** [FV(Θ) ⊆ Γ]. *)
  Definition FoCtxFvIn (Θ : list (sfoform Sg)) (Γ : SortedCtx Sg) : Type
    := for_all (fun φ => FoFvIn φ Γ) Θ.

  Lemma fofvin_mono {Γ Γ' : SortedCtx Sg} (k : forall x, InList x Γ -> InList x Γ')
    {φ : sfoform Sg} : FoFvIn φ Γ -> FoFvIn φ Γ'.
  Proof. intros h x hx. exact (k x (h x hx)). Qed.

  Lemma foctxfvin_mono {Γ Γ' : SortedCtx Sg} (k : forall x, InList x Γ -> InList x Γ')
    {Θ : list (sfoform Sg)} : FoCtxFvIn Θ Γ -> FoCtxFvIn Θ Γ'.
  Proof. exact (for_all_weaken _ _ (fun φ => fofvin_mono k) Θ). Qed.

  (** Exchange in a proposition context keeps it well formed. *)
  Lemma foctxfvin_exchange {Γ : SortedCtx Sg} (Ξ Θ : list (sfoform Sg)) (φ χ : sfoform Sg)
    : FoCtxFvIn (Ξ ++ φ :: χ :: Θ) Γ -> FoCtxFvIn (Ξ ++ χ :: φ :: Θ) Γ.
  Proof.
    intro h. destruct (for_all_app_split _ _ _ h) as [h1 [h2 [h3 h4]]].
    exact (for_all_app _ Ξ (χ :: φ :: Θ) h1 (h3, (h2, h4))).
  Qed.

End FvIn.

Example fofvin_unfold {Sg : SortedSig} (φ : sfoform Sg) (Γ : SortedCtx Sg)
  : FoFvIn φ Γ = forall x, sfofree φ x -> InList x Γ := idpath.

Example foctxfvin_nil {Sg : SortedSig} (Γ : SortedCtx Sg) : FoCtxFvIn nil Γ = Unit := idpath.

(** * 2. The calculus *)

(** A first-order specification's axioms: sequents [Γ | Θ ⊢ χ]. *)
Definition SFoTheory (Sg : SortedSig) : Type
  := SortedCtx Sg -> list (sfoform Sg) -> sfoform Sg -> Type.

Definition sfo_empty_theory (Sg : SortedSig) : SFoTheory Sg := fun _ _ _ => Empty.

Example sfo_empty_theory_unfold (Sg : SortedSig) Γ Θ χ
  : sfo_empty_theory Sg Γ Θ χ = Empty := idpath.

Section Calculus.

  Context {Sg : SortedSig} (A : SFoTheory Sg).

  Inductive sfoderiv : SortedCtx Sg -> list (sfoform Sg) -> sfoform Sg -> Type :=
  (* Fig. 3.1 *)
  | sfd_axiom {Γ Θ χ} : A Γ Θ χ -> FoCtxFvIn Θ Γ -> FoFvIn χ Γ -> sfoderiv Γ Θ χ
  | sfd_ident {Γ ψ} : FoFvIn ψ Γ -> sfoderiv Γ [ψ] ψ
  | sfd_cut {Γ Θ Θ' φ ψ} : sfoderiv Γ Θ φ -> sfoderiv Γ (φ :: Θ') ψ -> sfoderiv Γ (Θ' ++ Θ) ψ
  | sfd_weaken {Γ Θ ψ φ} : sfoderiv Γ Θ ψ -> FoFvIn φ Γ -> sfoderiv Γ (φ :: Θ) ψ
  | sfd_contract {Γ Θ ψ φ} : sfoderiv Γ (φ :: φ :: Θ) ψ -> sfoderiv Γ (φ :: Θ) ψ
  | sfd_exchange {Γ} (Ξ Θ : list (sfoform Sg)) (φ χ : sfoform Sg) {ψ}
    : sfoderiv Γ (Ξ ++ φ :: χ :: Θ) ψ -> sfoderiv Γ (Ξ ++ χ :: φ :: Θ) ψ
  | sfd_weaken_ty {Γ Θ ψ} (y : SVar Sg) : sfoderiv Γ Θ ψ -> sfoderiv (y :: Γ) Θ ψ
  | sfd_exchange_ty (Δ Γ : SortedCtx Sg) (a c : SVar Sg) {Θ ψ}
    : sfoderiv (Δ ++ a :: c :: Γ) Θ ψ -> sfoderiv (Δ ++ c :: a :: Γ) Θ ψ
  | sfd_subst (Δ' Γ Δ : SortedCtx Sg) {Y : ss_sort Sg} (j : nat) (M : sterm Sg Y) {Θ ψ}
    : sfoderiv (Δ' ++ (Y, j) :: Δ) Θ ψ
      -> for_all (FoSubstitutable j M) Θ -> FoSubstitutable j M ψ
      -> TFvIn M (Δ' ++ Γ ++ Δ)
      -> sfoderiv (Δ' ++ Γ ++ Δ) (list_map (sfosubst j M) Θ) (sfosubst j M ψ)
  (* Fig. 4.1, the coherent connectives *)
  | sfd_top {Γ Θ} : FoCtxFvIn Θ Γ -> sfoderiv Γ Θ sfotop
  | sfd_bot {Γ Θ ψ} : FoCtxFvIn Θ Γ -> FoFvIn ψ Γ -> sfoderiv Γ (sfobot :: Θ) ψ
  | sfd_and {Γ Θ φ ψ} : sfoderiv Γ Θ φ -> sfoderiv Γ Θ ψ -> sfoderiv Γ Θ (sfoand φ ψ)
  | sfd_and_l {Γ Θ φ ψ} : sfoderiv Γ Θ (sfoand φ ψ) -> sfoderiv Γ Θ φ
  | sfd_and_r {Γ Θ φ ψ} : sfoderiv Γ Θ (sfoand φ ψ) -> sfoderiv Γ Θ ψ
  | sfd_or_l {Γ Θ φ ψ} : sfoderiv Γ Θ φ -> FoFvIn ψ Γ -> sfoderiv Γ Θ (sfoor φ ψ)
  | sfd_or_r {Γ Θ φ ψ} : sfoderiv Γ Θ ψ -> FoFvIn φ Γ -> sfoderiv Γ Θ (sfoor φ ψ)
  | sfd_or_elim {Γ Θ φ ψ χ}
    : sfoderiv Γ (φ :: Θ) χ -> sfoderiv Γ (ψ :: Θ) χ -> sfoderiv Γ (sfoor φ ψ :: Θ) χ
  | sfd_ex_intro {Γ Θ} (X : ss_sort Sg) (i : nat) (M : sterm Sg X) (ψ : sfoform Sg)
    : TFvIn M Γ -> FoSubstitutable i M ψ -> sfoderiv Γ Θ (sfosubst i M ψ)
      -> sfoderiv Γ Θ (sfoex X i ψ)
  | sfd_ex_elim {Γ Θ Ξ} (X : ss_sort Sg) (i : nat) (ψ χ : sfoform Sg)
    : sfoderiv Γ Θ (sfoex X i ψ) -> sfoderiv ((X, i) :: Γ) (ψ :: Ξ) χ
      -> ~ InList ((X, i) : SVar Sg) Γ -> FoCtxFvIn Ξ Γ -> FoFvIn χ Γ
      -> sfoderiv Γ (Ξ ++ Θ) χ
  (* Fig. 4.1, implication and the universal quantifier *)
  | sfd_imp_intro {Γ Θ φ ψ} : sfoderiv Γ (φ :: Θ) ψ -> sfoderiv Γ Θ (sfoimp φ ψ)
  | sfd_imp_elim {Γ Θ φ ψ} : sfoderiv Γ Θ (sfoimp φ ψ) -> sfoderiv Γ Θ φ -> sfoderiv Γ Θ ψ
  | sfd_all_intro {Γ Θ} (X : ss_sort Sg) (i : nat) (ψ : sfoform Sg)
    : sfoderiv ((X, i) :: Γ) Θ ψ -> ~ InList ((X, i) : SVar Sg) Γ -> FoCtxFvIn Θ Γ
      -> sfoderiv Γ Θ (sfoall X i ψ)
  | sfd_all_elim {Γ Θ} (X : ss_sort Sg) (i : nat) (M : sterm Sg X) (ψ : sfoform Sg)
    : sfoderiv Γ Θ (sfoall X i ψ) -> TFvIn M Γ -> FoSubstitutable i M ψ
      -> sfoderiv Γ Θ (sfosubst i M ψ)
  (* equality *)
  | sfd_eq_refl {Γ Θ} (X : ss_sort Sg) (M : sterm Sg X)
    : TFvIn M Γ -> FoCtxFvIn Θ Γ -> sfoderiv Γ Θ (sfoeq X M M)
  | sfd_eq_sym {Γ Θ X M M'} : sfoderiv Γ Θ (sfoeq X M M') -> sfoderiv Γ Θ (sfoeq X M' M)
  | sfd_eq_trans {Γ Θ X M M' M''}
    : sfoderiv Γ Θ (sfoeq X M M') -> sfoderiv Γ Θ (sfoeq X M' M'') -> sfoderiv Γ Θ (sfoeq X M M'')
  | sfd_replace {Γ Θ} {X : ss_sort Sg} (i : nat) {M M' : sterm Sg X} (ψ : sfoform Sg)
    : sfoderiv Γ Θ (sfoeq X M M') -> sfoderiv Γ Θ (sfosubst i M ψ)
      -> FoSubstitutable i M ψ -> FoSubstitutable i M' ψ
      -> sfoderiv Γ Θ (sfosubst i M' ψ).

  (** * 3. Derivable sequents are well formed *)

  Theorem sfoderiv_fv {Γ Θ χ} (d : sfoderiv Γ Θ χ) : FoCtxFvIn Θ Γ * FoFvIn χ Γ.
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
                   | Γ Θ φ ψ _ [[h1 h2] h3] | Γ Θ φ ψ _ [h1 h2] _ _
                   | Γ Θ X i ψ _ [_ h1] hn hΘ | Γ Θ X i M ψ _ [h1 h2] hM _
                   | Γ Θ X M hM hΘ | Γ Θ X M M' _ [h1 h2] | Γ Θ X M M' M'' _ [h1 h2] _ [_ h3]
                   | Γ Θ X i M M' ψ _ [h1 h2] _ [_ h3] _ _].
    - exact (hΘ, hχ).
    - exact ((hψ, tt), hψ).
    - exact (for_all_app _ _ _ h2 h1, h3).
    - exact ((hφ, h1), h2).
    - exact ((h1, h2), h3).
    - exact (foctxfvin_exchange Ξ Θ φ χ h1, h2).
    - exact (foctxfvin_mono (Γ' := y :: Γ) (fun x h => inr h) h1,
             fofvin_mono (Γ' := y :: Γ) (fun x h => inr h) h2).
    - exact (foctxfvin_mono (inlist_exchange Δ Γ a c) h1,
             fofvin_mono (inlist_exchange Δ Γ a c) h2).
    - (* substitution: the free variables of [φ[M/y]] are those of [φ] but [y], and [M]'s *)
      assert (sub : forall φ, FoFvIn φ (Δ' ++ (Y, j) :: Δ)
                              -> FoFvIn (sfosubst j M φ) (Δ' ++ Γ ++ Δ)).
      { intros φ hφ x hx. destruct (sfofree_sfosubst j M φ x hx) as [[h n] | h].
        - apply equiv_inlist_app.
          destruct ((equiv_inlist_app _ _ _)^-1 (hφ x h)) as [h' | [e | h']].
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
    - refine (h1, _). intros x [hx n]. exact (h2 x (sfofree_sfosubst_keep i M ψ x hx n)).
    - exact (for_all_app _ _ _ hΞ h1, hχ).
    - exact (h2, fun x h => match h with inl h => h1 x h | inr h => h3 x h end).
    - exact (h1, fun x h => h2 x (inr h)).
    - refine (hΘ, _). intros x [hx n].
      destruct (h1 x hx) as [e | h]; [destruct (n e) | exact h].
    - refine (h1, _). intros x hx. destruct (sfofree_sfosubst i M ψ x hx) as [[h n] | h].
      + exact (h2 x (h, n)).
      + exact (hM x h).
    - exact (hΘ, fun x h => match h with inl h => hM x h | inr h => hM x h end).
    - exact (h1, fun x h => match h with inl h => h2 x (inr h) | inr h => h2 x (inl h) end).
    - exact (h1, fun x h => match h with inl h => h2 x (inl h) | inr h => h3 x (inr h) end).
    - refine (h1, _). intros x hx. destruct (sfofree_sfosubst i M' ψ x hx) as [[h n] | h].
      + exact (h3 x (sfofree_sfosubst_keep i M ψ x h n)).
      + exact (h2 x (inr h)).
  Qed.

End Calculus.

(** * 4. Coherent derivations as first-order ones *)

(** A coherent specification's axioms, read as first-order sequents. *)
Definition sfo_of_coh {Sg : SortedSig} (A : CTheory Sg) : SFoTheory Sg
  := fun Γ Θ' χ' => {Θ : list (scform Sg) & {χ : scform Sg &
       A Γ Θ χ * (list_map sfoform_of_scform Θ = Θ') * (sfoform_of_scform χ = χ')}}.

Example sfo_of_coh_ax {Sg : SortedSig} (A : CTheory Sg) Γ Θ χ (a : A Γ Θ χ)
  : sfo_of_coh A Γ (list_map sfoform_of_scform Θ) (sfoform_of_scform χ)
  := (Θ; (χ; (a, idpath, idpath))).

Section Embed.

  Context {Sg : SortedSig}.

  Local Notation emb := (@sfoform_of_scform Sg).

  Lemma fofvin_of_cfvin {φ : scform Sg} {Γ : SortedCtx Sg}
    : CFvIn φ Γ -> FoFvIn (emb φ) Γ.
  Proof. intros h x hx. rewrite sfofree_of_scform in hx. exact (h x hx). Qed.

  Lemma foctxfvin_of_ctxfvin {Θ : list (scform Sg)} {Γ : SortedCtx Sg}
    : CtxFvIn Θ Γ -> FoCtxFvIn (list_map emb Θ) Γ.
  Proof. exact (for_all_list_map _ _ emb (fun φ => fofvin_of_cfvin) Θ). Qed.

  Lemma fosubstitutable_list_of_scform {Y : ss_sort Sg} (j : nat) (M : sterm Sg Y)
    (Θ : list (scform Sg))
    : for_all (CSubstitutable j M) Θ -> for_all (FoSubstitutable j M) (list_map emb Θ).
  Proof.
    apply for_all_list_map. intros φ h. rewrite fosubstitutable_of_scform. exact h.
  Qed.

  Lemma list_map_sfosubst_of_scform {Y : ss_sort Sg} (j : nat) (M : sterm Sg Y)
    (Θ : list (scform Sg))
    : list_map (sfosubst j M) (list_map emb Θ) = list_map emb (list_map (scfsubst j M) Θ).
  Proof.
    induction Θ as [| φ Θ IH]; cbn.
    - reflexivity.
    - rewrite IH, sfosubst_of_scform. reflexivity.
  Qed.

  (** Every coherent derivation is a first-order one. *)
  Theorem sfoderiv_of_scderiv (A : CTheory Sg) {Γ Θ χ} (d : scderiv A Γ Θ χ)
    : sfoderiv (sfo_of_coh A) Γ (list_map emb Θ) (emb χ).
  Proof.
    induction d as [Γ Θ χ a hΘ hχ | Γ ψ hψ | Γ Θ Θ' φ ψ _ IH1 _ IH2
                   | Γ Θ ψ φ _ IH hφ | Γ Θ ψ φ _ IH
                   | Γ Ξ Θ φ χ ψ _ IH | Γ Θ ψ y _ IH
                   | Δ Γ a c Θ ψ _ IH
                   | Δ' Γ Δ Y j M Θ ψ _ IH hΘ hψ hM
                   | Γ Θ hΘ | Γ Θ ψ hΘ hψ | Γ Θ φ ψ _ IH1 _ IH2
                   | Γ Θ φ ψ _ IH | Γ Θ φ ψ _ IH
                   | Γ Θ φ ψ _ IH hψ | Γ Θ φ ψ _ IH hφ
                   | Γ Θ φ ψ χ _ IH1 _ IH2
                   | Γ Θ X i M ψ hM hs _ IH
                   | Γ Θ Ξ X i ψ χ _ IH1 _ IH2 hn hΞ hχ
                   | Γ Θ X M hM hΘ | Γ Θ X M M' _ IH | Γ Θ X M M' M'' _ IH1 _ IH2
                   | Γ Θ X i M M' ψ _ IH1 _ IH2 hs hs'].
    - exact (sfd_axiom _ (Θ; (χ; (a, idpath, idpath)))
               (foctxfvin_of_ctxfvin hΘ) (fofvin_of_cfvin hχ)).
    - exact (sfd_ident _ (fofvin_of_cfvin hψ)).
    - rewrite list_map_app. exact (sfd_cut _ IH1 IH2).
    - exact (sfd_weaken _ IH (fofvin_of_cfvin hφ)).
    - exact (sfd_contract _ IH).
    - rewrite list_map_app in IH |- *. exact (sfd_exchange _ _ _ _ _ IH).
    - exact (sfd_weaken_ty _ y IH).
    - exact (sfd_exchange_ty _ Δ Γ a c IH).
    - rewrite <- list_map_sfosubst_of_scform, <- sfosubst_of_scform.
      refine (sfd_subst _ Δ' Γ Δ j M IH _ _ hM).
      + exact (fosubstitutable_list_of_scform j M Θ hΘ).
      + rewrite fosubstitutable_of_scform. exact hψ.
    - exact (sfd_top _ (foctxfvin_of_ctxfvin hΘ)).
    - exact (sfd_bot _ (foctxfvin_of_ctxfvin hΘ) (fofvin_of_cfvin hψ)).
    - exact (sfd_and _ IH1 IH2).
    - exact (sfd_and_l _ IH).
    - exact (sfd_and_r _ IH).
    - exact (sfd_or_l _ IH (fofvin_of_cfvin hψ)).
    - exact (sfd_or_r _ IH (fofvin_of_cfvin hφ)).
    - exact (sfd_or_elim _ IH1 IH2).
    - refine (sfd_ex_intro _ X i M (emb ψ) hM _ _).
      + rewrite fosubstitutable_of_scform. exact hs.
      + rewrite sfosubst_of_scform. exact IH.
    - rewrite list_map_app.
      exact (sfd_ex_elim _ X i (emb ψ) (emb χ) IH1 IH2 hn
               (foctxfvin_of_ctxfvin hΞ) (fofvin_of_cfvin hχ)).
    - exact (sfd_eq_refl _ X M hM (foctxfvin_of_ctxfvin hΘ)).
    - exact (sfd_eq_sym _ IH).
    - exact (sfd_eq_trans _ IH1 IH2).
    - rewrite <- sfosubst_of_scform. rewrite <- sfosubst_of_scform in IH2.
      refine (sfd_replace _ i (emb ψ) IH1 IH2 _ _);
        rewrite fosubstitutable_of_scform; assumption.
  Defined. (* data: a derivation *)

End Embed.
