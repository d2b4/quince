(** Agreement at members for the operations of a category with
    families. With [CwFTermAgree]'s predicates for two strict morphisms
    [G1 G2] from the term model: composites, identities, substitutions
    into [1], projections [p_A] and pairs [⟨γ, a⟩_A] agree where their
    parts do; so do the base type [o] when both morphisms preserve it,
    [A[γ]], [a[γ]] and [q_A]. Each proof finds the class of the
    composite raw expression as the operation of the term model on the
    classes of its parts, by the [pin_*] lemmas, and applies the lemma
    of [CwFMorAgree] or [CwFMorAgreeExt] for that operation.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43).

    Contents:
    1. Substitutions
    2. Types
    3. Terms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFMorphism, CwFWeaken,
    CwFMorUnitId, CwFCalculus, CwFCalculusBoundary, CwFTermClasses,
    CwFTermCategory, CwFTermTypes, CwFTermTerms, CwFTermModel,
    CwFMorAgree, CwFMorAgreeExt, CwFTermAgree; Categories Category,
    Functor; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFMorphism CwFWeaken CwFMorUnitId
  CwFCalculus CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms
  CwFTermModel CwFMorAgree CwFMorAgreeExt CwFTermAgree.

Section AgreeSub.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u u) M).

  Local Notation AgreeCtxAt := (AgreeCtxAt G1 G2).
  Local Notation AgreeTyAt := (AgreeTyAt G1 G2).
  Local Notation AgreeSubAt := (AgreeSubAt G1 G2).
  Local Notation AgreeTmAt := (AgreeTmAt G1 G2).

  (** * 1. Substitutions *)

  (** [γ ∘ δ], for [Θ ⊢ δ : Δ] and [Δ ⊢ γ : Γ]. *)
  Lemma agree_sub_at_comp {Θ Δ Γ : RCtx} {γ δ : RSub} (dγ : SubWfU u Δ γ Γ) (dδ : SubWfU u Θ δ Δ)
    (hΔ : AgreeCtxAt Δ) (hγ : AgreeSubAt Δ γ Γ) (hδ : AgreeSubAt Θ δ Δ)
    : AgreeSubAt Θ (rs_comp γ δ) Γ.
  Proof.
    intros Z X s k m ms. pose (n := cin_cl Δ (sub_eq_dom dγ)).
    destruct (pin_path _ (pin_tsub_comp (pin_tsub_cl k n dδ) (pin_tsub_cl n m dγ)) ms).
    exact (agree_comp G1 G2 (hΔ _ n) (hδ _ _ _ k n (pin_tsub_cl k n dδ))
             (hγ _ _ _ n m (pin_tsub_cl n m dγ))).
  Qed.

  Lemma agree_sub_at_id (Γ : RCtx) : AgreeSubAt Γ (rs_id Γ) Γ.
  Proof.
    intros Y X s n m ms. destruct (pin_path _ n m).
    destruct (pin_path _ (pin_tsub_id n) ms). exact (agree_id G1 G2 Y).
  Qed.

  (** Every substitution into [1]. *)
  Lemma agree_sub_at_one (Δ : RCtx) (γ : RSub) : AgreeSubAt Δ γ rc_one.
  Proof.
    intros Y X s n m ms. destruct (pin_path _ cin_one m). exact (agree_bang G1 G2 s).
  Qed.

  Lemma agree_sub_at_p {Γ : RCtx} {A : RTy} (hΓ : AgreeCtxAt Γ) (hA : AgreeTyAt Γ A)
    : AgreeSubAt (rc_ext Γ A) (rs_p A) Γ.
  Proof.
    intros Y X s n m ms. pose proof (cin_ext_inv n) as w. strip_truncations.
    destruct w as [X' [T [[m' mT] e]]]. destruct e, (pin_path _ m' m).
    destruct (pin_path _ (pin_tp m' mT) ms). exact (agree_p G1 G2 (hΓ _ m') (hA _ _ m' mT)).
  Qed.

  (** [⟨γ, a⟩_A], for [Δ ⊢ γ : Γ] and [Δ ⊢ a : A[γ]]. *)
  Lemma agree_sub_at_pair {Δ Γ : RCtx} {A : RTy} {γ : RSub} {a : RTm} (dA : TyWfU u Γ A)
    (dγ : SubWfU u Δ γ Γ) (da : TmWfU u Δ a (rt_sub A γ)) (hΔ : AgreeCtxAt Δ) (hΓ : AgreeCtxAt Γ)
    (hA : AgreeTyAt Γ A) (hγ : AgreeSubAt Δ γ Γ) (ha : AgreeTmAt Δ a (rt_sub A γ))
    : AgreeSubAt Δ (rs_pair γ a A) (rc_ext Γ A).
  Proof.
    intros Y Z r n k mu. pose (m := cin_cl Γ (ty_eq_ctx dA)).
    pose (T := tty_cl m dA). pose (s := tsub_cl n m dγ).
    pose (mTs := pin_tty_sub (pin_tty_cl m dA) (pin_tsub_cl n m dγ) : PIn (tty_sub T s) _).
    pose (t := ttm_cl n mTs da).
    destruct (pin_path _ (cin_text m (pin_tty_cl m dA)) k).
    destruct (pin_path _ (pin_tpair (pin_tsub_cl n m dγ) (pin_ttm_cl n mTs da) (pin_tty_cl m dA))
                mu).
    refine (agree_ext_hom G1 G2 (hΔ _ n) (hΓ _ m) (hA _ _ m (pin_tty_cl m dA)) _ _).
    - change (AgreeSub G1 G2 (cat_comp (cwf_pair (term_cwf_u u) s t) (cwf_p (term_cwf_u u) _ T))).
      rewrite (cwf_p_pair (term_cwf_u u) s t). exact (hγ _ _ _ n m (pin_tsub_cl n m dγ)).
    - change (AgreeTot G1 G2 (cwf_ext_tm (term_cwf_u u) (cwf_pair (term_cwf_u u) s t))).
      rewrite (cwf_ext_tm_pair (term_cwf_u u) s t). exact (ha _ _ _ n mTs (pin_ttm_cl n mTs da)).
  Qed.

  (** * 2. Types *)

  Lemma agree_ty_at_base {ob : cwf_ty M (cwf_empty M)}
    (h1 : PreservesBase G1 (term_cwf_base_u u) ob) (h2 : PreservesBase G2 (term_cwf_base_u u) ob)
    : AgreeTyAt rc_one rt_base.
  Proof.
    intros X T m mT. destruct (pin_path _ cin_one m).
    destruct (pin_path _ (pin_tty_cl cin_one te_base) mT). exact (agree_base G1 G2 h1 h2).
  Qed.

  (** [A[γ]], for [Γ ⊢ A] and [Δ ⊢ γ : Γ]. *)
  Lemma agree_ty_at_sub {Δ Γ : RCtx} {A : RTy} {γ : RSub} (dA : TyWfU u Γ A) (dγ : SubWfU u Δ γ Γ)
    (hΓ : AgreeCtxAt Γ) (hA : AgreeTyAt Γ A) (hγ : AgreeSubAt Δ γ Γ)
    : AgreeTyAt Δ (rt_sub A γ).
  Proof.
    intros Y T n mT. pose (m := cin_cl Γ (ty_eq_ctx dA)).
    destruct (pin_path _ (pin_tty_sub (pin_tty_cl m dA) (pin_tsub_cl n m dγ)) mT).
    exact (agree_ty_sub G1 G2 (hΓ _ m) (hA _ _ m (pin_tty_cl m dA))
             (hγ _ _ _ n m (pin_tsub_cl n m dγ))).
  Qed.

  (** * 3. Terms *)

  (** [a[γ]], for [Γ ⊢ a : A] and [Δ ⊢ γ : Γ]. *)
  Lemma agree_tm_at_sub {Δ Γ : RCtx} {A : RTy} {a : RTm} {γ : RSub} (da : TmWfU u Γ a A)
    (dγ : SubWfU u Δ γ Γ) (hΓ : AgreeCtxAt Γ) (ha : AgreeTmAt Γ a A) (hγ : AgreeSubAt Δ γ Γ)
    : AgreeTmAt Δ (rm_sub a γ) (rt_sub A γ).
  Proof.
    intros Y T r n mT mu. pose (m := cin_cl Γ (tm_eq_ctx da)).
    pose (dA := tm_eq_ty da).
    destruct (pin_path _ (pin_tty_sub (pin_tty_cl m dA) (pin_tsub_cl n m dγ)) mT).
    destruct (pin_path _ (pin_ttm_sub (pin_tsub_cl n m dγ) (pin_ttm_cl m (pin_tty_cl m dA) da))
                mu).
    exact (agree_tot_sub G1 G2 (hΓ _ m) (ha _ _ _ m (pin_tty_cl m dA) (pin_ttm_cl m _ da))
             (hγ _ _ _ n m (pin_tsub_cl n m dγ))).
  Qed.

  Lemma agree_tm_at_q {Γ : RCtx} {A : RTy} (hΓ : AgreeCtxAt Γ) (hA : AgreeTyAt Γ A)
    : AgreeTmAt (rc_ext Γ A) (rm_q A) (rt_sub A (rs_p A)).
  Proof.
    intros Y T r n mT mu. pose proof (cin_ext_inv n) as w. strip_truncations.
    destruct w as [X [T' [[m mT'] e]]]. destruct e.
    destruct (pin_path _ (pin_tty_sub mT' (pin_tp m mT')) mT).
    destruct (pin_path _ (pin_tq m mT') mu). exact (agree_q G1 G2 (hΓ _ m) (hA _ _ m mT')).
  Qed.

End AgreeSub.
