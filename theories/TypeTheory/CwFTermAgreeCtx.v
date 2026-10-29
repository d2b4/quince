(** Agreement of every type in a raw context. For two strict morphisms
    [G1 G2 : CwFMor term_cwf M], [AgreeCtxAll Γ] says, by recursion on
    the raw context, that each type of [Γ] agrees at members
    ([AgreeTyAt] of [CwFTermAgree]) in the context before it. It gives
    [AgreeCtxAt Γ], and it moves along derivable equalities of contexts.
    It is the context part of the motives of the induction in
    [CwFTermUnique]: comprehension is not injective on types, so
    [AgreeCtxAt (Γ · A)] alone would not give [AgreeTyAt Γ A] back where
    the rule for [λ⁻¹] needs it.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43).

    Contents:
    1. Agreement of every type in a context

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFCalculus, CwFCalculusBoundary,
    CwFTermModel, CwFTermAgree; Categories Category; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFCalculus CwFCalculusBoundary
  CwFTermModel CwFTermAgree.

Section AgreeCtx.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u u) M).

  (** * 1. Agreement of every type in a context *)

  Fixpoint AgreeCtxAll (Γ : RCtx) : Type
    := match Γ with
       | rc_one => Unit
       | rc_ext Γ0 A => AgreeCtxAll Γ0 * AgreeTyAt G1 G2 Γ0 A
       end.

  Example agree_ctx_all_one_base
    : AgreeCtxAll rc_one_base = (Unit * AgreeTyAt G1 G2 rc_one rt_base)
    := idpath.

  Global Instance ishprop_agree_ctx_all (Γ : RCtx) : IsHProp (AgreeCtxAll Γ).
  Proof. induction Γ as [| Γ IH A]; exact _. Qed.

  Lemma agree_ctx_all_at {Γ : RCtx} (h : AgreeCtxAll Γ) : AgreeCtxAt G1 G2 Γ.
  Proof.
    induction Γ as [| Γ IH A].
    - exact (agree_ctx_at_one G1 G2).
    - exact (agree_ctx_at_ext G1 G2 (IH (fst h)) (snd h)).
  Qed.

  Lemma agree_ctx_all_eq {Γ Γ' : RCtx} (d : CtxEqU u Γ Γ') (h : AgreeCtxAll Γ) : AgreeCtxAll Γ'.
  Proof.
    revert Γ' d. induction Γ as [| Γ IH A]; intros [| Γ' A'] d.
    - exact tt.
    - exact (Empty_rec (ctx_one_ne_ext d)).
    - exact (Empty_rec (ctx_one_ne_ext (ce_sym d))).
    - destruct (ctx_ext_inv d) as [dΓ dA].
      exact (IH (fst h) Γ' dΓ, agree_ty_at_ctx G1 G2 dΓ (agree_ty_at_eq G1 G2 dA (snd h))).
  Qed.

End AgreeCtx.
