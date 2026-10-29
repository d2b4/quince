(** Boundary lemmas for the calculus of categories with families. A
    derivable judgment presupposes the well-formedness of what it
    mentions: each side of a derivable equality is well formed;
    [Γ ⊢ A = A'] presupposes [Γ ⊢]; [Δ ⊢ γ = γ' : Γ]
    presupposes [Δ ⊢] and [Γ ⊢]; and [Γ ⊢ a = a' : A] presupposes
    [Γ ⊢ A]. Each is one induction over the rules, after a context
    equality inverts: [Γ · A = Γ' · A' ⊢] gives [Γ = Γ' ⊢] and
    [Γ ⊢ A = A'], and [1] equals no extension. With them, a term
    converts along an equality of types in its own context.

    Original, for the rules of Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, section 5.1.2 (pages 32-34), as
    [CwFCalculus] gives them, with the unit, identity, Π and Σ rules added
    there, and those of the universe; the paper states no boundary
    lemma. Each lemma holds with and without the universe rules.

    Contents:
    1. Inverting context equality
    2. Presuppositions
    3. Conversion

    Layer: TypeTheory.
    Dependencies: CwFCalculus; HoTT Basics, Types.Bool.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool.
From Quince.TypeTheory Require Import CwFCalculus.

Section Flag.

Context {u : Bool}.

(** * 1. Inverting context equality *)

(** What [Γ = Γ' ⊢] says of the outermost constructors. *)
Definition CtxEqHead (Γ Γ' : RCtx) : Type0
  := match Γ, Γ' with
     | rc_one, rc_one => Unit
     | rc_ext Γ0 A, rc_ext Γ0' A' => CtxEqU u Γ0 Γ0' * TyEqU u Γ0 A A'
     | _, _ => Empty
     end.

Example ctx_eq_head_one : CtxEqHead rc_one rc_one = Unit := idpath.

Fixpoint ctx_eq_head {Γ Γ'} (h : CtxEqU u Γ Γ') {struct h} : CtxEqHead Γ Γ'.
Proof.
  destruct h.
  - pose proof (ctx_eq_head _ _ h1) as k1. pose proof (ctx_eq_head _ _ h2) as k2.
    destruct Γ as [|Γ0 A], Γ' as [|Γ1 A1], Γ'' as [|Γ2 A2]; cbn in *;
      try exact tt; try contradiction.
    exact (ce_trans (fst k1) (fst k2),
           te_trans (snd k1) (te_pres (ce_sym (fst k1)) (snd k2))).
  - pose proof (ctx_eq_head _ _ h) as k.
    destruct Γ as [|Γ0 A], Γ' as [|Γ1 A1]; cbn in *; try exact tt; try contradiction.
    exact (ce_sym (fst k), te_pres (fst k) (te_sym (snd k))).
  - exact tt.
  - exact (h, t).
Qed.

(** [Γ · A = Γ' · A' ⊢] gives [Γ = Γ' ⊢] and [Γ ⊢ A = A']. *)
Definition ctx_ext_inv {Γ Γ' A A'} (h : CtxEqU u (rc_ext Γ A) (rc_ext Γ' A'))
  : CtxEqU u Γ Γ' * TyEqU u Γ A A'
  := ctx_eq_head h.

(** [Γ · A ⊢] gives [Γ ⊢ A]. *)
Definition ctx_ext_wf_ty {Γ A} (h : CtxWfU u (rc_ext Γ A)) : TyWfU u Γ A := snd (ctx_ext_inv h).

Theorem ctx_one_ne_ext {Γ A} (h : CtxEqU u rc_one (rc_ext Γ A)) : Empty.
Proof. exact (ctx_eq_head h). Qed.

Example ctx_ext_wf_ty_base : TyWfU u rc_one rt_base := ctx_ext_wf_ty (ce_ext ce_one te_base).

(** * 2. Presuppositions *)

(** Each side of a derivable equality is well formed. *)
Definition ctx_eq_wf_l {Γ Γ' : RCtx} (h : CtxEqU u Γ Γ') : CtxWfU u Γ := ce_trans h (ce_sym h).
Definition ctx_eq_wf_r {Γ Γ' : RCtx} (h : CtxEqU u Γ Γ') : CtxWfU u Γ' := ce_trans (ce_sym h) h.
Definition ty_eq_wf_l {Γ A A'} (h : TyEqU u Γ A A') : TyWfU u Γ A := te_trans h (te_sym h).
Definition ty_eq_wf_r {Γ A A'} (h : TyEqU u Γ A A') : TyWfU u Γ A' := te_trans (te_sym h) h.
Definition sub_eq_wf_l {Δ γ γ' Γ} (h : SubEqU u Δ γ γ' Γ) : SubWfU u Δ γ Γ := se_trans h (se_sym h).
Definition sub_eq_wf_r {Δ γ γ' Γ} (h : SubEqU u Δ γ γ' Γ) : SubWfU u Δ γ' Γ := se_trans (se_sym h) h.
Definition tm_eq_wf_l {Γ a a' A} (h : TmEqU u Γ a a' A) : TmWfU u Γ a A := me_trans h (me_sym h).
Definition tm_eq_wf_r {Γ a a' A} (h : TmEqU u Γ a a' A) : TmWfU u Γ a' A := me_trans (me_sym h) h.

Example ctx_eq_wf_l_one : ctx_eq_wf_l ce_one = ce_trans ce_one (ce_sym ce_one) := idpath.

(** [Γ ⊢ A[id] = A[id]] from [Γ ⊢ A]. *)
Example ty_wf_sub_id {Γ : RCtx} {A : RTy} (h : TyWfU u Γ A) : TyWfU u Γ (rt_sub A (rs_id Γ))
  := ty_eq_wf_l (te_id h).

Fixpoint ty_eq_ctx {Γ A A'} (h : TyEqU u Γ A A') {struct h} : CtxWfU u Γ
with sub_eq_ctx {Δ γ γ' Γ} (h : SubEqU u Δ γ γ' Γ) {struct h} : CtxWfU u Δ * CtxWfU u Γ.
Proof.
  - destruct h.
    + exact (ty_eq_ctx _ _ _ h1).
    + exact (ty_eq_ctx _ _ _ h).
    + exact (ctx_eq_wf_r c).
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact (fst (sub_eq_ctx _ _ _ _ s0)).
    + exact (ty_eq_ctx _ _ _ h).
    + exact ce_one.
    + exact c.
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact (ty_eq_ctx _ _ _ h).
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact (ty_eq_ctx _ _ _ h1).
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact (ty_eq_ctx _ _ _ h1).
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact c.
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact c.
    + exact (fst (sub_eq_ctx _ _ _ _ s)).
    + exact c.
    + exact c.
    + exact c.
  - destruct h.
    + exact (sub_eq_ctx _ _ _ _ h1).
    + exact (sub_eq_ctx _ _ _ _ h).
    + exact (ctx_eq_wf_r c, ctx_eq_wf_r c0).
    + exact (ctx_eq_wf_l c, ctx_eq_wf_l c).
    + exact (ctx_eq_wf_l c, ce_one).
    + exact (fst (sub_eq_ctx _ _ _ _ h1), snd (sub_eq_ctx _ _ _ _ h2)).
    + exact (ce_ext (ty_eq_ctx _ _ _ t) (ty_eq_wf_l t), ty_eq_ctx _ _ _ t).
    + exact (fst (sub_eq_ctx _ _ _ _ h),
             ce_ext (snd (sub_eq_ctx _ _ _ _ h)) (ty_eq_wf_l t)).
    + exact (fst (sub_eq_ctx _ _ _ _ h3), snd (sub_eq_ctx _ _ _ _ h1)).
    + exact (sub_eq_ctx _ _ _ _ h).
    + exact (sub_eq_ctx _ _ _ _ h).
    + exact (sub_eq_ctx _ _ _ _ h).
    + exact (fst (sub_eq_ctx _ _ _ _ h), ty_eq_ctx _ _ _ t).
    + exact (sub_eq_ctx _ _ _ _ h).
Qed.

Fixpoint tm_eq_ty {Γ a a' A} (h : TmEqU u Γ a a' A) {struct h} : TyWfU u Γ A.
Proof.
  destruct h.
  - exact (tm_eq_ty _ _ _ _ h1).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (te_pres c (ty_eq_wf_r t)).
  - exact (te_sub (tm_eq_ty _ _ _ _ h) (sub_eq_wf_l s)).
  - exact (te_sub (ty_eq_wf_l t) (se_p (ty_eq_wf_l t))).
  - exact (te_sub (te_sub (tm_eq_ty _ _ _ _ h) s) s0).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (te_sub t s).
  - exact (te_unit c).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (te_eq (tm_eq_ty _ _ _ _ h) (tm_eq_wf_l h) (tm_eq_wf_l h)).
  - exact (tm_eq_ty _ _ _ _ h1).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (te_pi (ty_eq_wf_l t) (tm_eq_ty _ _ _ _ h)).
  - exact (ty_eq_wf_l t).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (te_sub (te_pi t (tm_eq_ty _ _ _ _ h)) s).
  - exact (te_sig (tm_eq_ty _ _ _ _ h1) (ty_eq_wf_l t)).
  - exact (ty_eq_wf_l t).
  - pose proof (ty_eq_wf_l t) as e. pose proof (ty_eq_wf_l t0) as t1.
    pose proof (ty_eq_ctx e) as w.
    exact (te_sub t1 (se_pair e (se_id w)
                        (me_pres w (te_sym (te_id e)) (me_fst e t1 (tm_eq_wf_l h))))).
  - exact (tm_eq_ty _ _ _ _ h1).
  - exact (tm_eq_ty _ _ _ _ h2).
  - exact (tm_eq_ty _ _ _ _ h).
  - exact (te_sub (te_sig (tm_eq_ty _ _ _ _ h1) t) s).
  - exact (te_univ p c).
  - exact (te_univ p (fst (sub_eq_ctx s))).
  - exact (te_univ p (ty_eq_ctx (tm_eq_ty _ _ _ _ h1))).
  - exact (te_univ p (fst (sub_eq_ctx s))).
  - exact (te_univ p (ty_eq_ctx (tm_eq_ty _ _ _ _ h1))).
  - exact (te_univ p (fst (sub_eq_ctx s))).
Qed.

Definition sub_eq_dom {Δ γ γ' Γ} (h : SubEqU u Δ γ γ' Γ) : CtxWfU u Δ := fst (sub_eq_ctx h).

Definition sub_eq_cod {Δ γ γ' Γ} (h : SubEqU u Δ γ γ' Γ) : CtxWfU u Γ := snd (sub_eq_ctx h).

Definition tm_eq_ctx {Γ a a' A} (h : TmEqU u Γ a a' A) : CtxWfU u Γ := ty_eq_ctx (tm_eq_ty h).

Example tm_eq_ctx_q_base : CtxWfU u rc_one_base := tm_eq_ctx (me_q te_base).

(** * 3. Conversion *)

(** [Γ ⊢ a = a' : A] and [Γ ⊢ A = A'] give [Γ ⊢ a = a' : A']. *)
Definition me_conv {Γ A A' a a'} (e : TyEqU u Γ A A') (h : TmEqU u Γ a a' A) : TmEqU u Γ a a' A'
  := me_pres (ty_eq_ctx e) e h.

(** [1 ⊢ ⟨tt, tt⟩ : Σ(N₁, N₁)]. *)
Example tm_wf_pair_tt
  : TmWfU u rc_one (rm_pair rt_unit rm_tt rm_tt) (rt_sig rt_unit rt_unit)
  := me_pair (te_unit (ce_ext ce_one (te_unit ce_one))) (me_tt ce_one)
       (me_conv (te_sym (te_unit_sub (se_pair (te_unit ce_one) (se_id ce_one)
                                         (me_conv (te_sym (te_unit_sub (se_id ce_one)))
                                            (me_tt ce_one)))))
          (me_tt ce_one)).

(** [Δ ⊢ γ = γ' : Γ] and [Γ = Γ' ⊢] give [Δ ⊢ γ = γ' : Γ']. *)
Definition se_conv {Δ Γ Γ' γ γ'} (e : CtxEqU u Γ Γ') (h : SubEqU u Δ γ γ' Γ) : SubEqU u Δ γ γ' Γ'
  := se_pres (sub_eq_dom h) e h.

(** [1 · o ⊢ q_o : o[p_o][id]]. *)
Example me_conv_q_base
  : TmWfU u rc_one_base (rm_q rt_base)
      (rt_sub (rt_sub rt_base (rs_p rt_base)) (rs_id rc_one_base))
  := me_conv (te_sym (te_id (tm_eq_ty (me_q te_base)))) (me_q te_base).

End Flag.
