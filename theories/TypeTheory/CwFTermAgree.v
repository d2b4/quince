(** Agreement of two strict morphisms from the term model, at raw
    members of classes. For [G1 G2 : CwFMor (term_cwf_u u) M], a raw
    context [Γ] agrees when every class containing it has [G1 X = G2 X];
    a raw type [A] in [Γ] agrees when every class of types containing it, in
    a class containing [Γ], agrees in the sense of [CwFMorAgree]; and
    likewise substitutions and terms with their types. These are the
    motives of the induction over the judgments of [CwFCalculus] that
    shows the two morphisms equal: each is a proposition, since the
    objects of [M]'s category form a set. This file builds classes from
    derivations, moves each predicate along derivable equalities, gives
    a type's agreement from a term's, and proves agreement for the
    contexts [1] and [Γ · A]. Substitutions, [o], [A[γ]], [a[γ]] and [q]
    are in [CwFTermAgreeSub].

    Everything here, and in [CwFTermAgreeSub] to [CwFTermAgreeCtx],
    holds at either value of the flag [u] of [CwFCalculus], in a section
    over an implicit [u] that the morphisms fix. The universe and its
    codes at [true] are in [CwFTermAgreeUniv].

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43): the
    term model is initial among small cwfs with the structures.

    Contents:
    1. Classes from derivations
    2. Agreement at members
    3. Along derivable equalities
    4. Contexts

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFMorphism, CwFCalculus, CwFCalculusBoundary,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermModel, CwFMorAgree; Categories Category, Functor; HoTT
    Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFMorphism CwFCalculus
  CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel
  CwFMorAgree.

(** * 1. Classes from derivations *)

Section Classes.

  Context {u : Bool} `{Univalence}.

  (** The class of [A], for [Γ ⊢ A] and [Γ] in [X]. *)
  Definition tty_cl {X : TCtxU u} {Γ : RCtx} {A : RTy} (m : CIn X Γ) (d : TyWfU u Γ A) : TTy X
    := pcl A (tr (tr (Γ; (m, d)))).

  Definition pin_tty_cl {X : TCtxU u} {Γ : RCtx} {A : RTy} (m : CIn X Γ) (d : TyWfU u Γ A)
    : PIn (tty_cl m d) A
    := pin_pcl _ _.

  (** The class of [γ], for [Δ ⊢ γ : Γ], [Δ] in [Y] and [Γ] in [X]. *)
  Definition tsub_cl {Y X : TCtxU u} {Δ Γ : RCtx} {γ : RSub} (n : CIn Y Δ) (m : CIn X Γ)
    (d : SubWfU u Δ γ Γ)
    : TSub Y X
    := pcl γ (tr (sub_rel_in n m d)).

  Definition pin_tsub_cl {Y X : TCtxU u} {Δ Γ : RCtx} {γ : RSub} (n : CIn Y Δ) (m : CIn X Γ)
    (d : SubWfU u Δ γ Γ)
    : PIn (tsub_cl n m d) γ
    := pin_pcl _ _.

  (** The class of [a], for [Γ ⊢ a : B], [Γ] in [X] and [B] in [T]. *)
  Definition ttm_cl {X : TCtxU u} {T : TTy X} {Γ : RCtx} {B : RTy} {a : RTm} (m : CIn X Γ)
    (mT : PIn T B) (d : TmWfU u Γ a B)
    : TTm X T
    := pcl a (tr (tm_rel_in m mT d)).

  Definition pin_ttm_cl {X : TCtxU u} {T : TTy X} {Γ : RCtx} {B : RTy} {a : RTm} (m : CIn X Γ)
    (mT : PIn T B) (d : TmWfU u Γ a B)
    : PIn (ttm_cl m mT d) a
    := pin_pcl _ _.

  Example tty_cl_base : tty_cl cin_one te_base = (tty_base_u u) := idpath.

  Example tsub_cl_unfold {Y X : TCtxU u} {Δ Γ : RCtx} {γ : RSub} (n : CIn Y Δ) (m : CIn X Γ)
    (d : SubWfU u Δ γ Γ)
    : tsub_cl n m d = pcl γ (tr (sub_rel_in n m d))
    := idpath.

  Example ttm_cl_unfold {X : TCtxU u} {T : TTy X} {Γ : RCtx} {B : RTy} {a : RTm} (m : CIn X Γ)
    (mT : PIn T B) (d : TmWfU u Γ a B)
    : ttm_cl m mT d = pcl a (tr (tm_rel_in m mT d))
    := idpath.

  (** A class containing [Γ · A] is the comprehension of the classes of
      [Γ] and [A]. *)
  Lemma cin_ext_inv {Y : TCtxU u} {Γ : RCtx} {A : RTy} (n : CIn Y (rc_ext Γ A))
    : merely {X : TCtxU u & {T : TTy X & CIn X Γ * PIn T A * (text X T = Y)}}.
  Proof.
    pose proof n.1 as w. strip_truncations.
    destruct (ctx_ext_inv w) as [dΓ dA].
    pose (m := cin_cl Γ (ctx_eq_wf_l dΓ)). pose (dA' := ty_eq_wf_l dA).
    exact (tr (_; (tty_cl m dA'; ((m, pin_tty_cl m dA'),
                                   pin_path _ (cin_text m (pin_tty_cl m dA')) n)))).
  Qed.

End Classes.

Section Agree.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u u) M).

  Local Notation F1 := (cm_fun G1).
  Local Notation F2 := (cm_fun G2).
  Local Notation AgreeTy := (AgreeTy G1 G2).
  Local Notation AgreeTot := (AgreeTot G1 G2).
  Local Notation AgreeSub := (AgreeSub G1 G2).

  (** * 2. Agreement at members *)

  Definition AgreeCtxAt (Γ : RCtx) : Type := forall X : TCtxU u, CIn X Γ -> F1 X = F2 X.

  Definition AgreeTyAt (Γ : RCtx) (A : RTy) : Type
    := forall (X : TCtxU u) (T : TTy X), CIn X Γ -> PIn T A -> AgreeTy T.

  Definition AgreeSubAt (Δ : RCtx) (γ : RSub) (Γ : RCtx) : Type
    := forall (Y X : TCtxU u) (s : TSub Y X), CIn Y Δ -> CIn X Γ -> PIn s γ -> AgreeSub s.

  Definition AgreeTmAt (Γ : RCtx) (a : RTm) (A : RTy) : Type
    := forall (X : TCtxU u) (T : TTy X) (t : TTm X T), CIn X Γ -> PIn T A -> PIn t a
         -> AgreeTot ((T; t) : total_tm_ob (term_cwf_u u) X).

  Example agree_ctx_at_unfold (Γ : RCtx)
    : AgreeCtxAt Γ = forall X : TCtxU u, CIn X Γ -> F1 X = F2 X
    := idpath.

  Example agree_ty_at_unfold (Γ : RCtx) (A : RTy)
    : AgreeTyAt Γ A = forall (X : TCtxU u) (T : TTy X), CIn X Γ -> PIn T A -> AgreeTy T
    := idpath.

  Example agree_sub_at_unfold (Δ : RCtx) (γ : RSub) (Γ : RCtx)
    : AgreeSubAt Δ γ Γ
      = forall (Y X : TCtxU u) (s : TSub Y X), CIn Y Δ -> CIn X Γ -> PIn s γ -> AgreeSub s
    := idpath.

  Example agree_tm_at_unfold (Γ : RCtx) (a : RTm) (A : RTy)
    : AgreeTmAt Γ a A
      = forall (X : TCtxU u) (T : TTy X) (t : TTm X T), CIn X Γ -> PIn T A -> PIn t a
          -> AgreeTot ((T; t) : total_tm_ob (term_cwf_u u) X)
    := idpath.

  Global Instance ishprop_agree_ctx_at (Γ : RCtx) : IsHProp (AgreeCtxAt Γ).
  Proof. unfold AgreeCtxAt. exact _. Qed.

  Global Instance ishprop_agree_ty_at (Γ : RCtx) (A : RTy) : IsHProp (AgreeTyAt Γ A).
  Proof. unfold AgreeTyAt. exact _. Qed.

  Global Instance ishprop_agree_sub_at (Δ : RCtx) (γ : RSub) (Γ : RCtx)
    : IsHProp (AgreeSubAt Δ γ Γ).
  Proof. unfold AgreeSubAt. exact _. Qed.

  Global Instance ishprop_agree_tm_at (Γ : RCtx) (a : RTm) (A : RTy) : IsHProp (AgreeTmAt Γ a A).
  Proof. unfold AgreeTmAt. exact _. Qed.

  (** A type agrees where a term of it does. *)
  Lemma agree_ty_at_tm {Γ : RCtx} {a : RTm} {A : RTy} (d : TmWfU u Γ a A) (h : AgreeTmAt Γ a A)
    : AgreeTyAt Γ A.
  Proof.
    intros X T m mT.
    exact (agree_tot_ty G1 G2 (h X T (ttm_cl m mT d) m mT (pin_ttm_cl m mT d))).
  Qed.

  (** * 3. Along derivable equalities *)

  Lemma cin_pres {X : TCtxU u} {Γ Γ' : RCtx} (d : CtxEqU u Γ Γ') (m : CIn X Γ') : CIn X Γ.
  Proof. exact (pin_pres (CtxEqU u) (@ce_sym u) (@ce_trans u) m (tr (ce_sym d))). Qed.

  Lemma agree_ctx_at_eq {Γ Γ' : RCtx} (d : CtxEqU u Γ Γ') (h : AgreeCtxAt Γ) : AgreeCtxAt Γ'.
  Proof. exact (fun X m => h X (cin_pres d m)). Qed.

  Lemma agree_ty_at_eq {Γ : RCtx} {A A' : RTy} (d : TyEqU u Γ A A') (h : AgreeTyAt Γ A)
    : AgreeTyAt Γ A'.
  Proof.
    intros X T m mT. apply (h X T m).
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) mT (tr (tr (Γ; (m, te_sym d))))).
  Qed.

  Lemma agree_ty_at_ctx {Γ Γ' : RCtx} {A : RTy} (d : CtxEqU u Γ Γ') (h : AgreeTyAt Γ A)
    : AgreeTyAt Γ' A.
  Proof. exact (fun X T m mT => h X T (cin_pres d m) mT). Qed.

  Lemma agree_sub_at_eq {Δ Γ : RCtx} {γ γ' : RSub} (d : SubEqU u Δ γ γ' Γ) (h : AgreeSubAt Δ γ Γ)
    : AgreeSubAt Δ γ' Γ.
  Proof.
    intros Y X s n m ms. apply (h Y X s n m).
    exact (pin_pres _ (sub_rel_sym Y X) (sub_rel_trans Y X) ms (tr (sub_rel_in n m (se_sym d)))).
  Qed.

  Lemma agree_sub_at_ctx {Δ Δ' Γ Γ' : RCtx} {γ : RSub} (dΔ : CtxEqU u Δ Δ') (dΓ : CtxEqU u Γ Γ')
    (h : AgreeSubAt Δ γ Γ)
    : AgreeSubAt Δ' γ Γ'.
  Proof. exact (fun Y X s n m ms => h Y X s (cin_pres dΔ n) (cin_pres dΓ m) ms). Qed.

  Lemma agree_tm_at_eq {Γ : RCtx} {a a' : RTm} {A : RTy} (d : TmEqU u Γ a a' A)
    (h : AgreeTmAt Γ a A)
    : AgreeTmAt Γ a' A.
  Proof.
    intros X T t m mT mt. apply (h X T t m mT).
    exact (pin_pres _ (tm_rel_sym X T) (tm_rel_trans X T) mt (tr (tm_rel_in m mT (me_sym d)))).
  Qed.

  (** Along equal contexts and types, as in the rule [me_pres]. *)
  Lemma agree_tm_at_conv {Γ Γ' : RCtx} {a : RTm} {A A' : RTy} (dΓ : CtxEqU u Γ Γ')
    (dA : TyEqU u Γ A A') (h : AgreeTmAt Γ a A)
    : AgreeTmAt Γ' a A'.
  Proof.
    intros X T t m mT mt. pose proof (cin_pres dΓ m) as m0. refine (h X T t m0 _ mt).
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) mT (tr (tr (Γ; (m0, te_sym dA))))).
  Qed.

  (** * 4. Contexts *)

  Lemma agree_ctx_at_one : AgreeCtxAt rc_one.
  Proof.
    intros X m. destruct (pin_path _ cin_one m). exact (agree_empty G1 G2).
  Qed.

  Lemma agree_ctx_at_ext {Γ : RCtx} {A : RTy} (hΓ : AgreeCtxAt Γ) (hA : AgreeTyAt Γ A)
    : AgreeCtxAt (rc_ext Γ A).
  Proof.
    intros Y n. pose proof (cin_ext_inv n) as w. strip_truncations.
    destruct w as [X [T [[m mT] e]]]. destruct e.
    exact (agree_ext G1 G2 (hΓ X m) (hA X T m mT)).
  Qed.

End Agree.
