(** Soundness of the interpretation of [CwFInterp], for the rules of a
    category with families: the statements, and closure under the rules
    for contexts and types. A judgment is sound when its context is
    defined and both sides are defined with equal values there: [Γ = Γ'
    ⊢] when [Γ] and [Γ'] give one telescope [t]; [Γ ⊢ A = A'] when [Γ]
    gives [t] and [A] and [A'] one type at [t]; [Δ ⊢ γ = γ' : Γ] when
    [Δ] and [Γ] give [t] and [u], and [γ] and [γ'] one morphism from
    [tobj t] to [tobj u] with target [u]; [Γ ⊢ a = a' : A] when [Γ]
    gives [t], and [a] and [a'] one term at [t] whose type is the value
    of [A]. A context's value is unique, so each statement gives its
    values at any telescope its context is defined as ([ty_at],
    [sub_at], [tm_at]). Each rule is a lemma from the soundness of its
    premises to that of its conclusion, here for the per rules,
    preservation, congruence and conversion of contexts and types and
    the base type; [CwFSoundSub] has those of substitutions and terms.
    The derivations are a mutual inductive family, so the theorem that
    every derivable judgment is sound needs the rules of the type
    formers too. Every statement here and in the files after it is over
    the interpretation at a partial universe with codes [V], as
    [CwFInterp] gives it, so it holds whether or not the model has a
    universe; at [pnone] it is the soundness of the calculus without
    one.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as the section 17 map row cites it:
    soundness of the partial interpretation, by induction on
    derivations, every derivable judgment being defined. With explicit
    substitution, each conversion rule is one equation of the category
    with families and no substitution lemma is needed.

    Contents:
    1. Values
    2. Sound judgments
    3. Contexts and types

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, NaturalModelCwF,
    CwFCalculus, CwFTelescope, CwFInterp; Categories Category, Functor,
    Elements; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma
  NaturalModelCwF CwFCalculus CwFTelescope CwFInterp.

(** * 1. Values *)

(** A defined value along a path. *)
Definition pdef_path {X : Type} {p : Partial X} {x y : X} (h : PDef p x) (e : x = y) : PDef p y
  := (h.1; h.2 @ e).

Example pdef_path_pret {X : Type} (x : X) : pdef_path (pdef_pret x) idpath = pdef_pret x
  := idpath.

Section Sound.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iC := (int_ctx_u M N1 I P S ob V).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).

  (** Two morphisms with one target, values of one substitution, are equal. *)
  Lemma sub_value_unique {t u : SCtx M} {p : Partial (SubOf M t)} {f g : hom (sobj t) (sobj u)}
    (h : PDef p (u; f)) (h' : PDef p (u; g)) : f = g.
  Proof.
    pose proof (pdef_unique h h') as e. refine (_ @ e..2).
    exact (ap (fun r => transport (fun v => hom (sobj t) (sobj v)) r f) (path_ishprop idpath e..1)).
  Qed.

  Definition pdef_sub_path {t u : SCtx M} {p : Partial (SubOf M t)} {f g : hom (sobj t) (sobj u)}
    (h : PDef p (u; f)) (e : f = g) : PDef p (u; g)
    := pdef_path h (ap (exist _ u) e).

  (** [Γ · A] is [t] extended by [B] where [Γ] is [t] and [A] is [B]. *)
  Definition pdef_ctx_ext {Γ : RCtx} {A : RTy} {t : SCtx M} {B : Ty (sobj t)}
    (h : PDef (iC Γ) t) (hA : PDef (iT A t) B) : PDef (iC (rc_ext Γ A)) (sext t B)
    := pdef_pbind h (pdef_pbind hA (pdef_pret (sext t B))).

  Lemma pdef_ctx_ext_inv {Γ : RCtx} {A : RTy} {v : SCtx M} (h : PDef (iC (rc_ext Γ A)) v)
    : {t : SCtx M & {B : Ty (sobj t) & PDef (iC Γ) t * PDef (iT A t) B * (sext t B = v)}}.
  Proof.
    destruct (pdef_pbind_inv h) as [t [ht k]]. destruct (pdef_pbind_inv k) as [B [hB k']].
    exact (t; (B; ((ht, hB), k'.2))).
  Qed.

  (** [A[γ]] is [B[f]] where [γ] is [f] and [A] is [B]. *)
  Definition pdef_ty_sub (A : RTy) (γ : RSub) {t u : SCtx M} {f : hom (sobj t) (sobj u)}
    {B : Ty (sobj u)} (hs : PDef (iS γ t) (u; f)) (hA : PDef (iT A u) B)
    : PDef (iT (rt_sub A γ) t) (ty_subst Ty f B)
    := pdef_pbind hs (pdef_pbind hA (pdef_pret (ty_subst Ty f B))).

  (** [γ ∘ δ] is [g · f] where [δ] is [g] and [γ] is [f]. *)
  Definition pdef_sub_comp (γ δ : RSub) {t s u : SCtx M} {g : hom (sobj t) (sobj s)}
    {f : hom (sobj s) (sobj u)} (hg : PDef (iS δ t) (s; g)) (hf : PDef (iS γ s) (u; f))
    : PDef (iS (rs_comp γ δ) t) (u; cat_comp g f)
    := pdef_pbind hg (pdef_pbind hf (pdef_pret ((u; cat_comp g f) : SubOf M t))).

  (** [a[γ]] is [z] substituted along [f] where [γ] is [f] and [a] is [z]. *)
  Definition pdef_tm_sub (a : RTm) (γ : RSub) {t u : SCtx M} {f : hom (sobj t) (sobj u)}
    {z : TmOf M u} (hs : PDef (iS γ t) (u; f)) (ha : PDef (iM a u) z)
    : PDef (iM (rm_sub a γ) t) (total_tm_fmor M f z)
    := pdef_pbind hs (pdef_pbind ha (pdef_pret (total_tm_fmor M f z))).

  (** [z] checked against [A] along [e : z.1 = A]. *)
  Definition pdef_pcheck_along {t : SCtx M} (z : TmOf M t) (A : Ty (sobj t)) (e : z.1 = A)
    : PDef (pcheck M z A) (transport (fun B => Tm (sobj t; B)) e z.2)
    := pdef_pbind (pdef_pguard _ e) (pdef_pret (transport (fun B => Tm (sobj t; B)) e z.2)).

  (** [⟨γ, a⟩_A] where [γ] is [f], [A] is [B] and [a] a term of [B[f]]. *)
  Definition pdef_sub_pair (γ : RSub) (a : RTm) (A : RTy) {t u : SCtx M}
    {f : hom (sobj t) (sobj u)} {B : Ty (sobj u)} {z : TmOf M t}
    (hs : PDef (iS γ t) (u; f)) (hA : PDef (iT A u) B) (ha : PDef (iM a t) z)
    (e : z.1 = ty_subst Ty f B)
    : PDef (iS (rs_pair γ a A) t)
        (sext u B; cwf_pair M f (transport (fun B' => Tm (sobj t; B')) e z.2))
    := pdef_pbind hs (pdef_pbind hA (pdef_pbind ha
         (pdef_pbind (pdef_pcheck_along z _ e) (pdef_pret ((sext u B; cwf_pair M f
           (transport (fun B' => Tm (sobj t; B')) e z.2)) : SubOf M t))))).

  (** * 2. Sound judgments *)

  (** [A] and [A'] are one type at [t]. *)
  Definition TyAt (t : SCtx M) (A A' : RTy) : Type
    := {B : Ty (sobj t) & PDef (iT A t) B * PDef (iT A' t) B}.

  (** [γ] and [γ'] are one morphism into [u] at [t]. *)
  Definition SubAt (t u : SCtx M) (γ γ' : RSub) : Type
    := {f : hom (sobj t) (sobj u) & PDef (iS γ t) (u; f) * PDef (iS γ' t) (u; f)}.

  (** [a] and [a'] are one term at [t], of the type [A] is. *)
  Definition TmAt (t : SCtx M) (a a' : RTm) (A : RTy) : Type
    := {z : TmOf M t & PDef (iT A t) z.1 * (PDef (iM a t) z * PDef (iM a' t) z)}.

  Definition SCtxEq (Γ Γ' : RCtx) : Type := {t : SCtx M & PDef (iC Γ) t * PDef (iC Γ') t}.

  Definition STyEq (Γ : RCtx) (A A' : RTy) : Type := {t : SCtx M & PDef (iC Γ) t * TyAt t A A'}.

  Definition SSubEq (Δ : RCtx) (γ γ' : RSub) (Γ : RCtx) : Type
    := {t : SCtx M & {u : SCtx M & PDef (iC Δ) t * PDef (iC Γ) u * SubAt t u γ γ'}}.

  Definition STmEq (Γ : RCtx) (a a' : RTm) (A : RTy) : Type
    := {t : SCtx M & PDef (iC Γ) t * TmAt t a a' A}.

  Example sctx_eq_one_base : SCtxEq rc_one_base rc_one_base
    := (sext (sempty M) ob;
         (pdef_int_ctx_one_base M N1 I P S ob V, pdef_int_ctx_one_base M N1 I P S ob V)).

  Example sty_eq_base : STyEq rc_one rt_base rt_base
    := (sempty M; (pdef_pret _, (ob; (pdef_pret _, pdef_pret _)))).

  Example ssub_eq_id_one : SSubEq rc_one (rs_id rc_one) (rs_id rc_one) rc_one
    := (sempty M; (sempty M; ((pdef_pret _, pdef_pret _),
         (cat_id (sobj (sempty M)); (pdef_pret _, pdef_pret _))))).

  Example stm_eq_tt : STmEq rc_one rm_tt rm_tt rt_unit
    := (sempty M; (pdef_pret _,
         ((unit_ty N1 _; unit_tt N1 _); (pdef_pret _, (pdef_pret _, pdef_pret _))))).

  Definition ty_at {Γ : RCtx} {A A' : RTy} {t : SCtx M} (h : PDef (iC Γ) t) (k : STyEq Γ A A')
    : TyAt t A A'
    := transport (fun t => TyAt t A A') (pdef_unique (fst k.2) h) (snd k.2).

  Lemma sub_at {Δ Γ : RCtx} {γ γ' : RSub} {t u : SCtx M} (h : PDef (iC Δ) t)
    (hu : PDef (iC Γ) u) (l : SSubEq Δ γ γ' Γ)
    : SubAt t u γ γ'.
  Proof.
    destruct l as [t' [u' [[h' hu'] s]]].
    destruct (pdef_unique h' h), (pdef_unique hu' hu). exact s.
  Qed.

  Definition tm_at {Γ : RCtx} {a a' : RTm} {A : RTy} {t : SCtx M} (h : PDef (iC Γ) t)
    (m : STmEq Γ a a' A)
    : TmAt t a a' A
    := transport (fun t => TmAt t a a' A) (pdef_unique (fst m.2) h) (snd m.2).

  (** The value of [o] at [1] is [o]. *)
  Example ty_at_base : (ty_at (Γ := rc_one) (pdef_pret _) sty_eq_base).1 = ob
    := pdef_unique (fst (ty_at (Γ := rc_one) (pdef_pret _) sty_eq_base).2) (pdef_pret ob).

  (** * 3. Contexts and types *)

  Lemma sound_ce_trans {Γ Γ' Γ''} : SCtxEq Γ Γ' -> SCtxEq Γ' Γ'' -> SCtxEq Γ Γ''.
  Proof. intros [t [h h']] [t' [k k']]. destruct (pdef_unique k h'). exact (t'; (h, k')). Qed.

  Lemma sound_ce_sym {Γ Γ'} : SCtxEq Γ Γ' -> SCtxEq Γ' Γ.
  Proof. intros [t [h h']]. exact (t; (h', h)). Qed.

  Lemma sound_ce_one : SCtxEq rc_one rc_one.
  Proof. exact (sempty M; (pdef_pret _, pdef_pret _)). Qed.

  Lemma sound_ce_ext {Γ Γ' A A'}
    : SCtxEq Γ Γ' -> STyEq Γ A A' -> SCtxEq (rc_ext Γ A) (rc_ext Γ' A').
  Proof.
    intros [t [h h']] k. destruct (ty_at h k) as [B [hA hA']].
    exact (sext t B; (pdef_ctx_ext h hA, pdef_ctx_ext h' hA')).
  Qed.

  Lemma sound_te_trans {Γ A A' A''} : STyEq Γ A A' -> STyEq Γ A' A'' -> STyEq Γ A A''.
  Proof.
    intros [t [h [B [hA hA']]]] k. destruct (ty_at h k) as [B' [k1 k2]].
    destruct (pdef_unique k1 hA'). exact (t; (h, (_; (hA, k2)))).
  Qed.

  Lemma sound_te_sym {Γ A A'} : STyEq Γ A A' -> STyEq Γ A' A.
  Proof. intros [t [h [B [hA hA']]]]. exact (t; (h, (B; (hA', hA)))). Qed.

  Lemma sound_te_pres {Γ Γ' A A'} : SCtxEq Γ Γ' -> STyEq Γ A A' -> STyEq Γ' A A'.
  Proof. intros [t [h h']] k. exact (t; (h', ty_at h k)). Qed.

  Lemma sound_te_sub {Γ Δ A A' γ γ'}
    : STyEq Γ A A' -> SSubEq Δ γ γ' Γ -> STyEq Δ (rt_sub A γ) (rt_sub A' γ').
  Proof.
    intros k [t [u [[h hu] [f [hf hf']]]]]. destruct (ty_at hu k) as [B [hA hA']].
    exact (t; (h, (_; (pdef_ty_sub A γ hf hA, pdef_ty_sub A' γ' hf' hA')))).
  Qed.

  Lemma sound_te_comp {Γ Δ Θ A γ δ} : STyEq Γ A A -> SSubEq Δ γ γ Γ -> SSubEq Θ δ δ Δ ->
    STyEq Θ (rt_sub A (rs_comp γ δ)) (rt_sub (rt_sub A γ) δ).
  Proof.
    intros k [s [u [[hs hu] [f [hf _]]]]] [t [s' [[ht hs'] [g [hg _]]]]].
    destruct (pdef_unique hs' hs). destruct (ty_at hu k) as [B [hA _]].
    refine (t; (ht, (_; (_, pdef_ty_sub _ δ hg (pdef_ty_sub A γ hf hA))))).
    exact (pdef_path (pdef_ty_sub A _ (pdef_sub_comp γ δ hg hf) hA) (ty_subst_comp Ty g f B)).
  Qed.

  Lemma sound_te_id {Γ A} : STyEq Γ A A -> STyEq Γ (rt_sub A (rs_id Γ)) A.
  Proof.
    intros [t [h [B [hA _]]]]. refine (t; (h, (B; (_, hA)))).
    exact (pdef_path (pdef_ty_sub A (rs_id Γ) (pdef_pret (t; cat_id (sobj t))) hA)
      (ty_subst_id Ty B)).
  Qed.

  Lemma sound_te_base : STyEq rc_one rt_base rt_base.
  Proof. exact sty_eq_base. Qed.

End Sound.
