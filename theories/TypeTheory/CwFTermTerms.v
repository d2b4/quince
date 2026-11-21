(** The terms of the term model of the calculus of categories with
    families. Terms of a class of types [A] in a class of contexts [X]
    are the derivable terms [Γ ⊢ a : B], for members [Γ] of [X] and [B]
    of [A], up to derivable equality; by the preservation rules any
    members serve. Substituting [γ] in a class of terms gives the class
    of [a[γ]]; its type, [A[s]], is a class, so the substituted class is
    chosen as the unique class with a member [a[γ]] for members [γ] and
    [a], rather than by elimination of the quotient. A transport of a
    class of terms along a path of types keeps its members. With these,
    terms form a functor on the category of elements of the presheaf of
    types, whose laws are the conversion rules [a[id] = a] and
    [a[γ ∘ δ] = a[γ][δ]].

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it. [ttm_functor_u] takes [u]
    explicitly, since no argument fixes it; [ttm_functor] is its
    instance at [false], as a notation.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 6 (page 34): the terms [Tm^T([Γ], [A])] of the
    term model [T].
    The calculus here is [CwFCalculus], whose rules for the identity,
    unit, Σ and Π types section 5.3.3 (page 43) adds to Theorem 6's,
    so its classes are those of the paper's [T^{Iext,N₁,Σ,Π,o}]
    (Theorem 10), with more contexts, types and terms than [T].

    Contents:
    1. Classes of terms
    2. Substitution
    3. The functor of terms

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwFCalculus CwFCalculusBoundary CwFTermClasses
  CwFTermCategory CwFTermTypes.

Section Terms.

  Context {u : Bool} `{Univalence}.

  (** * 1. Classes of terms *)

  Lemma tty_rel {X : TCtxU u} {A : TTy X} {B B' : RTy} (mA : PIn A B) (mA' : PIn A B')
    {Γ : RCtx} (m : CIn X Γ)
    : merely (TyEqU u Γ B B').
  Proof. exact (ty_rel_at m (pin_rel _ (ty_rel_sym X) (ty_rel_trans X) mA mA')). Qed.

  (** [Γ ⊢ a = a' : B] for some [Γ] in [X] and [B] in [A]. *)
  Definition TmRel (X : TCtxU u) (A : TTy X) (a a' : RTm) : Type
    := merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * TmEqU u Γ a a' B}}.

  Definition tm_rel_in {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} {a a' : RTm} (m : CIn X Γ)
    (mA : PIn A B) (e : TmEqU u Γ a a' B)
    : TmRel X A a a'
    := tr (Γ; (B; ((m, mA), e))).

  Lemma tm_rel_at {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} {a a' : RTm} (m : CIn X Γ)
    (mA : PIn A B) (r : merely (TmRel X A a a'))
    : merely (TmEqU u Γ a a' B).
  Proof.
    strip_truncations. destruct r as [Γ' [B' [[m' mA'] e]]].
    pose proof (cin_rel m' m) as c. pose proof (tty_rel mA' mA m') as f. strip_truncations.
    exact (tr (me_pres c f e)).
  Qed.

  Lemma tm_rel_sym (X : TCtxU u) (A : TTy X) (a a' : RTm) : TmRel X A a a' -> TmRel X A a' a.
  Proof.
    apply (Trunc_functor (-1)). intros [Γ [B [[m mA] e]]]. exact (Γ; (B; ((m, mA), me_sym e))).
  Qed.

  Lemma tm_rel_trans (X : TCtxU u) (A : TTy X) (a a' a'' : RTm)
    : TmRel X A a a' -> TmRel X A a' a'' -> TmRel X A a a''.
  Proof.
    intros r r'. pose proof r as r0. strip_truncations. destruct r0 as [Γ [B [[m mA] e]]].
    pose proof (tm_rel_at m mA (tr (tr r'))) as e'. strip_truncations.
    exact (tm_rel_in m mA (me_trans e e')).
  Qed.

  (** [Tm([Γ], [A])]: terms [Γ ⊢ a : A] up to derivable equality. *)
  Definition TTm (X : TCtxU u) (A : TTy X) : Type := PerQuot (TmRel X A).

  Lemma ttm_path {X : TCtxU u} {A : TTy X} {t t' : TTm X A} {a a' : RTm} (mt : PIn t a)
    (mt' : PIn t' a') {Γ : RCtx} {B : RTy} (m : CIn X Γ) (mA : PIn A B) (e : TmEqU u Γ a a' B)
    : t = t'.
  Proof. exact (pin_unique _ mt mt' (tr (tm_rel_in m mA e))). Qed.

  Definition tm_wf_at {X : TCtxU u} {A : TTy X} {t : TTm X A} {a : RTm} (mt : PIn t a) {Γ : RCtx}
    {B : RTy} (m : CIn X Γ) (mA : PIn A B)
    : merely (TmWfU u Γ a B)
    := tm_rel_at m mA mt.1.

  (** A transport along a path of types keeps the members. *)
  Lemma pin_ttm_transport {X : TCtxU u} {A A' : TTy X} (e : A = A') {t : TTm X A} {a : RTm}
    (mt : PIn t a)
    : PIn (transport (TTm X) e t) a.
  Proof. destruct e. exact mt. Qed.

  (** * 2. Substitution *)

  Lemma tm_sub_rel {X Y : TCtxU u} {s : TSub Y X} {A : TTy X} {t : TTm X A} {γ γ' : RSub}
    {a a' : RTm} (ms : PIn s γ) (ms' : PIn s γ') (mt : PIn t a) (mt' : PIn t a')
    : merely (TmRel Y (tty_sub A s) (rm_sub a γ) (rm_sub a' γ')).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA. strip_truncations.
    destruct w as [Δ [Γ [γ0 [[[n m] _] _]]]], wA as [B mA].
    pose proof (sub_rel_at n m (pin_rel _ (sub_rel_sym Y X) (sub_rel_trans Y X) ms ms')) as f.
    pose proof (tm_rel_at m mA (pin_rel _ (tm_rel_sym X A) (tm_rel_trans X A) mt mt')) as g.
    strip_truncations. exact (tr (tm_rel_in n (pin_tty_sub mA ms) (me_sub g f))).
  Qed.

  (** The class of [a[γ]], for members [γ] of [s] and [a] of [t]. *)
  Definition IsTmSub {X Y : TCtxU u} (s : TSub Y X) {A : TTy X} (t : TTm X A)
    (v : TTm Y (tty_sub A s))
    : Type
    := merely {γ : RSub & {a : RTm & PIn s γ * PIn t a * PIn v (rm_sub a γ)}}.

  Lemma tm_sub_unique {X Y : TCtxU u} (s : TSub Y X) {A : TTy X} (t : TTm X A)
    (v v' : TTm Y (tty_sub A s))
    : IsTmSub s t v -> IsTmSub s t v' -> v = v'.
  Proof.
    unfold IsTmSub. intros i i'. strip_truncations.
    destruct i as [γ [a [[ms mt] mu]]], i' as [γ' [a' [[ms' mt'] mu']]].
    exact (pin_unique _ mu mu' (tm_sub_rel ms ms' mt mt')).
  Qed.

  Lemma tm_sub_exists {X Y : TCtxU u} (s : TSub Y X) {A : TTy X} (t : TTm X A)
    : merely {v : TTm Y (tty_sub A s) & IsTmSub s t v}.
  Proof.
    pose proof (pin_exists _ s) as ws. pose proof (pin_exists _ t) as wt. strip_truncations.
    destruct ws as [γ ms], wt as [a mt].
    exact (tr (pcl (rm_sub a γ) (tm_sub_rel ms ms mt mt); tr (γ; (a; ((ms, mt), pin_pcl _ _))))).
  Qed.

  (** [t[s]]. *)
  Definition ttm_sub {X Y : TCtxU u} (s : TSub Y X) {A : TTy X} (t : TTm X A) : TTm Y (tty_sub A s)
    := (iota (IsTmSub s t) _ (tm_sub_exists s t, tm_sub_unique s t)).1.

  Lemma pin_ttm_sub {X Y : TCtxU u} {s : TSub Y X} {A : TTy X} {t : TTm X A} {γ : RSub} {a : RTm}
    (ms : PIn s γ) (mt : PIn t a)
    : PIn (ttm_sub s t) (rm_sub a γ).
  Proof.
    pose proof (iota (IsTmSub s t) _ (tm_sub_exists s t, tm_sub_unique s t)).2 as i.
    unfold IsTmSub in i. strip_truncations. destruct i as [γ' [a' [[ms' mt'] mu]]].
    exact (pin_pres _ (tm_rel_sym Y _) (tm_rel_trans Y _) mu (tm_sub_rel ms' ms mt' mt)).
  Qed.

  (** [q_o[id]], in [[1 · o]]. *)
  Example pin_ttm_sub_id {X : TCtxU u} {Γ : RCtx} (m : CIn X Γ) {A : TTy X} {t : TTm X A}
    {a : RTm} (mt : PIn t a)
    : PIn (ttm_sub (tsub_id X) t) (rm_sub a (rs_id Γ))
    := pin_ttm_sub (pin_tsub_id m) mt.

  (** Every term has a member, at members of its context and type. *)
  Lemma ttm_rep {X : TCtxU u} {A : TTy X} (t : TTm X A)
    : merely {Γ : RCtx & {B : RTy & {a : RTm & CIn X Γ * PIn A B * PIn t a * TmWfU u Γ a B}}}.
  Proof.
    pose proof (pin_exists _ t) as w. pose proof (tty_rep A) as wA. strip_truncations.
    destruct w as [a mt], wA as [Γ [B [[m mA] _]]].
    pose proof (tm_wf_at mt m mA) as e. strip_truncations.
    exact (tr (Γ; (B; (a; (((m, mA), mt), e))))).
  Qed.

  (** * 3. The functor of terms *)

  Definition ttm_fmor {x y : elements (tty_functor_u u)} (f : hom x y) : TTm x.1 x.2 -> TTm y.1 y.2
    := fun t => transport (TTm y.1) f.2 (ttm_sub f.1 t).

  Definition ttm_functor_u : Functor (elements (tty_functor_u u)) hset_precategory.
  Proof.
    srefine (Build_Functor (elements (tty_functor_u u)) hset_precategory
               (fun x => Build_HSet (TTm x.1 x.2)) (@ttm_fmor) _ _).
    - intros [X A]. apply path_forall. intro t. pose proof (ttm_rep t) as w. strip_truncations.
      destruct w as [Γ [B [a [[[m mA] mt] e]]]].
      exact (ttm_path (pin_ttm_transport _ (pin_ttm_sub (pin_tsub_id m) mt)) mt m mA (me_id e)).
    - intros [X A] [Y A'] [Z A''] [s e] [s' e']. apply path_forall. intro t. cbn in s, s', e, e'.
      pose proof (ttm_rep t) as w. pose proof (tsub_rep s) as ws. pose proof (tsub_rep s') as ws'.
      strip_truncations.
      destruct w as [Γ [B [a [[[m mA] mt] f]]]], ws as [Δ [Γ' [γ [[[n m'] ms] g]]]],
        ws' as [Θ [Δ' [δ [[[k n'] ms'] g']]]].
      pose proof (cin_rel m' m) as c. pose proof (cin_rel n' n) as c'. strip_truncations.
      unfold ttm_fmor. cbn.
      refine (ttm_path (pin_ttm_transport _ (pin_ttm_sub (pin_tsub_comp ms' ms) mt))
                (pin_ttm_transport _ (pin_ttm_sub ms' (pin_ttm_transport _ (pin_ttm_sub ms mt))))
                k (transport (fun A0 => PIn A0 _) e'
                     (pin_tty_sub (transport (fun A0 => PIn A0 _) e (pin_tty_sub mA ms)) ms'))
                (me_comp f (se_pres (sub_eq_dom g) c g) (se_pres (sub_eq_dom g') c' g'))).
  Defined. (* data: substitution in classes of terms *)

  Example ttm_functor_fmor {x y : elements (tty_functor_u u)} (f : hom x y) (t : TTm x.1 x.2)
    : fmor ttm_functor_u f t = transport (TTm y.1) f.2 (ttm_sub f.1 t)
    := idpath.

End Terms.

Arguments ttm_functor_u u {_}.
Notation ttm_functor := (ttm_functor_u false).

Example ttm_functor_fmor_true `{Univalence} {x y : elements (tty_functor_u true)} (f : hom x y)
  (t : TTm x.1 x.2)
  : fmor (ttm_functor_u true) f t = transport (TTm y.1) f.2 (ttm_sub f.1 t)
  := idpath.
