(** The interpretation of the term model's classes. In a category with
    families [M] with a unit type, extensional identity types, Π- and
    Σ-types and a closed base type, the soundness of [CwFSoundness]
    makes the partial interpretation of [CwFInterp] take one value at
    all the members of a class of the term model of [CwFTermModel]: a
    class of contexts goes to a telescope ([int_tctx]), a class of types
    to a type over it ([int_tty]), a class of substitutions to a
    morphism and a class of terms to a term (CwFTermInterpSub).
    Each is chosen by unique choice, since a member of a class is only
    merely given; telescopes, types, morphisms and terms of [M] are
    sets, so the value at a member is a proposition.
    The section takes a partial universe with codes [V] and a flag [u]
    of the calculus, with a value of [V] when [u] is [true] ([wu]), as
    [CwFSoundness] does; its names end in [_u], and the old names are
    notations at [false] and [pnone].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), the initiality of the term
    model with these type formers; this is the first step of its proof.
    The route through the partial interpretation and its soundness is
    Hofmann, "Syntax and semantics of dependent types" (1997), Theorem
    3.35, as the concept map cites it, not read (backlog 2026-10-28).

    Contents:
    1. Values in a set
    2. Contexts
    3. Types

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFCalculus, CwFTelescope, CwFInterp, CwFSound, CwFSoundness,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms;
    Hierarchy UniqueChoice; Categories Category, Functor; HoTT Basics,
    Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFSound CwFSoundness CwFTermClasses CwFTermCategory CwFTermTypes
  CwFTermTerms.

(** * 1. Values in a set *)

(** A path of pairs whose first components lie in a set moves the
    second component along any path of the first. *)
Lemma transport_sig_hset {X : Type} `{IsHSet X} {P : X -> Type} {x x' : X} {y : P x} {y' : P x'}
  (h : x = x') (w : (x; y) = (x'; y') :> sig P)
  : transport P h y = y'.
Proof. refine (_ @ pr2_path w). exact (ap (fun e => transport P e y) (path_ishprop _ _)). Qed.

Example transport_sig_hset_idpath : transport_sig_hset (P := fun _ : Bool => Bool) idpath
  (idpath (true; false)) = idpath
  := path_ishprop _ _.

(** Two pairs with one first component in a set have equal second
    components: [transport_sig_hset] at [idpath]. *)
Lemma path_pair_hset {X : Type} `{IsHSet X} {P : X -> Type} {x : X} {y y' : P x}
  (p : (x; y) = (x; y') :> sig P)
  : y = y'.
Proof. exact (transport_sig_hset idpath p). Qed.

Example path_pair_hset_nat : path_pair_hset (P := fun _ : Bool => Bool) (idpath (true; false)) = idpath
  := path_ishprop _ _.

Section Interp.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (u : Bool)
    (wu : u = true -> {U : UnivCodesStr N1 P S & PDef V U}).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iC := (int_ctx_u M N1 I P S ob V).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).

  (** * 2. Contexts *)

  (** [t] is the value at some member of [X]. *)
  Definition IsICtx (X : TCtxU u) (t : SCtx M) : Type := merely {Γ : RCtx & CIn X Γ * PDef (iC Γ) t}.

  (** Then it is the value at every member. *)
  Lemma ictx_at {X : TCtxU u} {Γ : RCtx} {t : SCtx M} (m : CIn X Γ) (i : IsICtx X t) : PDef (iC Γ) t.
  Proof.
    strip_truncations. destruct i as [Γ0 [m0 d0]].
    pose proof (cin_rel m0 m) as r. strip_truncations.
    destruct (sound_ctx_u M N1 I P S ob V u wu r) as [t' [d1 d2]].
    exact (transport (fun u => PDef (iC Γ) u) (pdef_unique d1 d0) d2).
  Qed.

  Lemma ictx_unique (X : TCtxU u) (t t' : SCtx M) : IsICtx X t -> IsICtx X t' -> t = t'.
  Proof.
    intros i i'. pose proof (fun Γ (m : CIn X Γ) => ictx_at m i') as a. strip_truncations.
    destruct i as [Γ [m d]]. exact (pdef_unique d (a Γ m)).
  Qed.

  Lemma ictx_exists (X : TCtxU u) : merely {t : SCtx M & IsICtx X t}.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as r. strip_truncations.
    destruct (sound_ctx_u M N1 I P S ob V u wu r) as [t [d _]].
    exact (tr (t; tr (Γ; (m, d)))).
  Qed.

  (** The telescope of a class of contexts. *)
  Definition int_tctx_u (X : TCtxU u) : SCtx M
    := (iota (IsICtx X) _ (ictx_exists X, ictx_unique X)).1.

  Lemma pdef_int_tctx_u {X : TCtxU u} {Γ : RCtx} (m : CIn X Γ) : PDef (iC Γ) (int_tctx_u X).
  Proof. exact (ictx_at m (iota (IsICtx X) _ (ictx_exists X, ictx_unique X)).2). Qed.

  (** The class of [1] is the empty telescope. *)
  Example int_tctx_one_u : int_tctx_u (tctx_one_u u) = sempty M
    := pdef_unique (pdef_int_tctx_u (cin_cl rc_one ce_one)) (pdef_pret (sempty M)).

  (** * 3. Types *)

  (** A sound equation of types at a member of [X] holds at its telescope. *)
  Lemma tyat_tctx {X : TCtxU u} {Γ : RCtx} {B B' : RTy} (m : CIn X Γ) (e : STyEq M N1 I P S ob V Γ B B')
    : TyAt M N1 I P S ob V (int_tctx_u X) B B'.
  Proof.
    destruct e as [t [d a]].
    exact (transport (fun u => TyAt M N1 I P S ob V u B B') (pdef_unique d (pdef_int_tctx_u m)) a).
  Qed.

  (** A value of a type moves along a path of telescopes. *)
  Lemma transport_pdef_ty_u {t t' : SCtx M} (p : t = t') {B : RTy} {x : Ty (sobj t)}
    (d : PDef (iT B t) x)
    : PDef (iT B t') (transport (fun u : SCtx M => Ty (sobj u)) p x).
  Proof. destruct p. exact d. Qed.

  (** [x] is the value at some member of [A]. *)
  Definition IsITy (X : TCtxU u) (A : TTy X) (x : Ty (sobj (int_tctx_u X))) : Type
    := merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * PDef (iT B (int_tctx_u X)) x}}.

  Lemma ity_at {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} {x : Ty (sobj (int_tctx_u X))}
    (m : CIn X Γ) (mA : PIn A B) (i : IsITy X A x)
    : PDef (iT B (int_tctx_u X)) x.
  Proof.
    strip_truncations. destruct i as [Γ0 [B0 [[m0 mA0] d0]]].
    pose proof (tty_rel mA0 mA m0) as r. strip_truncations.
    destruct (tyat_tctx m0 (sound_ty_u M N1 I P S ob V u wu r)) as [y [d1 d2]].
    exact (transport (fun z => PDef (iT B (int_tctx_u X)) z) (pdef_unique d1 d0) d2).
  Qed.

  Lemma ity_unique (X : TCtxU u) (A : TTy X) (x x' : Ty (sobj (int_tctx_u X)))
    : IsITy X A x -> IsITy X A x' -> x = x'.
  Proof.
    intros i i'. pose proof (fun Γ B (m : CIn X Γ) (mA : PIn A B) => ity_at m mA i') as a.
    strip_truncations. destruct i as [Γ [B [[m mA] d]]]. exact (pdef_unique d (a Γ B m mA)).
  Qed.

  Lemma ity_exists (X : TCtxU u) (A : TTy X) : merely {x : Ty (sobj (int_tctx_u X)) & IsITy X A x}.
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] e]]].
    destruct (tyat_tctx m (sound_ty_u M N1 I P S ob V u wu e)) as [x [d _]].
    exact (tr (x; tr (Γ; (B; ((m, mA), d))))).
  Qed.

  (** The type of a class of types. *)
  Definition int_tty_u {X : TCtxU u} (A : TTy X) : Ty (sobj (int_tctx_u X))
    := (iota (IsITy X A) _ (ity_exists X A, ity_unique X A)).1.

  Lemma pdef_int_tty_u {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} (m : CIn X Γ) (mA : PIn A B)
    : PDef (iT B (int_tctx_u X)) (int_tty_u A).
  Proof. exact (ity_at m mA (iota (IsITy X A) _ (ity_exists X A, ity_unique X A)).2). Qed.

  (** The class of [o] is the base type, at the telescope of [1]. *)
  Example int_tty_base_u
    : transport (fun t : SCtx M => Ty (sobj t)) int_tctx_one_u (int_tty_u (tty_base_u u)) = ob.
  Proof.
    pose proof (pdef_int_tty_u (cin_cl rc_one ce_one)
                  (pin_pcl rt_base (tr (tr (rc_one; (cin_one, te_base)))))) as d.
    exact (pdef_unique (transport_pdef_ty_u int_tctx_one_u d) (pdef_int_ty_base M N1 I P S ob V)).
  Qed.

End Interp.

(** The interpretation of the term model without a universe. *)
Notation int_tctx M N1 I P S ob := (int_tctx_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation pdef_int_tctx M N1 I P S ob
  := (pdef_int_tctx_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation int_tctx_one M N1 I P S ob
  := (int_tctx_one_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation int_tty M N1 I P S ob := (int_tty_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation pdef_int_tty M N1 I P S ob
  := (pdef_int_tty_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation int_tty_base M N1 I P S ob
  := (int_tty_base_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation transport_pdef_ty M N1 I P S ob := (transport_pdef_ty_u M N1 I P S ob pnone).
