(** The presheaf of types of the term model of the calculus of
    categories with families. Types in a class of contexts [X] are the
    derivable types [Γ ⊢ A], for a member [Γ] of [X], up to derivable
    equality; the relation asks for some member of [X], and by the
    preservation rules any member serves. Substitution [A[γ]] on
    representatives passes to the classes of types and of substitutions
    of [CwFTermCategory], and its functor laws are the conversion rules
    [A[id] = A] and [A[γ ∘ δ] = A[γ][δ]]. The base type [o] is a class
    of types in [[1]].

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it. [tty_base_u] and
    [tty_functor_u] take [u] explicitly, since no argument fixes it;
    [tty_base] and [tty_functor] are their instances at [false], as
    notations.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 6 (page 34): the types [Ty^T([Γ])] of the term
    model [T].
    The calculus here is [CwFCalculus], whose rules for the identity,
    unit, Σ and Π types section 5.3.3 (page 43) adds to Theorem 6's,
    so its classes are those of the paper's [T^{Iext,N₁,Σ,Π,o}]
    (Theorem 10), with more contexts, types and terms than [T].

    Contents:
    1. Classes of types
    2. Substitution
    3. The presheaf

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwFCalculus CwFCalculusBoundary CwFTermClasses
  CwFTermCategory.

Section Types.

  Context {u : Bool} `{Univalence}.

  (** * 1. Classes of types *)

  (** [Γ ⊢ A = A'] for some [Γ] in [X]. *)
  Definition TyRel (X : TCtxU u) (A A' : RTy) : Type
    := merely {Γ : RCtx & CIn X Γ * TyEqU u Γ A A'}.

  Lemma ty_rel_at {X : TCtxU u} {Γ : RCtx} {A A' : RTy} (m : CIn X Γ) (r : merely (TyRel X A A'))
    : merely (TyEqU u Γ A A').
  Proof.
    strip_truncations. destruct r as [Γ' [m' e]]. pose proof (cin_rel m' m) as c.
    strip_truncations. exact (tr (te_pres c e)).
  Qed.

  Lemma ty_rel_sym (X : TCtxU u) (A A' : RTy) : TyRel X A A' -> TyRel X A' A.
  Proof.
    apply (Trunc_functor (-1)). intros [Γ [m e]]. exact (Γ; (m, te_sym e)).
  Qed.

  Lemma ty_rel_trans (X : TCtxU u) (A A' A'' : RTy) : TyRel X A A' -> TyRel X A' A'' -> TyRel X A A''.
  Proof.
    intros r r'. pose proof r as r0. strip_truncations. destruct r0 as [Γ [m e]].
    pose proof (ty_rel_at m (tr (tr r'))) as e'. strip_truncations.
    exact (tr (Γ; (m, te_trans e e'))).
  Qed.

  (** [Ty [Γ]]: types [Γ ⊢ A] up to derivable equality. *)
  Definition TTy (X : TCtxU u) : Type := PerQuot (TyRel X).

  Lemma tty_path {X : TCtxU u} {A A' : TTy X} {B B' : RTy} (mA : PIn A B) (mA' : PIn A' B')
    {Γ : RCtx} (m : CIn X Γ) (e : TyEqU u Γ B B')
    : A = A'.
  Proof. exact (pin_unique _ mA mA' (tr (tr (Γ; (m, e))))). Qed.

  Lemma tty_rep {X : TCtxU u} (A : TTy X) : merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * TyWfU u Γ B}}.
  Proof.
    pose proof (pin_exists _ A) as w. strip_truncations. destruct w as [B mA].
    pose proof mA.1 as r. strip_truncations. destruct r as [Γ [m e]].
    exact (tr (Γ; (B; ((m, mA), e)))).
  Qed.

  Lemma ty_rel_sub {X Y : TCtxU u} (A A' : RTy) (γ γ' : RSub)
    : TyRel X A A' -> SubRel Y X γ γ' -> TyRel Y (rt_sub A γ) (rt_sub A' γ').
  Proof.
    intros r r'. pose proof r' as r0. strip_truncations. destruct r0 as [Δ [Γ [[m n] e]]].
    pose proof (ty_rel_at n (tr (tr r))) as e'. strip_truncations.
    exact (tr (Δ; (m, te_sub e' e))).
  Qed.

  (** * 2. Substitution *)

  (** [A[γ]]. *)
  Definition tty_sub {X Y : TCtxU u} : TTy X -> TSub Y X -> TTy Y
    := pq_map2 (TyRel X) (SubRel Y X) (TyRel Y) rt_sub ty_rel_sub.

  Lemma pin_tty_sub {X Y : TCtxU u} {A : TTy X} {s : TSub Y X} {B : RTy} {γ : RSub} (mA : PIn A B)
    (ms : PIn s γ)
    : PIn (tty_sub A s) (rt_sub B γ).
  Proof. exact (pin_pq_map2 _ _ _ _ _ mA ms). Qed.

  (** The base type [o], in [[1]]. *)
  Definition tty_base_u : TTy (tctx_one_u u) := pcl rt_base (tr (tr (rc_one; (cin_one, te_base)))).

  Example pin_tty_base_sub_id
    : PIn (tty_sub tty_base_u (tsub_id (tctx_one_u u))) (rt_sub rt_base (rs_id rc_one))
    := pin_tty_sub (pin_pcl _ _) pin_tsub_id_one.

  (** * 3. The presheaf *)

  Definition tty_functor_u : Functor (opposite (tctx_precategory_u u)) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite (tctx_precategory_u u)) hset_precategory
               (fun X => Build_HSet (TTy X)) (fun X Y s A => tty_sub A s) _ _).
    - intro X. apply path_forall. intro A. pose proof (tty_rep A) as w. strip_truncations.
      destruct w as [Γ [B [[m mA] e]]].
      exact (tty_path (pin_tty_sub mA (pin_tsub_id m)) mA m (te_id e)).
    - intros X Y Z s t. apply path_forall. intro A. pose proof (tty_rep A) as w.
      pose proof (tsub_rep s) as ws. pose proof (tsub_rep t) as wt. strip_truncations.
      destruct w as [Γ [B [[m mA] e]]], ws as [Δ [Γ' [γ [[[n m'] ms] f]]]],
        wt as [Θ [Δ' [δ [[[k n'] mt] g]]]].
      pose proof (cin_rel m' m) as c. pose proof (cin_rel n' n) as c'. strip_truncations.
      exact (tty_path (pin_tty_sub mA (pin_tsub_comp mt ms))
               (pin_tty_sub (pin_tty_sub mA ms) mt) k
               (te_comp e (se_pres (sub_eq_dom f) c f) (se_pres (sub_eq_dom g) c' g))).
  Defined. (* data: substitution in classes of types *)

  Example tty_functor_fmor {X Y : tctx_precategory_u u} (s : hom Y X) (A : TTy X)
    : fmor tty_functor_u (a := X) (b := Y) s A = tty_sub A s
    := idpath.

End Types.

Arguments tty_base_u u : clear implicits.
Notation tty_base := (tty_base_u false).
Arguments tty_functor_u u {_}.
Notation tty_functor := (tty_functor_u false).

(** At [true], the base type has the member [o]. *)
Example pin_tty_base_true : PIn (tty_base_u true) rt_base := pin_pcl _ _.
