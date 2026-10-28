(** The presheaf of types of the term model of the calculus of
    categories with families. Types in a class of contexts [X] are the
    derivable types [Γ ⊢ A], for a member [Γ] of [X], up to derivable
    equality; the relation asks for some member of [X], and by the
    preservation rules any member serves. Substitution [A[γ]] on
    representatives passes to the classes of types and of substitutions
    of [CwFTermCategory], and its functor laws are the conversion rules
    [A[id] = A] and [A[γ ∘ δ] = A[γ][δ]]. The base type [o] is a class
    of types in [[1]].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 6 (page 34): the types [Ty^T([Γ])] of the term
    model [T].

    Contents:
    1. Classes of types
    2. Substitution
    3. The presheaf

    Layer: TypeTheory.
    Dependencies: CwFCalculus, CwFCalculusBoundary, CwFTermClasses,
    CwFTermCategory;
    Categories Category, Functor; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwFCalculus CwFCalculusBoundary CwFTermClasses
  CwFTermCategory.

Section Types.

  Context `{Univalence}.

  (** * 1. Classes of types *)

  (** [Γ ⊢ A = A'] for some [Γ] in [X]. *)
  Definition TyRel (X : TCtx) (A A' : RTy) : Type
    := merely {Γ : RCtx & CIn X Γ * TyEq Γ A A'}.

  Lemma ty_rel_at {X : TCtx} {Γ : RCtx} {A A' : RTy} (m : CIn X Γ) (r : merely (TyRel X A A'))
    : merely (TyEq Γ A A').
  Proof.
    strip_truncations. destruct r as [Γ' [m' e]]. pose proof (cin_rel m' m) as c.
    strip_truncations. exact (tr (te_pres c e)).
  Qed.

  Lemma ty_rel_sym (X : TCtx) (A A' : RTy) : TyRel X A A' -> TyRel X A' A.
  Proof.
    apply (Trunc_functor (-1)). intros [Γ [m e]]. exact (Γ; (m, te_sym e)).
  Qed.

  Lemma ty_rel_trans (X : TCtx) (A A' A'' : RTy) : TyRel X A A' -> TyRel X A' A'' -> TyRel X A A''.
  Proof.
    intros r r'. pose proof r as r0. strip_truncations. destruct r0 as [Γ [m e]].
    pose proof (ty_rel_at m (tr (tr r'))) as e'. strip_truncations.
    exact (tr (Γ; (m, te_trans e e'))).
  Qed.

  (** [Ty [Γ]]: types [Γ ⊢ A] up to derivable equality. *)
  Definition TTy (X : TCtx) : Type := PerQuot (TyRel X).

  Lemma tty_path {X : TCtx} {A A' : TTy X} {B B' : RTy} (mA : PIn A B) (mA' : PIn A' B')
    {Γ : RCtx} (m : CIn X Γ) (e : TyEq Γ B B')
    : A = A'.
  Proof. exact (pin_unique _ mA mA' (tr (tr (Γ; (m, e))))). Qed.

  Lemma tty_rep {X : TCtx} (A : TTy X) : merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * TyWf Γ B}}.
  Proof.
    pose proof (pin_exists _ A) as w. strip_truncations. destruct w as [B mA].
    pose proof mA.1 as r. strip_truncations. destruct r as [Γ [m e]].
    exact (tr (Γ; (B; ((m, mA), e)))).
  Qed.

  Lemma ty_rel_sub {X Y : TCtx} (A A' : RTy) (γ γ' : RSub)
    : TyRel X A A' -> SubRel Y X γ γ' -> TyRel Y (rt_sub A γ) (rt_sub A' γ').
  Proof.
    intros r r'. pose proof r' as r0. strip_truncations. destruct r0 as [Δ [Γ [[m n] e]]].
    pose proof (ty_rel_at n (tr (tr r))) as e'. strip_truncations.
    exact (tr (Δ; (m, te_sub e' e))).
  Qed.

  (** * 2. Substitution *)

  (** [A[γ]]. *)
  Definition tty_sub {X Y : TCtx} : TTy X -> TSub Y X -> TTy Y
    := pq_map2 (TyRel X) (SubRel Y X) (TyRel Y) rt_sub ty_rel_sub.

  Lemma pin_tty_sub {X Y : TCtx} {A : TTy X} {s : TSub Y X} {B : RTy} {γ : RSub} (mA : PIn A B)
    (ms : PIn s γ)
    : PIn (tty_sub A s) (rt_sub B γ).
  Proof. exact (pin_pq_map2 _ _ _ _ _ mA ms). Qed.

  (** The base type [o], in [[1]]. *)
  Definition tty_base : TTy tctx_one := pcl rt_base (tr (tr (rc_one; (cin_one, te_base)))).

  Example pin_tty_base_sub_id : PIn (tty_sub tty_base (tsub_id tctx_one)) (rt_sub rt_base (rs_id rc_one))
    := pin_tty_sub (pin_pcl _ _) pin_tsub_id_one.

  (** * 3. The presheaf *)

  Definition tty_functor : Functor (opposite tctx_precategory) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite tctx_precategory) hset_precategory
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

  Example tty_functor_fmor {X Y : tctx_precategory} (s : hom Y X) (A : TTy X)
    : fmor tty_functor (a := X) (b := Y) s A = tty_sub A s
    := idpath.

End Types.
