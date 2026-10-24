(** The syntax of a binding signature as a skew-monoid. Every functor
    from scopes to sets has a pointwise left Kan extension along [Fin]
    (by [LanSets]), so functors from scopes to sets form a
    skew-monoidal precategory with unit [Fin] and the substitution
    tensor: [(F ⊗ G) n] is the set of triples [(m, σ, t)] with
    [σ : Fin m -> G n] and [t : F m], modulo renaming [m]. The terms of
    a signature are a skew-monoid in it, the one of their relative
    monad: the unit sends a variable to itself, and the multiplication
    sends the class of [(m, σ, t)] to the substitution [t[σ]]. The
    relative monad of this skew-monoid is the syntax relative monad
    again.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    3.4 (page 16) applied to their Example 2.4 (page 5), the
    well-scoped λ-terms, here for any signature.

    Contents:
    1. Scope-indexed sets are skew-monoidal
    2. The syntax skew-monoid

    Layer: TypeTheory.
    Dependencies: Binding, Substitution, SyntaxMonad; Categories
    Category, Functor, NaturalTransformation, FunctorCategory,
    RelativeMonad, SkewMonoidal, SkewMonoid, LanSets, PointwiseLan,
    PointwiseLanSets, LanSkewMonoidal, RelativeSkewMonoid,
    RelativeSkewRoundTrip; HoTT Basics, Types,
    Colimits.Quotient, Spaces.Nat.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  RelativeMonad SkewMonoidal SkewMonoid LanSets PointwiseLan PointwiseLanSets LanSkewMonoidal
  RelativeSkewMonoid RelativeSkewRoundTrip.
From Quince.TypeTheory Require Import Binding Substitution SyntaxMonad.

(** * 1. Scope-indexed sets are skew-monoidal *)

Section Scoped.

  Context `{Funext}.

  Definition scope_lan (F : Functor scope_precategory hset_precategory)
    : PointwiseLan fin_functor F
    := lan_sets_pointwise fin_functor F.

  (** Functors from scopes to sets, with unit [Fin] and the
      substitution tensor. *)
  Definition scope_skewmonoidal : SkewMonoidal (functor_precategory scope_precategory hset_precategory)
    := lan_skewmonoidal fin_functor scope_lan.

  Example scope_skewmonoidal_unit : sk_unit scope_skewmonoidal = fin_functor := idpath.

  Example scope_skewmonoidal_tensor (F G : Functor scope_precategory hset_precategory) (n : nat)
    : sk_tensor scope_skewmonoidal F G n = lan_ob fin_functor F (G n) := idpath.

End Scoped.

(** * 2. The syntax skew-monoid *)

Section SyntaxSkew.

  Context `{Funext} (Sg : BindingSig) `{IsHSet (sig_op Sg)}.

  Definition syntax_skewmonoid : SkewMonoid scope_skewmonoidal
    := relmonad_skewmonoid fin_functor scope_lan (syntax_relmonad Sg).

  Example syntax_skewmonoid_unit (n : nat) (x : Fin n)
    : (skm_unit syntax_skewmonoid : NatTrans _ _) n x = tvar x := idpath.

  (** The multiplication substitutes. *)
  Example syntax_skewmonoid_mult (m n : nat) (σ : Fin m -> Tm Sg n) (t : Tm Sg m)
    : (skm_mult syntax_skewmonoid : NatTrans _ _) n (lan_class fin_functor (relmonad_functor (syntax_relmonad Sg)) m σ t) = subst t σ := idpath.

  (** The relative monad of the syntax skew-monoid is the syntax
      relative monad. *)
  Theorem syntax_skewmonoid_relmonad
    : skewmonoid_relmonad fin_functor scope_lan syntax_skewmonoid = syntax_relmonad Sg.
  Proof. exact (relmonad_skewmonoid_relmonad fin_functor scope_lan (syntax_relmonad Sg)). Qed.

End SyntaxSkew.

(** In the λ-calculus, the multiplication sends the class of
    [(1, z ↦ λx. x, z z)] to [(λx. x) (λx. x)]. *)
Example syntax_skewmonoid_lam `{Funext}
  : lam_tree ((skm_mult (syntax_skewmonoid lam_sig) : NatTrans _ _) 0%nat
                (lan_class fin_functor (relmonad_functor (syntax_relmonad lam_sig)) 1%nat (fun _ => lam_abs (tvar var0))
                   (lam_app (tvar var0) (tvar var0))))
    = lt_app (lt_abs (lt_var 0)) (lt_abs (lt_var 0))
  := idpath.
