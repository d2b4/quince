(** The comparison test for improper integrals over [[a, ∞)]. For a
    non-negative [g], the integral over [[a, b]] grows with [b] and is
    below the improper integral. Under [ExcludedMiddle], a function [f]
    integrable on every [[a, b]] with [0 ≤ f ≤ g] on [[a, ∞)], where
    [g] has an improper integral [L], has an improper integral: the
    least upper bound of its integrals over the [[a, b]], which is at
    most [L]. The comparison function serves only to bound those
    integrals, so a non-negative [f] whose integrals are merely bounded
    has an improper integral as well ([improper_from_bounded]), and the
    comparison test is its corollary.

    Original; the monotone-convergence argument of the textbook,
    through Reals/Completeness and Analysis/IntervalCover's
    [lub_approx]; nothing is copied.

    Contents:
    1. Non-negative functions
    2. Comparison

    Layer: Analysis.
    Dependencies: Reals Axioms, Derived, Ring, Order, Inequalities, Dist,
    MinMax, Completeness; Analysis Sequences, IntervalCover,
    DarbouxSums, Integral,
    IntegralLinear, IntegralAdditive, Improper; Hierarchy Operations
    and Notations; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Dist MinMax Completeness.
From Quince.Analysis Require Import Sequences IntervalCover DarbouxSums Integral IntegralLinear.
From Quince.Analysis Require Import IntegralAdditive.
From Quince.Analysis Require Import Improper.
Local Open Scope hierarchy_scope.

(** * 1. Non-negative functions *)

Lemma RiemannInt_grows (g : R -> R) (a b b' : R) (hg : forall y, b ≤ y -> y ≤ b' -> 0 ≤ g y)
  (bb' : b ≤ b') (pr : Riemann_integrable g a b) (pr' : Riemann_integrable g a b')
  : RiemannInt g a b pr ≤ RiemannInt g a b' pr'.
Proof.
  pose proof (Riemann_integrable_sub_r g a b' b (integrable_le g a b pr) bb' pr') as p2.
  rewrite <- (RiemannInt_Chasles g a b b' pr p2 pr').
  pose proof (fst (RiemannInt_is_integral g b b' p2) _ (lower_sum_one g b b' 0 bb' hg)) as h.
  refine (Rle_rewrite_l (Rplus_0_r _) (Rplus_le_compat_l _ _ _ (Rle_rewrite_l _ h))).
  ring_paths.
Qed.

Lemma Rle_of_lt_plus (x y : R) : (forall eps, 0 < eps -> x < y + eps) -> x ≤ y.
Proof.
  intro h. destruct (Rle_lt_dec x y) as [p | p]; [exact p |].
  refine (Empty_rec (Rlt_irrefl x (Rlt_rewrite_r _ (h _ (Rlt_minus_pos _ _ p))))). ring_paths.
Qed.

Lemma integral_le_improper (g : R -> R) (a L b : R) (hg : forall y, a ≤ y -> 0 ≤ g y)
  (h : is_improper_from g a L) (pr : Riemann_integrable g a b)
  : RiemannInt g a b pr ≤ L.
Proof.
  destruct h as [pg hL]. pose proof (integrable_le g a b pr) as ab.
  apply Rle_of_lt_plus. intros eps he.
  refine (Trunc_rec _ (hL eps he)). intros [B hB].
  set (b' := Rmax b B). pose proof (Rmax_l b B) as bb'.
  pose proof (pg b' (Rle_trans _ _ _ ab bb')) as pr'.
  refine (Rle_lt_trans _ _ _ (RiemannInt_grows g a b b' (fun y h1 _ => hg y (Rle_trans _ _ _ ab h1))
                                bb' pr pr') _).
  exact (snd (Rdist_lt_bounds _ _ _ (hB b' pr' (Rmax_r b B)))).
Qed.

(** * 2. Comparison *)

Section Comparison.

  Context `{ExcludedMiddle}.

  Definition integrals_from (f : R -> R) (a y : R) : HProp
    := Build_HProp (merely {b : R & {pr : Riemann_integrable f a b & RiemannInt f a b pr = y}}).

  Theorem improper_from_bounded (f : R -> R) (a : R) (hf0 : forall y, a ≤ y -> 0 ≤ f y)
    (pf : forall b, a ≤ b -> Riemann_integrable f a b)
    (hL : merely {L : R & forall b (pr : Riemann_integrable f a b), RiemannInt f a b pr ≤ L})
    : {l : R & is_improper_from f a l}.
  Proof.
    set (E := integrals_from f a).
    assert (hb : bound E).
    { refine (Trunc_functor (-1) _ hL). intros [L h]. exists L. intros y hy.
      refine (Trunc_rec _ hy). intros [b [pr p]]. destruct p. exact (h b pr). }
    destruct (completeness E hb (tr (_; tr (a; (pf a (Rle_refl a); idpath))))) as [l [ub least]].
    exists l. refine (pf, fun eps he => _).
    refine (Trunc_rec _ (lub_approx E l eps (ub, least) he)). intros [y [hy ly]].
    refine (Trunc_functor (-1) _ hy). intros [b0 [pr0 p]]. destruct p.
    exists b0. intros b pr hb0. pose proof (integrable_le f a b pr) as ab.
    apply Rdist_lt_of_bounds.
    - refine (Rlt_le_trans _ _ _ ly (RiemannInt_grows f a b0 b _ hb0 pr0 pr)).
      intros y h1 _. exact (hf0 y (Rle_trans _ _ _ (integrable_le f a b0 pr0) h1)).
    - exact (Rle_lt_trans _ _ _ (ub _ (tr (b; (pr; idpath)))) (Rlt_plus_pos _ _ he)).
  Qed.

  Theorem improper_from_comparison (f g : R -> R) (a L : R)
    (hf0 : forall y, a ≤ y -> 0 ≤ f y) (hfg : forall y, a ≤ y -> f y ≤ g y)
    (pf : forall b, a ≤ b -> Riemann_integrable f a b) (hg : is_improper_from g a L)
    : {l : R & is_improper_from f a l}.
  Proof.
    refine (improper_from_bounded f a hf0 pf (tr (L; fun b pr => _))).
    pose proof (integrable_le f a b pr) as ab.
    refine (Rle_trans _ _ _ (RiemannInt_le f g a b pr (fst hg b ab) (fun y h1 _ => hfg y h1)) _).
    exact (integral_le_improper g a L b (fun y h => Rle_trans _ _ _ (hf0 y h) (hfg y h)) hg _).
  Qed.

  Lemma improper_from_comparison_le (f g : R -> R) (a L : R)
    (hf0 : forall y, a ≤ y -> 0 ≤ f y) (hfg : forall y, a ≤ y -> f y ≤ g y)
    (pf : forall b, a ≤ b -> Riemann_integrable f a b) (hg : is_improper_from g a L)
    : (improper_from_comparison f g a L hf0 hfg pf hg).1 ≤ L.
  Proof. exact (improper_from_le f g a _ L hfg (improper_from_comparison f g a L hf0 hfg pf hg).2 hg). Qed.

End Comparison.

Example integrals_from_unfold (f : R -> R) (a y : R)
  : integrals_from f a y
    = Build_HProp (merely {b : R & {pr : Riemann_integrable f a b & RiemannInt f a b pr = y}})
  := idpath.
