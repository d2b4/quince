(** The deterministic bounds of one step of stochastic gradient
    descent. Two recursions on real sequences:
    [d (t+1) ≤ d t - c a t + e] with [d ≥ 0] gives
    [c Σ_{t < T} a t ≤ d 0 + T e], and [d (t+1) ≤ q d t + e] with
    [0 ≤ q < 1] gives [d t ≤ q^t d 0 + e / (1 - q)]. The squared distance
    after the step [x - γ (u + v)], where [u] is the noise and [v = g x]
    the gradient, expands into a part in [v] and a part in [u]; at a
    minimiser of an [L]-smooth function [|g x|² ≤ 2L (f x - f xs)], so the
    part in [v] is at most [- γ (f x - f xs)] for a convex function when
    [2γL ≤ 1], and the distance with it at most [(1 - γμ) |x - xs|²] for
    a [μ]-strongly convex one when [γL ≤ 1].

    Original. Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, state
    [|g x|² ≤ 2L (f x - inf f)] as Lemma 2.28, (11), p. 13. The one-step
    bounds are steps of their proofs of Theorems 5.3 (p. 26) and 5.8
    (p. 29), stated there as no result of their own: those proofs bound
    the noise of a sum of [L_max]-smooth functions through the variance
    transfer Lemma 4.20 (p. 25), with steps up to [1/(4 L_max)] and
    below [1/(2 L_max)]; here the noise [u] is a separate term and the
    steps satisfy [2γL ≤ 1] and [γL ≤ 1]. The recursions are not there.

    Contents:
    1. Two recursions on real sequences
    2. The squared distance after one step

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import HPropLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Optimization Require Import ConvexVec Smooth GradientDescent GradientDescentLinear.

Local Open Scope hierarchy_scope.

(** * 1. Two recursions on real sequences *)

(** If [d (t+1) ≤ d t - c a t + e] and [d ≥ 0], then
    [c Σ_{t < T} a t ≤ d 0 + T e]. *)
Lemma recursion_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (d a : nat -> R) (c e : R) (h : forall t, d (S t) ≤ d t - c * a t + e)
  (hd : forall t, 0 ≤ d t) (T : nat)
  : c * sum_range a T ≤ d O + INR T * e.
Proof.
  assert (k : forall T, c * sum_range a T ≤ d O - d T + INR T * e).
  { intro T'. induction T' as [| T' IH].
    - cbn [sum_range fold_range INR].
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_refl 0))); cring_paths.
    - change (sum_range a (S T')) with (sum_range a T' + a T').
      change (INR (S T')) with (1 + INR T').
      pose proof (h T') as hT.
      assert (e1 : c * (sum_range a T' + a T') = c * sum_range a T' + c * a T') by cring_paths.
      assert (e2 : (1 + INR T') * e = e + INR T' * e) by cring_paths.
      rewrite e1, e2. linarith. }
  pose proof (k T) as kT. pose proof (hd T) as dT. linarith.
Qed.

(** If [d (t+1) ≤ q d t + e] with [0 ≤ q < 1] and [0 ≤ e], then
    [d t ≤ q^t d 0 + e / (1 - q)]. *)
Lemma recursion_linear `{lem : ExcludedMiddle} `{ua : Univalence}
    (d : nat -> R) (q e : R) (hq : 0 ≤ q) (hq1 : q < 1) (he : 0 ≤ e)
  (h : forall t, d (S t) ≤ q * d t + e) (t : nat)
  : d t ≤ pow q t * d O + e / (1 - q).
Proof.
  assert (hp : 0 < 1 - q) by linarith.
  assert (hz : 0 ≤ e / (1 - q))
    by exact (Rmult_le_pos _ _ he (Rlt_le_incl _ _ (Rinv_pos _ hp))).
  induction t as [| t IH].
  - rewrite pow_0. linarith.
  - pose proof (Rmult_le_compat_l _ _ _ hq IH) as h2.
    assert (ex : q * (pow q t * d O + e / (1 - q)) + e = pow q (S t) * d O + e / (1 - q)).
    { rewrite pow_S. cfield_paths. repeat split; positivity. }
    pose proof (h t) as h1. rewrite <- ex. linarith.
Qed.

Section StochasticStep.

  (** * 2. The squared distance after one step *)

  Lemma sgd_dist_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (gam : R) (x xs u v : fvec (R := R) n)
    : dot (x - scalar gam (u + v) - xs) (x - scalar gam (u + v) - xs)
      = dot (x - xs) (x - xs)
        + (gam * gam * dot v v - (gam + gam) * dot v (x - xs))
        + (gam * gam * dot u u + (gam * gam + gam * gam) * dot u v
           - (gam + gam) * dot u (x - xs)).
  Proof.
    assert (e : x - scalar gam (u + v) - xs = scalar 1 (x - xs) + scalar (- gam) (u + v)).
    { apply path_forall; intro i.
      change (x i + - (gam * (u i + v i)) + - xs i = 1 * (x i + - xs i) + - gam * (u i + v i)).
      cring_paths. }
    rewrite e, dot_combination_self.
    rewrite (dot_plus_r (x - xs) u v), (dot_plus_l u v (u + v)), (dot_plus_r u u v),
      (dot_plus_r v u v), (dot_comm (x - xs) u), (dot_comm (x - xs) v), (dot_comm v u).
    cring_paths.
  Qed.

  (** At a minimiser of an [L]-smooth function, [|g x|² ≤ 2L (f x - f xs)]. *)
  Lemma grad_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (xs : fvec n) (hmin : forall y, f xs ≤ f y)
    (x : fvec n)
    : dot (g x) (g x) ≤ (L + L) * (f x - f xs).
  Proof.
    pose proof (Rle_trans _ _ _ (hmin (gd_step L g x)) (gd_decrease L hL f g hf x)) as h.
    pose proof (Rmult_le_compat_l (L + L) _ _ (ltac:(linarith) : 0 ≤ L + L)
                  (ltac:(linarith) : / L / 2 * dot (g x) (g x) ≤ f x - f xs)) as h2.
    refine (Rle_rewrite_l _ h2).
    cfield_paths. repeat split; positivity.
  Qed.

  (** The bound inside the expectation for a smooth convex function:
      [|x - xs|² + γ² |g x|² - 2γ ⟨g x, x - xs⟩ ≤ |x - xs|² - γ (f x - f xs)]
      when [2γL ≤ 1]. *)
  Lemma sgd_inner_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hc : IsSupportedOnVec ⊤ f g)
    (xs : fvec n) (hmin : forall y, f xs ≤ f y) (gam : R) (hg0 : 0 ≤ gam)
    (hgL : gam * (L + L) ≤ 1) (x : fvec n)
    : dot (x - xs) (x - xs) + (gam * gam * dot (g x) (g x) - (gam + gam) * dot (g x) (x - xs))
      ≤ dot (x - xs) (x - xs) + - gam * f x + gam * f xs.
  Proof.
    pose proof (hc x xs tt tt) as h1. rewrite dot_swap_sub in h1.
    pose proof (grad_sq_le L hL f g hf xs hmin x) as h2.
    pose proof (hmin x) as h3.
    set (a := dot (g x) (x - xs)) in *. set (b := dot (g x) (g x)) in *.
    set (d := dot (x - xs) (x - xs)).
    apply (le_of_sub_nonneg _).
    assert (e : d + - gam * f x + gam * f xs - (d + (gam * gam * b - (gam + gam) * a))
                = gam * (f x - f xs) * (1 - gam * (L + L))
                  + gam * gam * ((L + L) * (f x - f xs) - b) + (gam + gam) * (a - (f x - f xs)))
      by cring_paths.
    rewrite e.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg0 (ltac:(linarith) : 0 ≤ f x - f xs))
                  (ltac:(linarith) : 0 ≤ 1 - gam * (L + L))) as p1.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg0 hg0)
                  (ltac:(linarith) : 0 ≤ (L + L) * (f x - f xs) - b)) as p2.
    pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ gam + gam)
                  (ltac:(linarith) : 0 ≤ a - (f x - f xs))) as p3.
    linarith.
  Qed.

  (** The bound inside the expectation for a smooth strongly convex
      function: [|x - xs|² + γ² |g x|² - 2γ ⟨g x, x - xs⟩ ≤ (1 - γμ) |x - xs|²]
      when [γL ≤ 1]. *)
  Lemma sgd_inner_strongly_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L mu : R) (hL : 0 < L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hs : IsStronglyConvexVec mu f g) (xs : fvec n) (hmin : forall y, f xs ≤ f y)
    (gam : R) (hg0 : 0 ≤ gam) (hgL : gam * L ≤ 1) (x : fvec n)
    : dot (x - xs) (x - xs) + (gam * gam * dot (g x) (g x) - (gam + gam) * dot (g x) (x - xs))
      ≤ (1 - gam * mu) * dot (x - xs) (x - xs).
  Proof.
    pose proof (hs x xs) as h1. rewrite dot_swap_sub, dot_self_swap_sub in h1.
    pose proof (grad_sq_le L hL f g hf xs hmin x) as h2.
    pose proof (hmin x) as h3.
    set (a := dot (g x) (x - xs)) in *. set (b := dot (g x) (g x)) in *.
    set (d := dot (x - xs) (x - xs)) in *.
    apply (le_of_sub_nonneg _).
    assert (e : (1 - gam * mu) * d - (d + (gam * gam * b - (gam + gam) * a))
                = (gam + gam) * (a - (f x - f xs) - mu / 2 * d)
                  + gam * gam * ((L + L) * (f x - f xs) - b)
                  + (gam + gam) * (f x - f xs) * (1 - gam * L))
      by (cfield_paths; repeat split; positivity).
    rewrite e.
    pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ gam + gam)
                  (ltac:(linarith) : 0 ≤ a - (f x - f xs) - mu / 2 * d)) as p1.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg0 hg0)
                  (ltac:(linarith) : 0 ≤ (L + L) * (f x - f xs) - b)) as p2.
    pose proof (Rmult_le_pos _ _
                  (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ gam + gam)
                     (ltac:(linarith) : 0 ≤ f x - f xs))
                  (ltac:(linarith) : 0 ≤ 1 - gam * L)) as p3.
    linarith.
  Qed.

End StochasticStep.
