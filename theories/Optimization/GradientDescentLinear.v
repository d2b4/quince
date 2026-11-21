(** Strong convexity and the Polyak-Łojasiewicz inequality on [R]ⁿ, the
    hypotheses of the linear rates of gradient descent. A function is
    [μ]-strongly convex with gradient [g] when
    [f x + ⟨g x, y - x⟩ + μ/2 |y - x|² ≤ f y], and satisfies the
    Polyak-Łojasiewicz inequality at the level [f⋆] when
    [μ (f x - f⋆) ≤ |g x|² / 2]. Strong convexity gives the PL inequality
    at the value of every point, by Young's inequality. The rates
    themselves are in Optimization/GradientDescentLinearStep, for every
    step [0 ≤ γ ≤ 1/L], and GradientDescentLinearInv, at the step [1/L].

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Lemma 2.18
    (p. 10), for the statement. Lemma 2.18 gives PL at [inf f];
    [pl_of_strongly_convex] gives it at the value [f xs] of every
    point, which follows, since [inf f ≤ f xs].

    Contents:
    1. Strong convexity and the PL inequality
    2. Examples

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Orders.
From Quince.Hierarchy Require Import HPropLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import FrechetDerivative.
From Quince.Optimization Require Import Smooth.

Local Open Scope hierarchy_scope.

(** * 1. Strong convexity and the PL inequality *)

Definition IsStronglyConvexVec `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (mu : R) (f : fvec (R := R) n -> R)
  (g : fvec n -> fvec n) : Type
  := forall x y, f x + dot (g x) (y - x) + mu / 2 * dot (y - x) (y - x) ≤ f y.

Example isstronglyconvexvec_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (mu : R) (f : fvec (R := R) n -> R)
  (g : fvec n -> fvec n)
  : IsStronglyConvexVec mu f g
    = forall x y, f x + dot (g x) (y - x) + mu / 2 * dot (y - x) (y - x) ≤ f y
  := idpath.

Definition IsPLVec `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (mu : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  (fs : R) : Type
  := forall x, mu * (f x - fs) ≤ dot (g x) (g x) / 2.

Example isplvec_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (mu : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  (fs : R)
  : IsPLVec mu f g fs = forall x, mu * (f x - fs) ≤ dot (g x) (g x) / 2
  := idpath.

Section GradientDescentLinear.

  Lemma dot_swap_sub `{ua : Univalence} {n : nat} (u x xs : fvec (R := R) n)
    : dot u (xs - x) = - dot u (x - xs).
  Proof. rewrite !dot_plus_r, !dot_neg_r. cring_paths. Qed.

  Lemma dot_self_swap_sub `{ua : Univalence} {n : nat} (x xs : fvec (R := R) n)
    : dot (xs - x) (xs - x) = dot (x - xs) (x - xs).
  Proof.
    rewrite !dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, (dot_comm x xs). cring_paths.
  Qed.

  (** Strong convexity gives the PL inequality at [f xs] for every
      [xs]: [f x - f xs ≤ ⟨g x, x - xs⟩ - μ/2 |x - xs|² ≤ |g x|² / 2μ]. *)
  Theorem pl_of_strongly_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (mu : R) (hmu : 0 < mu) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hs : IsStronglyConvexVec mu f g) (xs : fvec n)
    : IsPLVec mu f g (f xs).
  Proof.
    intro x. pose proof (hs x xs) as h.
    pose proof (dot_young mu (g x) (x - xs)) as y.
    rewrite dot_swap_sub, dot_self_swap_sub in h.
    set (a := dot (g x) (x - xs)) in *. set (b := dot (x - xs) (x - xs)) in *.
    set (c := dot (g x) (g x)) in *.
    assert (h1 : f x - f xs ≤ a - mu / 2 * b) by linarith.
    pose proof (Rmult_le_compat_l (mu + mu) _ _ (ltac:(linarith) : 0 ≤ mu + mu) h1) as h2.
    assert (e : (mu + mu) * (a - mu / 2 * b) = (mu + mu) * a - mu * mu * b)
      by (cfield_paths; repeat split; positivity).
    rewrite e in h2.
    assert (h3 : (mu + mu) * (f x - f xs) ≤ c) by linarith.
    apply (Rmult_le_reg_r _ _ (mu + mu)). { linarith. }
    assert (e4 : c / 2 * (mu + mu) = mu * c) by (cfield_paths; repeat split; positivity).
    assert (e5 : mu * (f x - f xs) * (mu + mu) = mu * ((mu + mu) * (f x - f xs)))
      by cring_paths.
    rewrite e4, e5. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hmu) h3).
  Qed.

End GradientDescentLinear.

(** * 2. Examples *)

(** Every function satisfies the PL inequality with [μ = 0]. *)
Example isplvec_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (fs : R)
  : IsPLVec 0 f g fs.
Proof.
  intro x. pose proof (dot_self_nonneg (g x)) as h.
  refine (Rle_rewrite_l (ltac:(cring_paths) : 0 = 0 * (f x - fs)) _).
  exact (Rmult_le_pos _ _ h (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))).
Qed.
