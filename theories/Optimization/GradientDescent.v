(** Gradient descent with step [1/L] on an [L]-smooth function of [R]ⁿ.
    The step is [x⁺ = x - (1/L) g x] for the gradient [g]. By the
    descent lemma (Optimization/Smooth) it decreases the objective by at
    least [|g x|² / 2L], so the iterates' values never increase. For a
    convex [f], supported by its gradient, one step gives
    [f x⁺ - f xs ≤ L/2 (|x - xs|² - |x⁺ - xs|²)] for every point [xs];
    summed by induction against the decrease, it gives the rate
    [f x_t - f xs ≤ L |x_0 - xs|² / 2t]. With no convexity the
    decreases telescope: [Σ_{t<T} |g x_t|² + 2L f x_T ≤ 2L f x_0]
    ([gd_grad_sum]), so the gradients are square-summable when [f] is
    bounded below.

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Theorem 3.4,
    pp. 14-15, for the rate: there any step [0 < γ ≤ 1/L] and [x*] a
    minimiser of [f], here step [1/L] and any point [xs]. Nesterov,
    *Lectures on Convex Optimization* (2018), Theorem 2.1.14, is
    cited for the same result and was not read: the book is closed.
    Every result takes [ExcludedMiddle].

    Contents:
    1. The step and its iterates
    2. Sufficient decrease
    3. The rate for smooth convex functions
    4. Examples

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Orders.
From Quince.Hierarchy Require Import HPropLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Convex.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import FrechetDerivative.
From Quince.Optimization Require Import ConvexVec Smooth.

Local Open Scope hierarchy_scope.

(** * 1. The step and its iterates *)

(** [x - (1/L) g x]. *)
Definition gd_step `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x : fvec n) : fvec n
  := x - scalar (/ L) (g x).

Fixpoint gd_iter `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x0 : fvec n) (k : nat)
  : fvec n
  := match k with
     | 0%nat => x0
     | S k => gd_step L g (gd_iter L g x0 k)
     end.

Example gd_iter_two `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x0 : fvec n)
  : gd_iter L g x0 2 = gd_step L g (gd_step L g x0)
  := idpath.

Section GradientDescent.

  Lemma gd_step_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x z : fvec n)
    : gd_step L g x - z = scalar 1 (x - z) + scalar (- / L) (g x).
  Proof.
    apply path_forall; intro i.
    change (x i + - (/ L * g x i) + - z i = 1 * (x i + - z i) + - / L * g x i). cring_paths.
  Qed.

  (** * 2. Sufficient decrease *)

  Theorem gd_decrease `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (x : fvec n)
    : f (gd_step L g x) ≤ f x - / L / 2 * dot (g x) (g x).
  Proof.
    pose proof (descent_lemma L (Rlt_le_incl _ _ hL) f g hf x (gd_step L g x)) as h.
    rewrite gd_step_sub, dot_combination_self, dot_plus_r, !dot_scalar_r in h.
    assert (ex : x - x = 0).
    { apply path_forall; intro i. change (x i + - x i = 0). cring_paths. }
    rewrite ex, !dot_zero_l, !dot_zero_r in h.
    refine (Rle_rewrite_r _ h). cfield_paths.
    repeat split; positivity.
  Qed.

  Corollary gd_iter_decrease `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (x0 : fvec n) (k : nat)
    : f (gd_iter L g x0 k.+1) ≤ f (gd_iter L g x0 k).
  Proof.
    pose proof (gd_decrease L hL f g hf (gd_iter L g x0 k)) as h.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ (Rinv_pos _ hL) Rlt_0_2))
                  (dot_self_nonneg (g (gd_iter L g x0 k)))) as q.
    cbn [gd_iter]. linarith.
  Qed.

  Corollary gd_iter_antitone `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (x0 : fvec n) (s t : nat)
    (hst : (s <= t)%nat)
    : f (gd_iter L g x0 t) ≤ f (gd_iter L g x0 s).
  Proof.
    induction hst as [| t _ IH].
    - apply Rle_refl.
    - exact (Rle_trans _ _ _ (gd_iter_decrease L hL f g hf x0 t) IH).
  Qed.

  (** The decreases telescope: [Σ_{t<T} |g x_t|² + 2L f x_T ≤ 2L f x_0]. *)
  Theorem gd_grad_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (x0 : fvec n) (T : nat)
    : sum_range (fun t => dot (g (gd_iter L g x0 t)) (g (gd_iter L g x0 t))) T
      + 2 * L * f (gd_iter L g x0 T) ≤ 2 * L * f x0.
  Proof.
    induction T as [| T IH].
    - change (0 + 2 * L * f x0 ≤ 2 * L * f x0). linarith.
    - set (G := fun t => dot (g (gd_iter L g x0 t)) (g (gd_iter L g x0 t))) in *.
      change (sum_range G T + G T + 2 * L * f (gd_iter L g x0 T.+1) ≤ 2 * L * f x0).
      pose proof (gd_decrease L hL f g hf (gd_iter L g x0 T)) as h.
      change (f (gd_iter L g x0 T.+1) ≤ f (gd_iter L g x0 T) - / L / 2 * G T) in h.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 hL))
                    h) as k.
      assert (e : 2 * L * (f (gd_iter L g x0 T) - / L / 2 * G T)
                  = 2 * L * f (gd_iter L g x0 T) - G T).
      { cfield_paths. repeat split; positivity. }
      rewrite e in k. linarith.
  Qed.

  (** * 3. The rate for smooth convex functions *)

  Theorem gd_step_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hc : IsSupportedOnVec ⊤ f g)
    (x xs : fvec n)
    : f (gd_step L g x) - f xs
      ≤ L / 2 * (dot (x - xs) (x - xs) - dot (gd_step L g x - xs) (gd_step L g x - xs)).
  Proof.
    pose proof (gd_decrease L hL f g hf x) as h1.
    pose proof (hc x xs tt tt) as h2.
    assert (e2 : dot (g x) (xs - x) = - dot (x - xs) (g x)).
    { rewrite dot_comm, !dot_plus_l, !dot_neg_l. cring_paths. }
    rewrite e2 in h2.
    rewrite gd_step_sub, dot_combination_self.
    assert (e : L / 2 * (dot (x - xs) (x - xs) - (1 * 1 * dot (x - xs) (x - xs)
                  + (1 * - / L + 1 * - / L) * dot (x - xs) (g x)
                  + - / L * - / L * dot (g x) (g x)))
                = dot (x - xs) (g x) - / L / 2 * dot (g x) (g x)).
    { cfield_paths. repeat split; positivity. }
    rewrite e. linarith.
  Qed.

  (** [t (f x_t - f xs) + L/2 |x_t - xs|²] never exceeds its value at
      [t = 0]. *)
  Theorem gd_potential `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hc : IsSupportedOnVec ⊤ f g)
    (x0 xs : fvec n) (t : nat)
    : INR t * (f (gd_iter L g x0 t) - f xs)
      + L / 2 * dot (gd_iter L g x0 t - xs) (gd_iter L g x0 t - xs)
      ≤ L / 2 * dot (x0 - xs) (x0 - xs).
  Proof.
    induction t as [| t IH].
    - refine (Rle_rewrite_l _ (Rle_refl _)). change (INR 0) with (0 : R). cbn [gd_iter].
      cring_paths.
    - pose proof (gd_step_convex L hL f g hf hc (gd_iter L g x0 t) xs) as h1.
      pose proof (Rmult_le_compat_l (INR t) _ _ (INR_nonneg t)
                    (Rplus_le_compat_r _ _ (- f xs) (gd_iter_decrease L hL f g hf x0 t))) as h2.
      change (gd_iter L g x0 t.+1) with (gd_step L g (gd_iter L g x0 t)) in *.
      change (INR t.+1) with (1 + INR t).
      set (a := f (gd_step L g (gd_iter L g x0 t)) - f xs) in *.
      set (D1 := dot (gd_step L g (gd_iter L g x0 t) - xs)
                     (gd_step L g (gd_iter L g x0 t) - xs)) in *.
      set (D := dot (gd_iter L g x0 t - xs) (gd_iter L g x0 t - xs)) in *.
      assert (e1 : L / 2 * (D - D1) = L / 2 * D - L / 2 * D1) by cring_paths.
      assert (e2 : (1 + INR t) * a = a + INR t * a) by cring_paths.
      rewrite e1 in h1. rewrite e2. linarith.
  Qed.

  (** The [O(1/t)] rate: after [t + 1] steps,
      [f x_{t+1} - f xs ≤ L |x_0 - xs|² / 2 (t + 1)]. *)
  Corollary gd_rate `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hc : IsSupportedOnVec ⊤ f g)
    (x0 xs : fvec n) (t : nat)
    : f (gd_iter L g x0 t.+1) - f xs ≤ L / 2 * dot (x0 - xs) (x0 - xs) / INR t.+1.
  Proof.
    pose proof (gd_potential L hL f g hf hc x0 xs t.+1) as h.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hL Rlt_0_2))
                  (dot_self_nonneg (gd_iter L g x0 t.+1 - xs))) as p.
    apply (Rmult_le_reg_r _ _ (INR t.+1) (INR_S_pos t)).
    assert (e : L / 2 * dot (x0 - xs) (x0 - xs) / INR t.+1 * INR t.+1
                = L / 2 * dot (x0 - xs) (x0 - xs)).
    { cfield_paths. repeat split; positivity. }
    rewrite e, Rmult_comm. linarith.
  Qed.

  (** The same for [f] convex on all of [R]ⁿ, which its gradients
      then support (Optimization/ConvexVec). *)
  Corollary gd_rate_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hconv : IsConvexOnVec ⊤ f)
    (x0 xs : fvec n) (t : nat)
    : f (gd_iter L g x0 t.+1) - f xs ≤ L / 2 * dot (x0 - xs) (x0 - xs) / INR t.+1.
  Proof.
    exact (gd_rate L hL f g hf
             (supported_of_convex_vec ⊤ (convex_top R) f hconv g (fun x _ => fst hf x)) x0 xs t).
  Qed.

End GradientDescent.

(** * 4. Examples *)

(** For [f x = L/2 |x|²], whose gradient is [L x], one step reaches
    the minimum. *)
Example gd_step_quadratic `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (hL : 0 < L) (x : fvec (R := R) n)
  : gd_step L (fun y => scalar L y) x = 0.
Proof.
  apply path_forall; intro i. change (x i + - (/ L * (L * x i)) = 0).
  cfield_paths. repeat split; positivity.
Qed.
