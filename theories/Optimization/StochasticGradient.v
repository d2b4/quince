(** Stochastic gradient descent in expectation. On a probability space,
    random iterates [X t] in [R]ⁿ follow [X (t+1) = X t - γ G t] for
    random directions [G t]; the noise is [N t = G t - g (X t)], where
    [g] is the gradient of [f]. The noise is unbiased when it is
    orthogonal in expectation to the iterate and to its gradient,
    [E ⟨N t, X t - xs⟩ = 0] and [E ⟨N t, g (X t)⟩ = 0], which is what
    [E (G t | F t) = g (X t)] gives for an adapted iterate after the
    tower law; its variance is bounded when [E |N t|² ≤ σ²]. Then
    [E |X (t+1) - xs|² = E (|X t - xs|² + γ² |g (X t)|²
    - 2γ ⟨g (X t), X t - xs⟩) + γ² E |N t|²], and the deterministic bounds
    of [StochasticStep] inside the expectation give the rates: for [f] [L]-smooth and convex with
    minimiser [xs] and [γ ≤ 1/2L],
    [γ Σ_{t < T} (E f (X t) - f xs) ≤ E |X 0 - xs|² + T γ² σ²]; for [f]
    also [μ]-strongly convex and [γ ≤ 1/L],
    [E |X t - xs|² ≤ (1 - γμ)^t E |X 0 - xs|² + γ σ² / μ].

    Original. Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Theorems 5.3
    (p. 26) and 5.8 (pp. 28–29), give these rates for a sum of
    [L_max]-smooth convex functions sampled uniformly, with the gradient
    noise [σ_f*] at a minimiser in place of a bound on the variance,
    steps up to [1/(4 L_max)] and below [1/(2 L_max)], and Theorem 5.3
    for the weighted average of the iterates; they state no
    bounded-variance form. This file proves the bounded-variance
    analogues by the same expansion of the squared distance, with a
    constant step and the sum of the expected gaps in place of the
    average.

    Contents:
    1. The expected step
    2. The rate for smooth convex functions
    3. The rate for smooth strongly convex functions
    4. Examples

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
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
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Measure Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.Optimization Require Import ConvexVec Smooth GradientDescentLinear StochasticStep.

Local Open Scope hierarchy_scope.

(** * 1. The expected step *)

(** [N t = G t - g (X t)]. *)
Definition sgd_noise {Om : Type} {n : nat} (g : fvec (R := R) n -> fvec n)
  (X G : nat -> Om -> fvec n) (t : nat) (w : Om) : fvec n
  := G t w - g (X t w).

Example sgd_noise_at {Om : Type} {n : nat} (g : fvec (R := R) n -> fvec n)
  (X G : nat -> Om -> fvec n) (t : nat) (w : Om)
  : sgd_noise g X G t w = G t w - g (X t w)
  := idpath.

Section Expected.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {Om : Type} `{IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    {n : nat} (g : fvec (R := R) n -> fvec (R := R) n) (xs : fvec (R := R) n)
    (X G : nat -> Om -> fvec (R := R) n).

  Local Notation mu := (pmeasure P).
  Local Notation N := (sgd_noise g X G).
  Local Notation D t := (fun w => dot (X t w - xs) (X t w - xs)).

  (** The moments whose expectations the rates take. *)
  Class IsSGDIntegrable (f : fvec (R := R) n -> R) := {
    sgd_int_dist :: forall t, IsIntegrable mu (D t) ;
    sgd_int_value :: forall t, IsIntegrable mu (fun w => f (X t w)) ;
    sgd_int_grad_iter :: forall t, IsIntegrable mu (fun w => dot (g (X t w)) (X t w - xs)) ;
    sgd_int_grad_sq :: forall t, IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))) ;
    sgd_int_noise_iter :: forall t, IsIntegrable mu (fun w => dot (N t w) (X t w - xs)) ;
    sgd_int_noise_grad :: forall t, IsIntegrable mu (fun w => dot (N t w) (g (X t w))) ;
    sgd_int_noise_sq :: forall t, IsIntegrable mu (fun w => dot (N t w) (N t w)) }.

  (** The noise is orthogonal in expectation to the iterate and to its
      gradient. *)
  Class IsUnbiasedSGD := {
    sgd_unbiased_iter : forall t, expectation P (fun w => dot (N t w) (X t w - xs)) = 0 ;
    sgd_unbiased_grad : forall t, expectation P (fun w => dot (N t w) (g (X t w))) = 0 }.

  Context (gam : R) (hstep : forall t w, X (S t) w = X t w - scalar gam (G t w)).

  Theorem sgd_expected_step (f : fvec (R := R) n -> R) `{!IsSGDIntegrable f} `{!IsUnbiasedSGD} (t : nat)
    : expectation P (D (S t))
      = expectation P (fun w => dot (X t w - xs) (X t w - xs)
          + (gam * gam * dot (g (X t w)) (g (X t w))
             - (gam + gam) * dot (g (X t w)) (X t w - xs)))
        + gam * gam * expectation P (fun w => dot (N t w) (N t w)).
  Proof.
    assert (e : D (S t)
      = fun w => (dot (X t w - xs) (X t w - xs)
                  + (gam * gam * dot (g (X t w)) (g (X t w))
                     - (gam + gam) * dot (g (X t w)) (X t w - xs)))
                 + (gam * gam * dot (N t w) (N t w)
                    + (gam * gam + gam * gam) * dot (N t w) (g (X t w))
                    + - (gam + gam) * dot (N t w) (X t w - xs))).
    { apply path_forall; intro w. cbn beta. rewrite hstep.
      assert (eG : G t w = N t w + g (X t w)).
      { apply path_forall; intro i. unfold sgd_noise.
        change (G t w i = G t w i + - g (X t w) i + g (X t w) i). cring_paths. }
      rewrite eG, sgd_dist_identity. cring_paths. }
    rewrite e, expectation_plus; [f_ap | exact _ ..].
    rewrite !expectation_plus; try exact _.
    rewrite !expectation_scal; try exact _.
    rewrite sgd_unbiased_iter, sgd_unbiased_grad. cring_paths.
  Qed.

  (** * 2. The rate for smooth convex functions *)

  Theorem sgd_step_convex (L sigma2 : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    `{!IsSGDIntegrable f} `{!IsUnbiasedSGD} (hf : IsSmoothVec L f g)
    (hc : IsSupportedOnVec ⊤ f g) (hmin : forall y, f xs ≤ f y) (hg0 : 0 ≤ gam)
    (hgL : gam * (L + L) ≤ 1)
    (hvar : forall t, expectation P (fun w => dot (N t w) (N t w)) ≤ sigma2) (t : nat)
    : expectation P (D (S t))
      ≤ expectation P (D t) - gam * (expectation P (fun w => f (X t w)) - f xs)
        + gam * gam * sigma2.
  Proof.
    rewrite (sgd_expected_step f t).
    pose proof (expectation_mono P _
                  (fun w => dot (X t w - xs) (X t w - xs) + - gam * f (X t w) + gam * f xs)
                  (fun w => sgd_inner_convex L hL f g hf hc xs hmin gam hg0 hgL (X t w))) as h1.
    assert (e : expectation P
                  (fun w => dot (X t w - xs) (X t w - xs) + - gam * f (X t w) + gam * f xs)
                = expectation P (D t) + - gam * expectation P (fun w => f (X t w)) + gam * f xs).
    { rewrite !expectation_plus; try exact _.
      rewrite expectation_scal, expectation_const; try exact _. reflexivity. }
    rewrite e in h1.
    pose proof (Rmult_le_compat_l (gam * gam) _ _ (Rmult_le_pos _ _ hg0 hg0) (hvar t)) as h2.
    set (C := expectation P (fun w => f (X t w))) in *.
    assert (e2 : expectation P (D t) - gam * (C - f xs) + gam * gam * sigma2
                 = expectation P (D t) + - gam * C + gam * f xs + gam * gam * sigma2)
      by cring_paths.
    rewrite e2. linarith.
  Qed.

  (** For [f] [L]-smooth and convex with minimiser [xs] and
      [0 ≤ γ ≤ 1/2L],
      [γ Σ_{t < T} (E f (X t) - f xs) ≤ E |X 0 - xs|² + T γ² σ²]. *)
  Theorem sgd_rate_convex (L sigma2 : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    `{!IsSGDIntegrable f} `{!IsUnbiasedSGD} (hf : IsSmoothVec L f g)
    (hc : IsSupportedOnVec ⊤ f g) (hmin : forall y, f xs ≤ f y) (hg0 : 0 ≤ gam)
    (hgL : gam * (L + L) ≤ 1)
    (hvar : forall t, expectation P (fun w => dot (N t w) (N t w)) ≤ sigma2) (T : nat)
    : gam * sum_range (fun t => expectation P (fun w => f (X t w)) - f xs) T
      ≤ expectation P (D O) + INR T * (gam * gam * sigma2).
  Proof.
    refine (recursion_sum (fun t => expectation P (D t)) _ gam _ _ _ T).
    - exact (sgd_step_convex L sigma2 hL f hf hc hmin hg0 hgL hvar).
    - intro t. exact (expectation_nonneg P _ (fun w => dot_self_nonneg _)).
  Qed.

  (** * 3. The rate for smooth strongly convex functions *)

  Theorem sgd_step_strongly_convex (L mu sigma2 : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    `{!IsSGDIntegrable f} `{!IsUnbiasedSGD} (hf : IsSmoothVec L f g)
    (hs : IsStronglyConvexVec mu f g) (hmin : forall y, f xs ≤ f y) (hg0 : 0 ≤ gam)
    (hgL : gam * L ≤ 1)
    (hvar : forall t, expectation P (fun w => dot (N t w) (N t w)) ≤ sigma2) (t : nat)
    : expectation P (D (S t)) ≤ (1 - gam * mu) * expectation P (D t) + gam * gam * sigma2.
  Proof.
    rewrite (sgd_expected_step f t).
    pose proof (expectation_mono P _
                  (fun w => (1 - gam * mu) * dot (X t w - xs) (X t w - xs))
                  (fun w => sgd_inner_strongly_convex L mu hL f g hf hs xs hmin gam hg0 hgL
                              (X t w))) as h1.
    rewrite expectation_scal in h1; try exact _.
    pose proof (Rmult_le_compat_l (gam * gam) _ _ (Rmult_le_pos _ _ hg0 hg0) (hvar t)) as h2.
    linarith.
  Qed.

  (** For [f] also [μ]-strongly convex, [μ ≤ L] and [0 < γ ≤ 1/L],
      [E |X t - xs|² ≤ (1 - γμ)^t E |X 0 - xs|² + γ σ² / μ]. *)
  Theorem sgd_linear_strongly_convex (L mu sigma2 : R) (hL : 0 < L) (hmu : 0 < mu)
    (hmuL : mu ≤ L) (f : fvec (R := R) n -> R) `{!IsSGDIntegrable f} `{!IsUnbiasedSGD}
    (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g) (hmin : forall y, f xs ≤ f y)
    (hg : 0 < gam) (hgL : gam * L ≤ 1) (hs2 : 0 ≤ sigma2)
    (hvar : forall t, expectation P (fun w => dot (N t w) (N t w)) ≤ sigma2) (t : nat)
    : expectation P (D t) ≤ pow (1 - gam * mu) t * expectation P (D O) + gam * sigma2 / mu.
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hg) hmuL) as h1.
    pose proof (Rmult_lt_0_compat _ _ hg hmu) as h2.
    assert (e : gam * sigma2 / mu = gam * gam * sigma2 / (1 - (1 - gam * mu))).
    { assert (e1 : 1 - (1 - gam * mu) = gam * mu) by cring_paths.
      rewrite e1. cfield_paths. repeat split; positivity. }
    rewrite e.
    refine (recursion_linear (fun t => expectation P (D t)) _ _ _ _ _ _ t).
    - linarith.
    - linarith.
    - exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ hg) (Rlt_le_incl _ _ hg)) hs2).
    - exact (sgd_step_strongly_convex L mu sigma2 hL f hf hs hmin (Rlt_le_incl _ _ hg) hgL hvar).
  Qed.

End Expected.

(** * 4. Examples *)

(** Exact gradients have zero noise. *)
Example sgd_noise_exact `{ua : Univalence} {Om : Type} {n : nat} (g : fvec (R := R) n -> fvec n)
  (X : nat -> Om -> fvec n) (t : nat) (w : Om)
  : sgd_noise g X (fun t w => g (X t w)) t w = 0.
Proof.
  apply path_forall; intro i. change (g (X t w) i + - g (X t w) i = 0). cring_paths.
Qed.

(** Exact gradients are unbiased. *)
Example isunbiasedsgd_exact `{lem : ExcludedMiddle} `{ua : Univalence} {Om : Type} `{IsSigmaAlgebra Om}
  (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P} {n : nat}
  (g : fvec (R := R) n -> fvec (R := R) n) (xs : fvec (R := R) n)
  (X : nat -> Om -> fvec (R := R) n)
  : IsUnbiasedSGD P g xs X (fun t w => g (X t w)).
Proof.
  assert (z : forall (v : Om -> fvec (R := R) n) (t : nat),
             expectation P (fun w => dot (sgd_noise g X (fun t w => g (X t w)) t w) (v w)) = 0).
  { intros v t.
    refine ((ap (expectation P) (path_forall _ _ (fun w => _))) @ expectation_const P 0).
    cbn beta. rewrite sgd_noise_exact. exact (dot_zero_l _). }
  exact {| sgd_unbiased_iter t := z (fun w => X t w - xs) t ;
           sgd_unbiased_grad t := z (fun w => g (X t w)) t |}.
Qed.
