(** The step of stochastic gradient descent on the sets of a
    filtration. On a probability space with a filtration [F], the
    iterates follow [X (t+1) = X t - γ t G t] with step sizes [γ t]; as in
    [Optimization/StochasticUnbiased], the iterate and its gradient are
    [F t]-measurable and [E (G t | F t) = g (X t)]. The noise
    [N t = G t - g (X t)] is orthogonal on every set [A] of [F t] to every
    map [Y] with [F t]-measurable coordinates, since [1_A Y] is such a map,
    so the cross terms of the squared distance vanish on [A]:
    [∫_A |X (t+1) - xs|² = ∫_A (|X t - xs|² + γ² |g|² - 2γ ⟨g, X t - xs⟩)
    + γ² ∫_A |N t|²]. When the noise has conditional second moment at most
    [σ²], [∫_A |N t|² ≤ σ² P A], the pointwise bounds of
    [Optimization/StochasticStep] give
    [E (|X (t+1) - xs|² | F t) ≤ |X t - xs|² - Z t + γ t² σ²], with
    [Z t = γ t (f (X t) - f xs)] for [f] [L]-smooth and convex when
    [2 γ t L ≤ 1], and [Z t = γ t μ |X t - xs|²] for [f] also
    [μ]-strongly convex when [γ t L ≤ 1]: the hypothesis of the
    Robbins-Siegmund lemma, which [Optimization/StochasticAlmostSure]
    applies.

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235, for the
    statements.

    Contents:
    1. Measurability of the squared distance
    2. The step on the sets of the filtration

    Layer: Optimization.
    Dependencies: StochasticStep, StochasticGradient, StochasticUnbiased,
    ConvexVec, Smooth, GradientDescentLinear; Probability
    ProbabilityMeasure, LebesgueExpectation, FiniteLebesgue, Filtration,
    Martingale, RobbinsSiegmund; Measure SigmaAlgebra, MeasurableMap,
    Borel, Measure, MeasurableReal, Integrable, IntegralLinear,
    LpIntegrable, IntegrableSets, IndicatorReal; Algebra Module,
    FreeModule; LinearAlgebra DotProduct, EuclideanNorm; Reals Axioms,
    Ring, Order, Inequalities; Numbers Linarith; Hierarchy Operations,
    Notations, Orders, Ring, Field, OrderedRing, HPropLattice, Subsets;
    HoTT Basics, Types, ExcludedMiddle, Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Ring Field OrderedRing HPropLattice
  Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IntegralLinear LpIntegrable IntegrableSets IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteLebesgue
  Filtration Martingale RobbinsSiegmund.
From Quince.Optimization Require Import ConvexVec Smooth GradientDescentLinear StochasticStep
  StochasticGradient StochasticUnbiased.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Measurability of the squared distance *)

Section Measurability.

  Context `{Univalence} `{ExcludedMiddle} {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}.

  (** The squared norm of a map with measurable coordinates. *)
  Lemma measurable_dot_self {n : nat} (Y : Om -> fvec (R := R) n)
    (hY : forall i, IsMeasurableMap (fun w => Y w i))
    : IsMeasurableMap (fun w => dot (Y w) (Y w)).
  Proof.
    unfold dot.
    exact (measurable_sum_fin n (fun i w => Y w i * Y w i)
             (fun i => measurable_real_mult _ _ (IsMeasurableMap0 := hY i) (IsMeasurableMap1 := hY i))).
  Qed.

End Measurability.

(** * 2. The step on the sets of the filtration *)

Section StochasticSets.

  Context `{Univalence} `{ExcludedMiddle} {Om : Type} `{IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    {n : nat} (g : fvec (R := R) n -> fvec (R := R) n) (xs : fvec (R := R) n)
    (X G : nat -> Om -> fvec (R := R) n)
    (F : nat -> (Om -> HProp) -> Type) `{!IsFiltration F}
    `{!IsConditionallyUnbiased P g X G F}.

  Local Notation pm := (pmeasure P).
  Local Notation N := (sgd_noise g X G).
  Local Notation D t := (fun w => dot (X t w - xs) (X t w - xs)).

  (** [X t - xs] and [|X t - xs|²] are known at time [t]. *)
  Lemma measurable_iter_sub (t : nat) (i : Fin n)
    : @IsMeasurableMap Om R (F t) _ (fun w => (X t w - xs) i).
  Proof.
    exact (@measurable_real_plus _ _ Om (F t) (filtration_sigma t) _ _ (sgd_adapted_iter P g X G F t i)
             (@measurable_real_const _ _ Om (F t) (filtration_sigma t) _)).
  Qed.

  Lemma measurable_dist (t : nat) : @IsMeasurableMap Om R (F t) _ (D t).
  Proof.
    exact (@measurable_dot_self _ _ Om (F t) (filtration_sigma t) n (fun w => X t w - xs)
             (measurable_iter_sub t)).
  Qed.

  Lemma rind_mult_self (A : Om -> HProp) (w : Om) : rind A w * rind A w = rind A w.
  Proof.
    destruct (LEM (A w) _) as [a | na].
    - rewrite (rind_in A w a). ring_paths.
    - rewrite (rind_out A w na). ring_paths.
  Qed.

  (** The noise is orthogonal on every set of [F t] to every map whose
      coordinates are [F t]-measurable and whose squared norm is
      integrable. *)
  Lemma noise_orthogonal_sets (t : nat) (hn : IsIntegrable pm (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable pm (fun w => dot (g (X t w)) (g (X t w))))
    (Y : Om -> fvec (R := R) n) (mY : forall i, @IsMeasurableMap Om R (F t) _ (fun w => Y w i))
    (hY : IsIntegrable pm (fun w => dot (Y w) (Y w))) (A : Om -> HProp) (a : F t A)
    : expectation P (fun w => dot (N t w) (Y w) * rind A w) = 0.
  Proof.
    pose proof (filtration_sub t A a) as mA.
    assert (e : (fun w => dot (N t w) (Y w) * rind A w)
                = fun w => dot (N t w) (scalar (rind A w) (Y w))).
    { apply path_forall. intros w. rewrite (dot_scalar_r (R := R)). ring_paths. }
    rewrite e. refine (noise_orthogonal P g X G F t hn hg _ (fun i => _) _).
    - exact (@measurable_real_mult _ _ Om (F t) (filtration_sigma t) _ _
               (@measurable_rind _ _ Om (F t) (filtration_sigma t) A a) (mY i)).
    - pose proof (integrable_mult_rind pm _ A mA (IsIntegrable0 := hY)).
      refine (integrable_ext pm (fun w => dot (Y w) (Y w) * rind A w) _ _). intros w.
      rewrite (dot_scalar_l (R := R)), (dot_scalar_r (R := R)).
      refine (ap (fun s => dot (Y w) (Y w) * s) (rind_mult_self A w)^ @ _). ring_paths.
  Qed.

  Context (gam : nat -> R) (hstep : forall t w, X (S t) w = X t w - scalar (gam t) (G t w)).

  (** On every set of [F t] the squared distance after the step is the
      part in the gradient plus [γ t²] times the part in the noise. *)
  Theorem sgd_step_sets (f : fvec (R := R) n -> R) `{!IsSGDIntegrable P g xs X G f}
    (t : nat) (A : Om -> HProp) (a : F t A)
    : sint pm A (D (S t))
      = sint pm A (fun w => dot (X t w - xs) (X t w - xs)
                     + (gam t * gam t * dot (g (X t w)) (g (X t w))
                        - (gam t + gam t) * dot (g (X t w)) (X t w - xs)))
        + gam t * gam t * sint pm A (fun w => dot (N t w) (N t w)).
  Proof.
    pose proof (filtration_sub t A a) as mA.
    assert (e : (fun w => D (S t) w * rind A w)
      = fun w => (dot (X t w - xs) (X t w - xs)
                  + (gam t * gam t * dot (g (X t w)) (g (X t w))
                     - (gam t + gam t) * dot (g (X t w)) (X t w - xs))) * rind A w
                 + (gam t * gam t * (dot (N t w) (N t w) * rind A w)
                    + (gam t * gam t + gam t * gam t) * (dot (N t w) (g (X t w)) * rind A w)
                    + - (gam t + gam t) * (dot (N t w) (X t w - xs) * rind A w))).
    { apply path_forall; intro w. cbn beta. rewrite hstep.
      assert (eG : G t w = N t w + g (X t w)).
      { apply path_forall; intro i. unfold sgd_noise.
        change (G t w i = G t w i + - g (X t w) i + g (X t w) i). ring_paths. }
      rewrite eG, sgd_dist_identity. ring_paths. }
    unfold sint. rewrite e.
    pose proof (integrable_mult_rind pm (fun w => dot (X t w - xs) (X t w - xs)
                  + (gam t * gam t * dot (g (X t w)) (g (X t w))
                     - (gam t + gam t) * dot (g (X t w)) (X t w - xs))) A mA).
    pose proof (integrable_mult_rind pm (fun w => dot (N t w) (N t w)) A mA).
    pose proof (integrable_mult_rind pm (fun w => dot (N t w) (g (X t w))) A mA).
    pose proof (integrable_mult_rind pm (fun w => dot (N t w) (X t w - xs)) A mA).
    change (integral pm ?h) with (expectation P h).
    rewrite !expectation_plus; try exact _.
    rewrite !expectation_scal; try exact _.
    rewrite (noise_orthogonal_sets t _ _ (fun w => g (X t w)) (sgd_adapted_grad P g X G F t) _ A a).
    rewrite (noise_orthogonal_sets t _ _ (fun w => X t w - xs) (measurable_iter_sub t) _ A a).
    ring_paths.
  Qed.

  Lemma sint_const (A : Om -> HProp) (mA : is_measurable A) (c : R)
    : sint pm A (fun _ => c) = c * P A.
  Proof.
    pose proof (measurable_rind A mA).
    change (expectation P (fun w => c * rind A w) = c * P A).
    rewrite expectation_scal, (expectation_rind P A mA); [reflexivity | exact _ ..].
  Qed.

  Lemma sint_mono (A : Om -> HProp) (mA : is_measurable A) (u v : Om -> R)
    `{!IsIntegrable pm u} `{!IsIntegrable pm v} (h : forall w, u w ≤ v w)
    : sint pm A u ≤ sint pm A v.
  Proof.
    pose proof (integrable_mult_rind pm u A mA). pose proof (integrable_mult_rind pm v A mA).
    exact (integral_mono pm _ _ (fun w => Rmult_le_compat_r _ _ _ (rind_nonneg A w) (h w))).
  Qed.

  Context (sigma2 : R)
    (hvar : forall t A, F t A -> sint pm A (fun w => dot (N t w) (N t w)) ≤ sigma2 * P A).

  (** For [f] [L]-smooth and convex with minimiser [xs] and
      [0 ≤ 2 γ t L ≤ 1],
      [E (|X (t+1) - xs|² | F t) ≤ |X t - xs|² - γ t (f (X t) - f xs) + γ t² σ²]. *)
  Theorem sgd_step_sets_convex (L : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    `{!IsSGDIntegrable P g xs X G f} (hf : IsSmoothVec L f g) (hc : IsSupportedOnVec ⊤ f g)
    (hmin : forall y, f xs ≤ f y) (t : nat) (hg0 : 0 ≤ gam t) (hgL : gam t * (L + L) ≤ 1)
    (A : Om -> HProp) (a : F t A)
    : sint pm A (D (S t))
      ≤ sint pm A (fun w => D t w - gam t * (f (X t w) - f xs) + gam t * gam t * sigma2).
  Proof.
    pose proof (filtration_sub t A a) as mA.
    rewrite (sgd_step_sets f t A a).
    assert (e : (fun w => D t w - gam t * (f (X t w) - f xs) + gam t * gam t * sigma2)
                = fun w => (D t w + - gam t * f (X t w) + gam t * f xs) + gam t * gam t * sigma2).
    { apply path_forall. intros w. ring_paths. }
    rewrite e, (sint_plus P A mA (fun w => D t w + - gam t * f (X t w) + gam t * f xs)
                  (fun _ => gam t * gam t * sigma2)), (sint_const A mA).
    pose proof (sint_mono A mA _ (fun w => D t w + - gam t * f (X t w) + gam t * f xs)
                  (fun w => sgd_inner_convex L hL f g hf hc xs hmin (gam t) hg0 hgL (X t w))) as h1.
    pose proof (Rmult_le_compat_l (gam t * gam t) _ _ (Rmult_le_pos _ _ hg0 hg0) (hvar t A a)) as h2.
    assert (e2 : gam t * gam t * (sigma2 * P A) = gam t * gam t * sigma2 * P A) by ring_paths.
    rewrite e2 in h2. exact (Rplus_le_compat _ _ _ _ h1 h2).
  Qed.

  (** For [f] also [μ]-strongly convex and [0 ≤ γ t L ≤ 1],
      [E (|X (t+1) - xs|² | F t) ≤ |X t - xs|² - γ t μ |X t - xs|² + γ t² σ²]. *)
  Theorem sgd_step_sets_strongly_convex (L mu : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    `{!IsSGDIntegrable P g xs X G f} (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g)
    (hmin : forall y, f xs ≤ f y) (t : nat) (hg0 : 0 ≤ gam t) (hgL : gam t * L ≤ 1)
    (A : Om -> HProp) (a : F t A)
    : sint pm A (D (S t))
      ≤ sint pm A (fun w => D t w - gam t * mu * D t w + gam t * gam t * sigma2).
  Proof.
    pose proof (filtration_sub t A a) as mA.
    rewrite (sgd_step_sets f t A a).
    assert (e : (fun w => D t w - gam t * mu * D t w + gam t * gam t * sigma2)
                = fun w => (1 - gam t * mu) * D t w + gam t * gam t * sigma2).
    { apply path_forall. intros w. ring_paths. }
    rewrite e, (sint_plus P A mA (fun w => (1 - gam t * mu) * D t w)
                  (fun _ => gam t * gam t * sigma2)), (sint_const A mA).
    pose proof (sint_mono A mA _ (fun w => (1 - gam t * mu) * D t w)
                  (fun w => sgd_inner_strongly_convex L mu hL f g hf hs xs hmin (gam t) hg0 hgL
                              (X t w))) as h1.
    pose proof (Rmult_le_compat_l (gam t * gam t) _ _ (Rmult_le_pos _ _ hg0 hg0) (hvar t A a)) as h2.
    assert (e2 : gam t * gam t * (sigma2 * P A) = gam t * gam t * sigma2 * P A) by ring_paths.
    rewrite e2 in h2. exact (Rplus_le_compat _ _ _ _ h1 h2).
  Qed.

End StochasticSets.
