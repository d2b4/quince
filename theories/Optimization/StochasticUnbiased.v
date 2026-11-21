(** The unbiasedness that the rates of stochastic gradient descent take
    ([Optimization/StochasticGradient]'s [IsUnbiasedSGD]), from the
    conditional form: the iterate [X t] and its gradient [g (X t)] are
    known at time [t], measurable for the [t]-th σ-algebra [F t] of a
    filtration, and the conditional expectation of the stochastic
    gradient [G t] given [F t] is [g (X t)], in integral form: on every
    set of [F t] each coordinate of [G t] has the integral of that of
    [g (X t)]. Then each coordinate of the noise [G t - g (X t)] has
    integral zero over the sets of [F t], so by
    [Measure/CondExpRealFactor] it is orthogonal to every
    [F t]-measurable function, and the noise is orthogonal in
    expectation to [X t - xs] and to [g (X t)]. The integrability of the
    coordinates and of their products comes from the second moments
    that the rates assume, since [|a b| ≤ a² + b²] and a coordinate's
    square is at most the squared norm.

    Original. Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Remark 5.2
    (p. 25), note that [E (∇f_i (x^t) | x^t) = ∇f (x^t)] when [i] is
    sampled uniformly from a finite sum; here the conditional
    unbiasedness is a hypothesis, for any filtration, and the
    orthogonality it gives, which their proof of Theorem 5.3 (p. 26)
    uses without stating it, is this file's.

    Contents:
    1. Conditional unbiasedness
    2. Unbiasedness

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import VectorBounds.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IntegralLinear IndicatorReal IntegrableSets LpIntegrable DominatedConvergence CondExpRealFactor.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Filtration.
From Quince.Optimization Require Import StochasticGradient.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Conditional unbiasedness *)

Section Conditional.

  Context {Om : Type} `{IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R)
    {n : nat} (g : fvec (R := R) n -> fvec (R := R) n) (xs : fvec (R := R) n)
    (X G : nat -> Om -> fvec (R := R) n)
    (F : nat -> (Om -> HProp) -> Type) `{!IsFiltration F}.

  Local Notation mu := (pmeasure P).
  Local Notation N := (sgd_noise g X G).

  (** The iterate and its gradient are known at time [t]; the stochastic
      gradient is a random variable whose conditional expectation given
      [F t] is the gradient at the iterate. *)
  Class IsConditionallyUnbiased `{lem : ExcludedMiddle} `{ua : Univalence} := {
    sgd_adapted_iter : forall t i, @IsMeasurableMap Om R (F t) _ (fun w => X t w i) ;
    sgd_adapted_grad : forall t i, @IsMeasurableMap Om R (F t) _ (fun w => g (X t w) i) ;
    sgd_measurable_sample : forall t i, IsMeasurableMap (fun w => G t w i) ;
    sgd_cond_unbiased : forall t i A, F t A ->
      expectation P (fun w => G t w i * rind A w)
      = expectation P (fun w => g (X t w) i * rind A w) }.

  (** A coordinate of a vector-valued map whose squared norm is integrable. *)
  Lemma integrable_coord `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} (V : Om -> fvec (R := R) n) (i : Fin n) `{!IsMeasurableMap (fun w => V w i)}
    (hV : IsIntegrable mu (fun w => dot (V w) (V w)))
    : IsIntegrable mu (fun w => V w i).
  Proof.
    refine (integrable_dominated mu _ (fun w => dot (V w) (V w) + 1) _). intros w.
    pose proof (coord_sq_le (V w) i) as c. pose proof (abs_mult_le_squares (V w i) 1) as q.
    pose proof (square_nonneg (V w i)) as s.
    rewrite (Rabs_pos_eq (dot (V w) (V w) + 1)) by linarith.
    assert (e : V w i * 1 = V w i) by cring_paths. rewrite e in q. linarith.
  Qed.

  (** The product of two coordinates of maps whose squared norms are integrable. *)
  Lemma integrable_coord_mult `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} (U V : Om -> fvec (R := R) n) (i : Fin n)
    `{!IsMeasurableMap (fun w => U w i)} `{!IsMeasurableMap (fun w => V w i)}
    (hU : IsIntegrable mu (fun w => dot (U w) (U w)))
    (hV : IsIntegrable mu (fun w => dot (V w) (V w)))
    : IsIntegrable mu (fun w => U w i * V w i).
  Proof.
    refine (integrable_dominated mu _ (fun w => dot (U w) (U w) + dot (V w) (V w)) _). intros w.
    pose proof (coord_sq_le (U w) i). pose proof (coord_sq_le (V w) i).
    pose proof (abs_mult_le_squares (U w i) (V w i)).
    pose proof (square_nonneg (U w i)). pose proof (square_nonneg (V w i)).
    rewrite (Rabs_pos_eq (dot (U w) (U w) + dot (V w) (V w))) by linarith. linarith.
  Qed.

  Local Instance measurable_grad_coord `{lem : ExcludedMiddle} `{ua : Univalence} {H1 : IsConditionallyUnbiased} (t : nat) (i : Fin n)
    : IsMeasurableMap (fun w => g (X t w) i)
    := measurable_of_filtration F t _ (sgd_adapted_grad t i).

  Local Instance measurable_noise_coord `{lem : ExcludedMiddle} `{ua : Univalence} {H1 : IsConditionallyUnbiased} (t : nat) (i : Fin n)
    : IsMeasurableMap (fun w => N t w i).
  Proof. pose proof (sgd_measurable_sample t i). exact (measurable_real_plus _ _). Qed.

  (** Each coordinate of the noise has integral zero over the sets of [F t]. *)
  Lemma noise_coord_sets `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} {H1 : IsConditionallyUnbiased} (t : nat) (hn : IsIntegrable mu (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))))
    (i : Fin n) (A : Om -> HProp) (fA : F t A)
    : integral mu (fun w => N t w i * rind A w) = 0.
  Proof.
    pose proof (filtration_sub t A fA) as mA.
    pose proof (integrable_coord _ i hn). pose proof (integrable_coord _ i hg).
    pose proof (sgd_measurable_sample t i).
    assert (iG : IsIntegrable mu (fun w => G t w i)).
    { refine (integrable_ext mu (fun w => N t w i + g (X t w) i) _ _). intros w.
      unfold sgd_noise. change ((G t w - g (X t w)) i) with (G t w i - g (X t w) i). cring_paths. }
    pose proof (integrable_mult_rind mu (fun w => G t w i) A mA).
    pose proof (integrable_mult_rind mu (fun w => g (X t w) i) A mA).
    pose proof (sgd_cond_unbiased t i A fA) as e. unfold expectation in e.
    assert (ep : (fun w => N t w i * rind A w)
                 = (fun w => G t w i * rind A w - g (X t w) i * rind A w)).
    { apply path_forall. intros w. unfold sgd_noise.
      change ((G t w - g (X t w)) i) with (G t w i - g (X t w) i). cring_paths. }
    rewrite ep, (integral_minus mu (fun w => G t w i * rind A w) (fun w => g (X t w) i * rind A w)), e.
    cring_paths.
  Qed.

  (** * 2. Unbiasedness *)

  (** The noise is orthogonal in expectation to every map whose
      coordinates are [F t]-measurable and whose squared norm is
      integrable. *)
  Theorem noise_orthogonal `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} {H1 : IsConditionallyUnbiased} (t : nat) (hn : IsIntegrable mu (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))))
    (V : Om -> fvec (R := R) n) (mV : forall i, @IsMeasurableMap Om R (F t) _ (fun w => V w i))
    (hV : IsIntegrable mu (fun w => dot (V w) (V w)))
    : expectation P (fun w => dot (N t w) (V w)) = 0.
  Proof.
    pose proof (fun i => measurable_of_filtration F t _ (mV i)) as mV'.
    unfold expectation, dot.
    rewrite (integral_sum_fin mu n (fun i w => N t w i * V w i)
               (fun i => integrable_coord_mult _ _ i hn hV (IsMeasurableMap1 := mV' i))).
    apply sum_fin_vanish. intros i.
    pose proof (integrable_coord _ i hn).
    exact (integral_factor_of_sets mu (F t) (filtration_sigma t) (filtration_sub t) _
             (noise_coord_sets t hn hg i) _ (mV i)).
  Qed.

  (** For instance, to a constant vector. *)
  Example noise_orthogonal_const `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} {H1 : IsConditionallyUnbiased} (t : nat) (hn : IsIntegrable mu (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w)))) (c : fvec (R := R) n)
    : expectation P (fun w => dot (N t w) c) = 0
    := noise_orthogonal t hn hg (fun _ => c)
         (fun i => @measurable_real_const Om (F t) (filtration_sigma t) _ _ (c i)) (integrable_const P _).

  (** Conditional unbiasedness gives the unbiasedness of the rates. *)
  Theorem sgd_unbiased_of_conditional `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} {H1 : IsConditionallyUnbiased}
    (hd : forall t, IsIntegrable mu (fun w => dot (X t w - xs) (X t w - xs)))
    (hg : forall t, IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))))
    (hn : forall t, IsIntegrable mu (fun w => dot (N t w) (N t w)))
    : IsUnbiasedSGD P g xs X G.
  Proof.
    split; intros t.
    - refine (noise_orthogonal t (hn t) (hg t) (fun w => X t w - xs) (fun i => _) (hd t)).
      exact (@measurable_real_plus Om (F t) (filtration_sigma t) _ _ _ _ (sgd_adapted_iter t i)
               (@measurable_real_const Om (F t) (filtration_sigma t) _ _ _)).
    - exact (noise_orthogonal t (hn t) (hg t) (fun w => g (X t w)) (sgd_adapted_grad t) (hg t)).
  Qed.

  (** In particular under the moment assumptions of the rates. *)
  Corollary sgd_unbiased_of_integrable `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsProbabilityMeasure P} {H1 : IsConditionallyUnbiased} (f : fvec (R := R) n -> R) `{!IsSGDIntegrable P g xs X G f}
    : IsUnbiasedSGD P g xs X G.
  Proof.
    refine (sgd_unbiased_of_conditional _ _ _); intros t; exact _.
  Qed.

End Conditional.

(** Closing the section put [lem] and [ua] explicit in the constructor
    and the eliminators; they stay implicit, as before. *)
Arguments Build_IsConditionallyUnbiased {Om H} P {n} g X G F {lem ua}
  sgd_adapted_iter sgd_adapted_grad sgd_measurable_sample sgd_cond_unbiased.
Arguments IsConditionallyUnbiased_rect {Om H} P {n} g X G F {lem ua} P f i.
Arguments IsConditionallyUnbiased_ind {Om H} P {n} g X G F {lem ua} P f i.
Arguments IsConditionallyUnbiased_rec {Om H} P {n} g X G F {lem ua} P f i.
Arguments IsConditionallyUnbiased_sind {Om H} P {n} g X G F {lem ua} P f i.
