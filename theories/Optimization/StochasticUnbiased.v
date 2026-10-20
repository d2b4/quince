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

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235, for the
    statements.

    Contents:
    1. Products bounded by squares
    2. Conditional unbiasedness
    3. Unbiasedness

    Layer: Optimization.
    Dependencies: StochasticGradient; Probability ProbabilityMeasure,
    LebesgueExpectation, FiniteLebesgue, Filtration; Measure
    CondExpRealFactor, DominatedConvergence, LpIntegrable, IntegrableSets,
    IndicatorReal, Integrable,
    IntegralLinear, MeasurableReal, MeasurableMap, Borel, Measure,
    SigmaAlgebra; Analysis VectorBounds; Algebra Module, FreeModule,
    PairSums; LinearAlgebra DotProduct; Numbers Linarith; Reals Axioms,
    Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy Operations,
    Notations, Orders, Ring, OrderedRing, OrderedSquares; HoTT Basics,
    Types, ExcludedMiddle, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule PairSums.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import VectorBounds.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IntegralLinear IndicatorReal IntegrableSets LpIntegrable DominatedConvergence CondExpRealFactor.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteLebesgue
  Filtration.
From Quince.Optimization Require Import StochasticGradient.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Products bounded by squares *)

Lemma Rabs_mult_le_squares (a b : R) : Rabs (a * b) ≤ a * a + b * b.
Proof.
  rewrite Rabs_mult.
  assert (ea : Rabs a * Rabs a = a * a).
  { destruct (Rle_lt_dec 0 a) as [h | h].
    - rewrite (Rabs_pos_eq a h). reflexivity.
    - rewrite (Rabs_left a h). exact (neg_mult_neg a). }
  assert (eb : Rabs b * Rabs b = b * b).
  { destruct (Rle_lt_dec 0 b) as [h | h].
    - rewrite (Rabs_pos_eq b h). reflexivity.
    - rewrite (Rabs_left b h). exact (neg_mult_neg b). }
  rewrite <- ea, <- eb.
  pose proof (square_nonneg (Rabs a - Rabs b)) as s.
  pose proof (Rmult_le_pos _ _ (Rabs_pos a) (Rabs_pos b)) as p.
  assert (e : (Rabs a - Rabs b) * (Rabs a - Rabs b)
              = Rabs a * Rabs a + Rabs b * Rabs b - 2 * (Rabs a * Rabs b)) by ring_paths.
  rewrite e in s. linarith.
Qed.

Example Rabs_mult_le_squares_one : Rabs (1 * 1) ≤ 1 * 1 + 1 * 1 := Rabs_mult_le_squares 1 1.

(** * 2. Conditional unbiasedness *)

Section Conditional.

  Context `{Univalence} `{ExcludedMiddle} {Om : Type} `{IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    {n : nat} (g : fvec (R := R) n -> fvec (R := R) n) (xs : fvec (R := R) n)
    (X G : nat -> Om -> fvec (R := R) n)
    (F : nat -> (Om -> HProp) -> Type) `{!IsFiltration F}.

  Local Notation mu := (pmeasure P).
  Local Notation N := (sgd_noise g X G).

  (** The iterate and its gradient are known at time [t]; the stochastic
      gradient is a random variable whose conditional expectation given
      [F t] is the gradient at the iterate. *)
  Class IsConditionallyUnbiased := {
    sgd_adapted_iter : forall t i, @IsMeasurableMap Om R (F t) _ (fun w => X t w i) ;
    sgd_adapted_grad : forall t i, @IsMeasurableMap Om R (F t) _ (fun w => g (X t w) i) ;
    sgd_measurable_sample : forall t i, IsMeasurableMap (fun w => G t w i) ;
    sgd_cond_unbiased : forall t i A, F t A ->
      expectation P (fun w => G t w i * rind A w)
      = expectation P (fun w => g (X t w) i * rind A w) }.

  Context `{!IsConditionallyUnbiased}.

  Lemma measurable_of_filtration (t : nat) (f : Om -> R) (mf : @IsMeasurableMap Om R (F t) _ f)
    : IsMeasurableMap f.
  Proof. intros V mV. exact (filtration_sub t _ (mf V mV)). Qed.

  (** A coordinate of a vector-valued map whose squared norm is integrable. *)
  Lemma integrable_coord (V : Om -> fvec (R := R) n) (i : Fin n) `{!IsMeasurableMap (fun w => V w i)}
    (hV : IsIntegrable mu (fun w => dot (V w) (V w)))
    : IsIntegrable mu (fun w => V w i).
  Proof.
    refine (integrable_dominated mu _ (fun w => dot (V w) (V w) + 1) _). intros w.
    pose proof (coord_sq_le (V w) i) as c. pose proof (Rabs_mult_le_squares (V w i) 1) as q.
    pose proof (square_nonneg (V w i)) as s.
    rewrite (Rabs_pos_eq (dot (V w) (V w) + 1)) by linarith.
    assert (e : V w i * 1 = V w i) by ring_paths. rewrite e in q. linarith.
  Qed.

  (** The product of two coordinates of maps whose squared norms are integrable. *)
  Lemma integrable_coord_mult (U V : Om -> fvec (R := R) n) (i : Fin n)
    `{!IsMeasurableMap (fun w => U w i)} `{!IsMeasurableMap (fun w => V w i)}
    (hU : IsIntegrable mu (fun w => dot (U w) (U w)))
    (hV : IsIntegrable mu (fun w => dot (V w) (V w)))
    : IsIntegrable mu (fun w => U w i * V w i).
  Proof.
    refine (integrable_dominated mu _ (fun w => dot (U w) (U w) + dot (V w) (V w)) _). intros w.
    pose proof (coord_sq_le (U w) i). pose proof (coord_sq_le (V w) i).
    pose proof (Rabs_mult_le_squares (U w i) (V w i)).
    pose proof (square_nonneg (U w i)). pose proof (square_nonneg (V w i)).
    rewrite (Rabs_pos_eq (dot (U w) (U w) + dot (V w) (V w))) by linarith. linarith.
  Qed.

  Local Instance measurable_grad_coord (t : nat) (i : Fin n)
    : IsMeasurableMap (fun w => g (X t w) i)
    := measurable_of_filtration t _ (sgd_adapted_grad t i).

  Local Instance measurable_noise_coord (t : nat) (i : Fin n)
    : IsMeasurableMap (fun w => N t w i).
  Proof. pose proof (sgd_measurable_sample t i). exact (measurable_real_plus _ _). Defined.

  (** Each coordinate of the noise has integral zero over the sets of [F t]. *)
  Lemma noise_coord_sets (t : nat) (hn : IsIntegrable mu (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))))
    (i : Fin n) (A : Om -> HProp) (fA : F t A)
    : integral mu (fun w => N t w i * rind A w) = 0.
  Proof.
    pose proof (filtration_sub t A fA) as mA.
    pose proof (integrable_coord _ i hn). pose proof (integrable_coord _ i hg).
    pose proof (sgd_measurable_sample t i).
    assert (iG : IsIntegrable mu (fun w => G t w i)).
    { refine (integrable_ext mu (fun w => N t w i + g (X t w) i) _ _). intros w.
      unfold sgd_noise. change ((G t w - g (X t w)) i) with (G t w i - g (X t w) i). ring_paths. }
    pose proof (integrable_mult_rind mu (fun w => G t w i) A mA).
    pose proof (integrable_mult_rind mu (fun w => g (X t w) i) A mA).
    pose proof (sgd_cond_unbiased t i A fA) as e. unfold expectation in e.
    assert (ep : (fun w => N t w i * rind A w)
                 = (fun w => G t w i * rind A w - g (X t w) i * rind A w)).
    { apply path_forall. intros w. unfold sgd_noise.
      change ((G t w - g (X t w)) i) with (G t w i - g (X t w) i). ring_paths. }
    rewrite ep, (integral_minus mu (fun w => G t w i * rind A w) (fun w => g (X t w) i * rind A w)), e.
    ring_paths.
  Qed.

  (** * 3. Unbiasedness *)

  (** The noise is orthogonal in expectation to every map whose
      coordinates are [F t]-measurable and whose squared norm is
      integrable. *)
  Theorem noise_orthogonal (t : nat) (hn : IsIntegrable mu (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))))
    (V : Om -> fvec (R := R) n) (mV : forall i, @IsMeasurableMap Om R (F t) _ (fun w => V w i))
    (hV : IsIntegrable mu (fun w => dot (V w) (V w)))
    : expectation P (fun w => dot (N t w) (V w)) = 0.
  Proof.
    pose proof (fun i => measurable_of_filtration t _ (mV i)) as mV'.
    unfold expectation, dot.
    rewrite (integral_sum_fin mu n (fun i w => N t w i * V w i)
               (fun i => integrable_coord_mult _ _ i hn hV (IsMeasurableMap1 := mV' i))).
    apply sum_fin_vanish. intros i.
    pose proof (integrable_coord _ i hn).
    exact (integral_factor_of_sets mu (F t) (filtration_sigma t) (filtration_sub t) _
             (noise_coord_sets t hn hg i) _ (mV i)).
  Qed.

  (** For instance, to a constant vector. *)
  Example noise_orthogonal_const (t : nat) (hn : IsIntegrable mu (fun w => dot (N t w) (N t w)))
    (hg : IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w)))) (c : fvec (R := R) n)
    : expectation P (fun w => dot (N t w) c) = 0
    := noise_orthogonal t hn hg (fun _ => c)
         (fun i => @measurable_real_const _ _ Om (F t) (filtration_sigma t) (c i)) (integrable_const P _).

  (** Conditional unbiasedness gives the unbiasedness of the rates. *)
  Theorem sgd_unbiased_of_conditional
    (hd : forall t, IsIntegrable mu (fun w => dot (X t w - xs) (X t w - xs)))
    (hg : forall t, IsIntegrable mu (fun w => dot (g (X t w)) (g (X t w))))
    (hn : forall t, IsIntegrable mu (fun w => dot (N t w) (N t w)))
    : IsUnbiasedSGD P g xs X G.
  Proof.
    split; intros t.
    - refine (noise_orthogonal t (hn t) (hg t) (fun w => X t w - xs) (fun i => _) (hd t)).
      exact (@measurable_real_plus _ _ Om (F t) (filtration_sigma t) _ _ (sgd_adapted_iter t i)
               (@measurable_real_const _ _ Om (F t) (filtration_sigma t) _)).
    - exact (noise_orthogonal t (hn t) (hg t) (fun w => g (X t w)) (sgd_adapted_grad t) (hg t)).
  Qed.

  (** In particular under the moment assumptions of the rates. *)
  Corollary sgd_unbiased_of_integrable (f : fvec (R := R) n -> R) `{!IsSGDIntegrable P g xs X G f}
    : IsUnbiasedSGD P g xs X G.
  Proof.
    refine (sgd_unbiased_of_conditional _ _ _); intros t; exact _.
  Qed.

End Conditional.
