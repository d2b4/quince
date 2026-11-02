(** Slutsky's product at the level of laws, and almost-sure convergence
    in probability. If the laws of [f n] converge weakly to a law [Q0]
    on the reals and [g n → 1] in probability, the laws of [f n g n]
    converge weakly to [Q0] ([weak_conv_mult_one]): [f n] is tight
    (Slutsky's [tight_of_weak_conv]), so [|f n - f n g n| > η] needs
    [|f n| > M] or [|g n - 1| > η / M] ([prob_mult_far]), and
    ConvergenceInProbability's [weak_conv_of_close] moves the limit.
    Slutsky's [slutsky_mult] states the same with a limit [law P f0];
    here [Q0] is any law, such as a normal [dprob].

    If [f n x → f0 x] off a null event [N], then [f n → f0] in
    probability ([converges_in_probability_of_as]): the event
    [|f n - f0| > η] lies in [N] together with its part [B n] off [N],
    whose indicators tend to [0] at every point, so [P (B n) → 0] by
    dominated convergence under [1].

    Original, over ConvergenceInProbability and Slutsky; step 4 of the
    route in the repository's hints for section 22, "Maximum likelihood
    (b)".

    Contents:
    1. The product at law level
    2. Almost-sure convergence in probability
    3. Examples

    Layer: Probability.
    Dependencies: ProbabilityMeasure, RandomVariable,
    LebesgueExpectation, WeakConvergence, ConvergenceInProbability,
    Slutsky; Measure SigmaAlgebra, MeasurableMap, Borel, MeasurableReal,
    Measure, MeasureMonotone, FiniteMeasure, Integrable, IndicatorReal,
    DominatedConvergence; Analysis
    Sequences; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    Dist, MinMax; Numbers Linarith; Hierarchy Operations, Notations,
    Orders, Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Measure
  MeasureMonotone FiniteMeasure Integrable IndicatorReal DominatedConvergence.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  WeakConvergence ConvergenceInProbability Slutsky.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SlutskyLaw.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 1. The product at law level *)

  (** Multipliers tending to [1] in probability keep a limit law. *)
  Theorem weak_conv_mult_one (f g : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    `{forall n, IsMeasurableMap (g n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (w : weak_conv (fun n => law P (f n)) Q0) (pg : converges_in_probability P g (fun _ => 1))
    : weak_conv (fun n => law P (fun x => f n x * g n x)) Q0.
  Proof.
    pose proof (fun n => measurable_real_mult (f n) (g n)).
    refine (weak_conv_of_close P f (fun n x => f n x * g n x) Q0 w _).
    intros eta he eps pe.
    assert (pe2 : 0 < eps / 2) by linarith.
    refine (Trunc_rec _ (tight_of_weak_conv P f Q0 w _ pe2)). intros [M [pM [N0 k0]]].
    refine (Trunc_rec _ (pg (eta / M) (Rdiv_pos _ _ he pM) _ pe2)). intros [N1 k1].
    refine (tr (nat_max N0 N1; fun n hn => _)).
    pose proof (k0 n (leq_trans (leq_nat_max_l N0 N1) hn)).
    destruct (Rdist_lt_bounds _ _ _ (k1 n (leq_trans (leq_nat_max_r N0 N1) hn))) as [_ e1].
    pose proof (prob_mult_far P (f n) (g n) _ _ 1 M eta pM) as b.
    assert (e : (fun x => Rdist (f n x * 1) (f n x * g n x))
                = (fun x => Rdist (f n x) (f n x * g n x)))
      by (apply path_forall; intro x; rewrite Rmult_1_r; reflexivity).
    rewrite e in b.
    pose proof (measure_nonneg (mu := P) _
                  (measurable_far (f n) (fun x => f n x * g n x) _ (measurable_real_mult (f n) (g n))
                     eta)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  (** * 2. Almost-sure convergence in probability *)

  (** Convergence off a null event implies convergence in probability. *)
  Theorem converges_in_probability_of_as (f : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    (f0 : X -> R) `{!IsMeasurableMap f0} (N : X -> HProp) (mN : is_measurable N) (pN : P N = 0)
    (cv : forall x, ~ N x -> Un_cv (fun n => f n x) (f0 x))
    : converges_in_probability P f f0.
  Proof.
    intros eta he.
    pose (A := fun n => level_gt (fun x => Rdist (f n x) (f0 x)) eta).
    assert (mA : forall n, is_measurable (A n)) by (intro n; exact (measurable_far _ _ _ _ eta)).
    pose proof (measurable_compl N mN) as mC.
    assert (mB : forall n, is_measurable (A n ⊓ complement N))
      by (intro n; exact (measurable_meet _ _ (mA n) mC)).
    (* [P (A n) ≤ P (A n ⊓ Nᶜ)], as [P N = 0]. *)
    assert (le : forall n, P (A n) ≤ P (A n ⊓ complement N)).
    { intro n. refine (Rle_trans _ _ _ (measure_mono P _ _ (mA n)
                                         (measurable_join _ _ (mB n) mN) _) _).
      - intros x a. destruct (LEM (N x) _) as [y | y].
        + exact (tr (inr y)).
        + exact (tr (inl (a, y))).
      - pose proof (prob_join_le P _ _ (mB n) mN). rewrite pN in X0. linarith. }
    (* [P (A n ⊓ Nᶜ) → 0] by dominated convergence. *)
    assert (cB : Un_cv (fun n => P (A n ⊓ complement N)) 0).
    { refine (transport (fun g => Un_cv g 0)
                (path_forall _ _ (fun n => expectation_rind P _ (mB n))) _).
      refine (transport (Un_cv _) (expectation_const P 0) _).
      refine (dominated_convergence (pmeasure P) _ (fun n => measurable_rind _ (mB n))
                (fun _ => 0) _ (fun _ => 1) _).
      2: { intros n x. exact (rind_abs _ x). }
      intros x d hd. destruct (LEM (N x) _) as [y | y].
      - apply tr. exists O. intros n _.
        rewrite (rind_out _ x (fun b => snd b y)). unfold Rdist.
        assert (z : 0 - 0 = 0) by ring_paths. rewrite z, Rabs_R0. exact hd.
      - refine (Trunc_rec _ (cv x y eta he)). intros [M k]. apply tr. exists M. intros n hn.
        assert (na : ~ (A n ⊓ complement N) x)
          by (intros [a _]; exact (Rlt_not_le _ _ a (Rlt_le_incl _ _ (k n hn)))).
        rewrite (rind_out _ x na). unfold Rdist.
        assert (z : 0 - 0 = 0) by ring_paths. rewrite z, Rabs_R0. exact hd. }
    intros eps pe. refine (Trunc_rec _ (cB eps pe)). intros [M k]. apply tr. exists M.
    intros n hn. pose proof (k n hn) as kn. destruct (Rdist_lt_bounds _ _ _ kn) as [_ e1].
    pose proof (le n). pose proof (measure_nonneg (mu := P) _ (mA n)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

End SlutskyLaw.

(** * 3. Examples *)

(** A constant sequence converges in probability to its value. *)
Example converges_in_probability_const `{Univalence} `{ExcludedMiddle} {X : Type}
  `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f0 : X -> R)
  `{!IsMeasurableMap f0}
  : converges_in_probability P (fun _ => f0) f0.
Proof.
  refine (converges_in_probability_of_as P (fun _ => f0) f0 ⊥ measurable_bot measure_bot _).
  intros x _ eps pe. apply tr. exists O. intros n _. unfold Rdist.
  assert (z : f0 x - f0 x = 0) by ring_paths. rewrite z, Rabs_R0. exact pe.
Qed.
