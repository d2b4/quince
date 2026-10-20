(** The Robbins-Siegmund lemma with deterministic perturbations, in
    integral form. On a probability space with a filtration [F], let
    [V] and [Z] be non-negative adapted integrable processes and [c] a
    non-negative sequence with bounded partial sums, such that on every
    set [A] of [F t], [∫_A V (t+1) ≤ ∫_A (V t - Z t + c t)], that is
    [E (V (t+1) | F t) ≤ V t - Z t + c t]. Then almost surely [V t]
    converges and [Σ Z t] is finite.

    The proof: [W t = Σ_{k<t} c k - V t - Σ_{k<t} Z k] is a submartingale,
    and [E |W t| ≤ 2 C + E V 0] when [Σ c ≤ C], since the expectations of
    [V t + Σ_{k<t} Z k] grow by at most [c t] a step. By the martingale
    convergence theorem [W t] converges almost surely; along a path where
    it does, [Σ_{k<t} c k] converges, being increasing and bounded, so
    [V t + Σ_{k<t} Z k] converges, so the increasing [Σ_{k<t} Z k] is
    bounded and converges, and so does [V t]. A corollary: when also
    [Z t ≥ a t V t] with [Σ a] divergent, [V t → 0] almost surely.

    Original; Robbins and Siegmund, "A convergence theorem for non
    negative almost supermartingales and some applications" (1971), for
    the statement, here with deterministic perturbations and no
    multiplicative factor.

    The real analysis along a path is [Analysis/RobbinsSiegmundPath].

    Contents:
    1. The submartingale
    2. Convergence

    Layer: Probability.
    Dependencies: Filtration, Martingale, MartingaleConvergence,
    ProbabilityMeasure, LebesgueExpectation, VarianceSum; Measure
    SigmaAlgebra, MeasurableMap, Borel, ExtendedSeries, ExtendedReal, Measure,
    MeasurableReal, Integral, Integrable, IntegralLinear,
    DominatedConvergence, IndicatorReal, IntegrableSets, AlmostEverywhere;
    Analysis Sequences, Series, LimitAlgebra, ProductDivergent,
    RobbinsSiegmundPath; Reals Axioms, Ring, Order, Inequalities, Abs,
    Sum; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, OrderedRing, HPropLattice, Subsets,
    RangeSum; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing HPropLattice Subsets
  RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Sum.
From Quince.Analysis Require Import Sequences Series LimitAlgebra ProductDivergent RobbinsSiegmundPath.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure MeasurableReal
  Integral Integrable IntegralLinear DominatedConvergence IndicatorReal IntegrableSets
  AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation VarianceSum
  Filtration Martingale MartingaleConvergence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The submartingale *)

Section RobbinsSiegmund.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
    (V Z : nat -> X -> R) `{!IsProcess (pmeasure P) F V} `{!IsProcess (pmeasure P) F Z}
    (hV : forall t x, 0 ≤ V t x) (hZ : forall t x, 0 ≤ Z t x)
    (c : nat -> R) (hc : forall t, 0 ≤ c t) (C : R) (hC : forall t, sum_range c t ≤ C)
    (hstep : forall t A, F t A
             -> sint (pmeasure P) A (V (S t)) ≤ sint (pmeasure P) A (fun x => V t x - Z t x + c t)).

  Local Notation mu := (pmeasure P).

  (** [Σ_{k<t} Z k]. *)
  Definition rs_zsum (t : nat) (x : X) : R := sum_range (fun k => Z k x) t.

  Example rs_zsum_one (x : X) : rs_zsum 1 x = 0 + Z 0%nat x := idpath.

  (** [W t = Σ_{k<t} c k - V t - Σ_{k<t} Z k]. *)
  Definition rs_sub (t : nat) (x : X) : R := sum_range c t - V t x - rs_zsum t x.

  Example rs_sub_zero (x : X) : rs_sub 0 x = 0 - V 0%nat x - 0 := idpath.

  Lemma sint_plus (A : X -> HProp) (mA : is_measurable A) (f g : X -> R)
    `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    : sint mu A (fun x => f x + g x) = sint mu A f + sint mu A g.
  Proof.
    pose proof (integrable_mult_rind mu f A mA). pose proof (integrable_mult_rind mu g A mA).
    unfold sint. rewrite <- integral_plus; try exact _. apply ap, path_forall. intros x.
    ring_paths.
  Qed.

  Lemma measurable_zsum (t : nat) : @IsMeasurableMap X R (F t) _ (rs_zsum t).
  Proof.
    induction t as [| t IH].
    - exact (measurable_real_const (H1 := F 0%nat) 0).
    - exact (measurable_real_plus (H1 := F (S t)) (rs_zsum t) (Z t)
               (IsMeasurableMap0 := measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ IH)
               (IsMeasurableMap1 := measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _
                                      (process_adapted mu F (Y := Z) t))).
  Qed.

  Global Instance integrable_zsum (t : nat) : IsIntegrable mu (rs_zsum t).
  Proof. exact (integrable_sum_range P Z (fun k => _) t). Qed.

  Global Instance isprocess_rs_sub : IsProcess mu F rs_sub.
  Proof.
    constructor.
    - intros t.
      pose proof (measurable_real_opp (H1 := F t) (IsMeasurableMap0 := process_adapted mu F (Y := V) t) (V t)).
      pose proof (measurable_real_opp (H1 := F t) (IsMeasurableMap0 := measurable_zsum t)
                    (rs_zsum t)).
      exact (measurable_real_plus (H1 := F t) _ _
               (IsMeasurableMap0 := measurable_real_plus (H1 := F t) _ _
                                      (IsMeasurableMap0 := measurable_real_const (H1 := F t) _))).
    - intros t. unfold rs_sub. exact _.
  Qed.

  Global Instance issubmartingale_rs_sub : IsSubMartingale mu F rs_sub.
  Proof.
    constructor; [exact _ |]. intros t A a. pose proof (filtration_sub t A a) as mA.
    pose proof (hstep t A a) as h.
    assert (e : rs_sub (S t) = fun x => (rs_sub t x + (V t x - Z t x + c t)) + - V (S t) x).
    { apply path_forall. intros x. unfold rs_sub, rs_zsum. cbn. ring_paths. }
    rewrite e, (sint_plus A mA), (sint_plus A mA), (sint_neg mu A); try exact _. linarith.
  Qed.

  (** The expectations of [V t + Σ_{k<t} Z k] grow by at most [c t] a step. *)
  Lemma rs_expectation_le (t : nat)
    : integral mu (fun x => V t x + rs_zsum t x) ≤ integral mu (V 0%nat) + sum_range c t.
  Proof.
    induction t as [| t IH].
    - assert (e : (fun x => V 0%nat x + rs_zsum 0 x) = V 0%nat).
      { apply path_forall. intros x. change (V 0%nat x + 0 = V 0%nat x). ring_paths. }
      rewrite e. change (integral mu (V 0%nat) ≤ integral mu (V 0%nat) + 0). linarith.
    - pose proof (hstep t ⊤ (@measurable_top _ _ (filtration_sigma t))) as h.
      rewrite !sint_top in h.
      assert (e : (fun x => V (S t) x + rs_zsum (S t) x)
                  = fun x => V (S t) x + (rs_zsum t x + Z t x)).
      { apply path_forall. intros x. reflexivity. }
      rewrite e, !integral_plus in *; try exact _.
      rewrite integral_opp in h. pose proof (expectation_const P (c t)) as ec.
      change (integral mu (fun _ => c t) = c t) in ec. rewrite ec in h.
      change (sum_range c (S t)) with (sum_range c t + c t). linarith.
  Qed.

  Lemma rs_sub_abs_bound (t : nat)
    : integral mu (fun x => Rabs (rs_sub t x)) ≤ C + C + integral mu (V 0%nat).
  Proof.
    pose proof (rs_expectation_le t) as h. pose proof (hC t).
    assert (b : forall x, Rabs (rs_sub t x) ≤ sum_range c t + (V t x + rs_zsum t x)).
    { intros x. unfold rs_sub.
      pose proof (sum_range_nonneg c t (fun i _ => hc i)).
      pose proof (sum_range_nonneg (fun k => Z k x) t (fun i _ => hZ i x)).
      pose proof (hV t x). change (sum_range (fun k => Z k x) t) with (rs_zsum t x) in *.
      apply Rabs_le; linarith. }
    refine (Rle_trans _ _ _ (integral_mono mu _ _ b) _).
    rewrite integral_plus; try exact _. pose proof (expectation_const P (sum_range c t)) as ec.
    change (integral mu (fun _ => sum_range c t) = sum_range c t) in ec. rewrite ec. linarith.
  Qed.

  (** * 2. Convergence *)

  (** The Robbins-Siegmund lemma: almost surely [V t] converges and
      [Σ Z t] is finite. *)
  Theorem robbins_siegmund
    : ae mu (fun x => ({l : R & Un_cv (fun t => V t x) l}
                       * {s : R & infinite_sum (fun t => Z t x) s})%type).
  Proof.
    destruct (martingale_convergence mu (fun U => of_real_ne_infty (P U)) F rs_sub
                (C + C + integral mu (V 0%nat)) rs_sub_abs_bound) as [L [_ a]].
    refine (ae_mono mu _ _ (fun x h => _) a).
    exact (rs_path (fun t => V t x) (fun t => Z t x) c (fun t => hV t x) (fun t => hZ t x) hc C hC
             (L x) h).
  Qed.

  (** When also [Z t ≥ a t V t] for weights [a] of divergent sum,
      [V t → 0] almost surely. *)
  Corollary robbins_siegmund_zero (a : nat -> R) (ha : forall t, 0 ≤ a t)
    (hdiv : cv_infty (sum_range a)) (hZa : forall t x, a t * V t x ≤ Z t x)
    : ae mu (fun x => Un_cv (fun t => V t x) 0).
  Proof.
    refine (ae_mono mu _ _ (fun x h => _) robbins_siegmund).
    destruct h as [[l hl] [s hs]].
    pose proof (Un_cv_bounded _ _ hs) as hb. strip_truncations. destruct hb as [M [_ hM]].
    assert (hB : forall t, sum_range (fun k => a k * V k x) t ≤ M).
    { intros t. pose proof (hM t) as m. pose proof (Rle_abs (sum_f_R0 (fun k => Z k x) t)).
      change (sum_f_R0 (fun k => Z k x) t) with (sum_range (fun k => Z k x) t + Z t x) in *.
      pose proof (sum_range_le (fun k => a k * V k x) (fun k => Z k x) t (fun i _ => hZa i x)).
      pose proof (hZ t x). linarith. }
    rewrite <- (rs_path_zero (fun t => V t x) a (fun t => hV t x) ha l M hl hB hdiv). exact hl.
  Qed.

End RobbinsSiegmund.
