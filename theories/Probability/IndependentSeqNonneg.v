(** Expectations of products of independent non-negative variables.
    For an independent sequence [g] of integrable random variables with
    [g k ≥ 0] for [k < N], [Π_{k<N} g k] is integrable with
    [E Π_{k<N} g k = Π_{k<N} E (g k)]. The products of the simple
    approximants of the [g k] increase to [Π_{k<N} g k], and their
    expectations are [Π_{k<N} E] of the approximants
    (IndependentSeqSimple), which tend to [Π_{k<N} E (g k)]; monotone
    convergence gives the product, as IndependentNonneg does for two
    factors. No σ-algebra is generated, so nothing here needs countable
    choice.

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), Theorem 2.1.13 (p. 49), case (a),
    for the statement, with every [g k] integrable added, so that the
    expectation of the product is finite; Durrett's case (a) asks no
    integrability, its expectations possibly infinite.

    Contents:
    1. Measurability of products
    2. The integral of a product of non-negative variables
    3. Products of non-negative variables

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
 RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Sequences LimitAlgebra InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries Measure MeasurableReal MeasurableExtended SimpleFunction SimpleApproximation
  Integral IntegralAdditive IntegralScaling Integrable IntegralLinear ExtendedIncreasing
  ExtendedLimits ExtendedToReal SimpleDense.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSimple IndependentNonneg IndependentSeqSimple.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Measurability of products *)

Lemma measurable_prod_range `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X}
  (g : nat -> X -> R) (hm : forall k, IsMeasurableMap (g k)) (N : nat)
  : IsMeasurableMap (fun x => prod_range (fun k => g k x) N).
Proof.
  induction N as [| N IH]; [exact (measurable_real_const 1) |].
  exact (measurable_real_mult (fun x => prod_range (fun k => g k x) N) (g N)).
Qed.

(** * 2. The integral of a product of non-negative variables *)

Section NonNeg.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (g : nat -> X -> R) (N : nat)
    (hpos : forall k, (k < N)%nat -> forall x, 0 ≤ g k x).

  (** The product of the approximants of index [m]. *)
  Local Notation aprod m x := (prod_range (fun k => approx (of_real (g k x)) m) N).

  Lemma isrep_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : merely (IsSrep (fun y => approx (of_real y) m)).
  Proof.
    pose proof (approx_real_rep m) as r. strip_truncations. destruct r as [l [ml el]].
    exact (tr (l; (ml, fun y => (el y)^))).
  Qed.

  Lemma integrable_aprod `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (g k))
      (m : nat) : IsIntegrable (pmeasure P) (fun x => aprod m x).
  Proof.
    pose proof (isrep_approx m) as r. revert r. apply Trunc_rec. intros r.
    exact (integrable_sprod P g hm (fun _ y => approx (of_real y) m) N (fun k _ => r)).
  Qed.

  Lemma expectation_aprod `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (g k))
      (hi : IndependentRVSeq P g) (m : nat)
    : expectation P (fun x => aprod m x)
      = prod_range (fun k => expectation P (fun x => approx (of_real (g k x)) m)) N.
  Proof.
    pose proof (isrep_approx m) as r. strip_truncations.
    exact (expectation_sprod P g hm hi (fun _ y => approx (of_real y) m) N (fun k _ => r)).
  Qed.

  Lemma expectation_approx_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (g k))
      (k m : nat)
    : expectation P (fun x => approx (of_real (g k x)) m)
      ≤ expectation P (fun x => approx (of_real (g k x)) (S m)).
  Proof.
    pose proof (isrep_approx m) as r. pose proof (isrep_approx (S m)) as r'.
    strip_truncations.
    pose proof (integrable_isrep P g hm _ r k). pose proof (integrable_isrep P g hm _ r' k).
    exact (expectation_mono P _ _ (fun x => approx_succ (of_real (g k x)) m)).
  Qed.

  Theorem lintegral_prod_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (g k))
      (hi : IndependentRVSeq P g) (hint : forall k, IsIntegrable (pmeasure P) (g k))
    : lintegral (pmeasure P) (fun x => of_real (prod_range (fun k => g k x) N))
      = of_real (prod_range (fun k => expectation P (g k)) N).
  Proof.
    assert (hu : forall m x, 0 ≤ aprod m x)
      by (intros m x; exact (prod_range_nonneg _ (fun k => approx_nonneg _ m) N)).
    assert (inc : forall m x, aprod m x ≤ aprod (S m) x)
      by (intros m x; exact (prod_range_le _ _ (fun k => approx_nonneg _ m)
                               (fun k => approx_succ _ m) N)).
    assert (e : forall x, of_real (prod_range (fun k => g k x) N)
                          = sup_seq (fun m => of_real (aprod m x))).
    { intros x. refine (sup_seq_of_is_sup _ _ _)^.
      exact (is_sup_of_real_cv _ (fun m => hu m x) (fun m => inc m x) _
               (cv_prod_range (fun k m => approx (of_real (g k x)) m) (fun k => g k x) N
                  (fun k lt => approx_real_cv _ (hpos k lt x)))). }
    rewrite (lintegral_ext (pmeasure P) _ _ e).
    assert (mu' : forall m, IsMeasurableMap (fun x => of_real (aprod m x))).
    { intros m. pose proof (integrable_aprod hm m). exact _. }
    rewrite (lintegral_sup_seq (pmeasure P) _ mu' (fun m x => of_real_le _ _ (inc m x))).
    pose proof (integrable_aprod hm).
    rewrite (path_forall _ _ (fun m => lintegral_integral (pmeasure P) _ (hu m))).
    rewrite (path_forall _ _ (fun m => ap of_real (expectation_aprod hm hi m))).
    apply sup_seq_of_is_sup.
    assert (hE : forall k m, 0 ≤ expectation P (fun x => approx (of_real (g k x)) m))
      by (intros k m; exact (expectation_nonneg P _ (fun x => approx_nonneg _ m))).
    refine (is_sup_of_real_cv _ _ _ _ (cv_prod_range _ _ N (fun k lt => _))).
    - intros m. exact (prod_range_nonneg _ (fun k => hE k m) N).
    - intros m. exact (prod_range_le _ _ (fun k => hE k m) (fun k => (expectation_approx_succ hm) k m) N).
    - exact (expectation_approx_cv P (g k) (hpos k lt)).
  Qed.

End NonNeg.
(** * 3. Products of non-negative variables *)

Section NonNegProduct.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (N : nat).

  Lemma expectation_prod_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (g : nat -> X -> R) (hm : forall k, IsMeasurableMap (g k))
    (hi : IndependentRVSeq P g) (hint : forall k, IsIntegrable (pmeasure P) (g k))
    (hpos : forall k, (k < N)%nat -> forall x, 0 ≤ g k x)
    : IsIntegrable (pmeasure P) (fun x => prod_range (fun k => g k x) N)
      * (expectation P (fun x => prod_range (fun k => g k x) N)
         = prod_range (fun k => expectation P (g k)) N).
  Proof.
    pose proof (measurable_prod_range g hm N).
    assert (hp : forall x, 0 ≤ prod_range (fun k => g k x) N)
      by (intros x; exact (prod_range_nonneg_lt _ N (fun k lt => hpos k lt x))).
    pose proof (lintegral_prod_nonneg P g N hpos hm hi hint) as e.
    split.
    - split; [exact _ |].
      rewrite (lintegral_ext (pmeasure P) _ (fun x => of_real (prod_range (fun k => g k x) N))
                 (fun x => ap of_real (Rabs_pos_eq _ (hp x)))).
      rewrite e. exact (of_real_ne_infty _).
    - unfold expectation at 1. rewrite (integral_nonneg_eq (pmeasure P) _ hp), e.
      exact (to_real_of_real _ (prod_range_nonneg_lt _ N
                                  (fun k lt => expectation_nonneg P _ (hpos k lt)))).
  Qed.
End NonNegProduct.
