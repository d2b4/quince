(** The variance of a sum of pairwise independent random variables. The
    expectation of a finite sum of integrable functions is the sum of
    their expectations. A product of two functions with integrable
    squares is integrable, as [|y z| ≤ y² + z²]. For square-integrable
    [f₀, f₁, ...], pairwise independent, the centred variables
    [cₖ = fₖ - E fₖ] have mean [0], and for [i ≠ j] they are independent,
    so [E (cᵢ cⱼ) = 0] (IndependentProduct). The square of
    [Σ_{k ≤ n} cₖ] is the square of [Σ_{k < n} cₖ] plus twice [cₙ] times
    it plus [cₙ²], so by induction the variance of [Σ_{k < n} fₖ] is
    [Σ_{k < n} Var fₖ].

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), section 2.2, Theorem 2.2.1 (p. 56),
    for the statement, under pairwise independence where Durrett asks
    only that the [fₖ] be uncorrelated.

    Contents:
    1. Finite sums
    2. Products of square-integrable functions
    3. The variance of a sum

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure Independence LebesgueExpectation
  MarkovIntegral IndependentSimple IndependentProduct.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section VarianceSum.

  (** * 1. Finite sums *)

  Lemma integrable_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (h : nat -> X -> R) (hi : forall k, IsIntegrable (pmeasure P) (h k))
    (n : nat)
    : IsIntegrable (pmeasure P) (fun x => sum_range (fun k => h k x) n).
  Proof.
    induction n as [| n IH]; [exact (integrable_zero (pmeasure P)) |].
    pose proof (hi n). exact (integrable_plus (pmeasure P) _ _).
  Qed.

  Lemma expectation_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (h : nat -> X -> R)
    (hi : forall k, IsIntegrable (pmeasure P) (h k)) (n : nat)
    : expectation P (fun x => sum_range (fun k => h k x) n)
      = sum_range (fun k => expectation P (h k)) n.
  Proof.
    induction n as [| n IH]; [exact (expectation_const P 0) |].
    pose proof (integrable_sum_range P h hi n). pose proof (hi n).
    exact (expectation_plus P _ _ @ ap (fun w => w + _) IH).
  Qed.

  (** * 2. Products of square-integrable functions *)

  Lemma integrable_product_squares `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (u v : X -> R) `{!IsMeasurableMap u} `{!IsMeasurableMap v}
    `{!IsIntegrable (pmeasure P) (fun x => u x * u x)}
    `{!IsIntegrable (pmeasure P) (fun x => v x * v x)}
    : IsIntegrable (pmeasure P) (fun x => u x * v x).
  Proof.
    refine (integrable_dominated (pmeasure P) _ (fun x => u x * u x + v x * v x) _). intros x.
    exact (Rle_trans _ _ _ (abs_mult_le_squares _ _) (Rle_abs _)).
  Qed.

  (** * 3. The variance of a sum *)

  Definition centered `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (k : nat) (x : X) : R := f k x - expectation P (f k).

  Example centered_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (k : nat) (x : X) : centered P f k x = f k x - expectation P (f k) := idpath.

  Lemma integrable_f `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (k : nat) : IsIntegrable (pmeasure P) (f k).
  Proof. pose proof (hm k). pose proof (hs k). exact (integrable_of_square P (f k)). Qed.

  Lemma measurable_centered `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
      (k : nat) : IsMeasurableMap (centered P f k).
  Proof. pose proof (hm k). exact (measurable_real_plus (f k) (fun _ => - expectation P (f k))). Qed.

  Lemma integrable_centered_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x)) (k : nat)
    : IsIntegrable (pmeasure P) (fun x => (centered P f) k x * (centered P f) k x).
  Proof. pose proof (hm k). pose proof (hs k). exact (integrable_square_shift P (f k) _). Qed.

  Lemma integrable_centered `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (k : nat) : IsIntegrable (pmeasure P) (centered P f k).
  Proof.
    pose proof (measurable_centered P f hm k). pose proof (integrable_centered_sq P f hm hs k).
    exact (integrable_of_square P (centered P f k)).
  Qed.

  Lemma expectation_centered `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (k : nat) : expectation P (centered P f k) = 0.
  Proof.
    pose proof (integrable_f P f hm hs k).
    unfold centered. rewrite (expectation_plus P (f k) (fun _ => - expectation P (f k))),
      (expectation_const P). cring_paths.
  Qed.

  Lemma expectation_centered_product `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j)) (i j : nat) (ij : i <> j)
    : expectation P (fun x => (centered P f) i x * (centered P f) j x) = 0.
  Proof.
    pose proof (integrable_centered P f hm hs i). pose proof (integrable_centered P f hm hs j).
    pose proof (independent_compose P (f i) (f j) (hind i j ij)
                  (fun y => y - expectation P (f i)) (fun y => y - expectation P (f j))) as hc.
    rewrite (snd (independent_product P (centered P f i) (centered P f j) hc)), (expectation_centered P f hm hs).
    cring_paths.
  Qed.

  Lemma centered_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x)) (n : nat) (x : X)
    : sum_range (fun k => f k x) n - expectation P (fun x => sum_range (fun k => f k x) n)
      = sum_range (fun k => (centered P f) k x) n.
  Proof.
    rewrite (expectation_sum_range P f (integrable_f P f hm hs) n). unfold centered.
    exact (sum_range_minus (fun k => f k x) (fun k => expectation P (f k)) n)^.
  Qed.

  Lemma integrable_centered_product `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x)) (i j : nat)
    : IsIntegrable (pmeasure P) (fun x => (centered P f) i x * (centered P f) j x).
  Proof.
    pose proof (measurable_centered P f hm i). pose proof (measurable_centered P f hm j).
    pose proof (integrable_centered_sq P f hm hs i). pose proof (integrable_centered_sq P f hm hs j).
    exact (integrable_product_squares P (centered P f i) (centered P f j)).
  Qed.

  Lemma cross_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R) (n k : nat) (x : X)
    : sum_range (fun j => (centered P f) k x * (centered P f) j x) n
      = (centered P f) k x * sum_range (fun j => (centered P f) j x) n.
  Proof. exact (sum_range_mult_l _ _ n)^. Qed.

  Lemma integrable_cross `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x)) (n k : nat)
    : IsIntegrable (pmeasure P) (fun x => (centered P f) k x * sum_range (fun j => (centered P f) j x) n).
  Proof.
    refine (transport (IsIntegrable (pmeasure P)) (path_forall _ _ (cross_sum P f n k)) _).
    exact (integrable_sum_range P _ (integrable_centered_product P f hm hs k) n).
  Qed.

  Lemma expectation_cross `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j)) (n k : nat) (hk : (n <= k)%nat)
    : expectation P (fun x => (centered P f) k x * sum_range (fun j => (centered P f) j x) n) = 0.
  Proof.
    rewrite <- (expectation_ext P _ _ (cross_sum P f n k)),
      (expectation_sum_range P _ (integrable_centered_product P f hm hs k) n).
    refine (fold_range_ext _ _ _ (fun _ : nat => 0) n _ @ sum_range_const 0 n @ _).
    2: cring_paths.
    intros j p. apply (expectation_centered_product P f hm hs hind). intros e. destruct e.
    exact (lt_irrefl _ (leq_trans p hk)).
  Qed.

  Lemma integrable_sum_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x)) (n : nat)
    : IsIntegrable (pmeasure P)
        (fun x => sum_range (fun k => (centered P f) k x) n * sum_range (fun k => (centered P f) k x) n).
  Proof.
    refine (transport (IsIntegrable (pmeasure P))
              (path_forall _ _ (fun x => (sum_range_mult_r _ (fun i => (centered P f) i x) n)^)) _).
    exact (integrable_sum_range P _ (fun i => (integrable_cross P f hm hs) n i) n).
  Qed.

  Lemma expectation_sum_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j)) (n : nat)
    : expectation P
        (fun x => sum_range (fun k => (centered P f) k x) n * sum_range (fun k => (centered P f) k x) n)
      = sum_range (fun k => expectation P (fun x => (centered P f) k x * (centered P f) k x)) n.
  Proof.
    induction n as [| n IH].
    - refine (expectation_ext P _ (fun _ => 0) (fun x => _) @ expectation_const P 0).
      change (@paths R (0 * 0) 0). cring_paths.
    - pose proof (integrable_sum_square P f hm hs n). pose proof (integrable_cross P f hm hs n n).
      pose proof (integrable_centered_sq P f hm hs n).
      assert (ee : forall x,
                 (sum_range (fun k => (centered P f) k x) n + (centered P f) n x)
                 * (sum_range (fun k => (centered P f) k x) n + (centered P f) n x)
                 = sum_range (fun k => (centered P f) k x) n * sum_range (fun k => (centered P f) k x) n
                   + (centered P f n x * sum_range (fun k => (centered P f) k x) n
                      + (centered P f) n x * sum_range (fun k => (centered P f) k x) n)
                   + (centered P f) n x * (centered P f) n x).
      { intros x. cring_paths. }
      rewrite (expectation_ext P _ _ ee).
      rewrite (expectation_plus P _ (fun x => (centered P f) n x * (centered P f) n x)),
        (expectation_plus P _ (fun x => (centered P f) n x * sum_range (fun k => (centered P f) k x) n
                                        + (centered P f) n x * sum_range (fun k => (centered P f) k x) n)),
        (expectation_plus P (fun x => (centered P f) n x * sum_range (fun k => (centered P f) k x) n)),
        (expectation_cross P f hm hs hind n n (leq_refl n)), IH.
      1: cbn [sum_range fold_range]; cring_paths.
      all: exact _.
  Qed.

  Theorem variance_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j)) (n : nat)
    : variance P (fun x => sum_range (fun k => f k x) n)
      = sum_range (fun k => variance P (f k)) n.
  Proof.
    unfold variance.
    rewrite (expectation_ext P _ _ (fun x => ap011 mult (centered_sum P f hm hs n x) (centered_sum P f hm hs n x))).
    exact (expectation_sum_square P f hm hs hind n).
  Qed.

End VarianceSum.
