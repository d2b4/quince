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

    Original; Durrett, *Probability: Theory and Examples*, section 2.2
    (Theorem 2.2.1), for the statement.

    Contents:
    1. Finite sums
    2. Products of square-integrable functions
    3. The variance of a sum

    Layer: Probability.
    Dependencies: IndependentProduct, IndependentSimple, MarkovIntegral,
    LebesgueExpectation, Independence, ProbabilityMeasure; Measure
    IntegralLinear, Integrable, MeasurableReal, Measure, ExtendedReal,
    Borel, MeasurableMap, SigmaAlgebra; Numbers Linarith; Reals Axioms,
    Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, OrderedRing, RangeSum; HoTT Basics,
    Types, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure Independence LebesgueExpectation
  MarkovIntegral IndependentSimple IndependentProduct.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

Section VarianceSum.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 1. Finite sums *)

  Lemma integrable_sum_range (h : nat -> X -> R) (hi : forall k, IsIntegrable (pmeasure P) (h k))
    (n : nat)
    : IsIntegrable (pmeasure P) (fun x => sum_range (fun k => h k x) n).
  Proof.
    induction n as [| n IH]; [exact (integrable_zero (pmeasure P)) |].
    pose proof (hi n). exact (integrable_plus (pmeasure P) _ _).
  Qed.

  Lemma expectation_sum_range (h : nat -> X -> R)
    (hi : forall k, IsIntegrable (pmeasure P) (h k)) (n : nat)
    : expectation P (fun x => sum_range (fun k => h k x) n)
      = sum_range (fun k => expectation P (h k)) n.
  Proof.
    induction n as [| n IH]; [exact (expectation_const P 0) |].
    pose proof (integrable_sum_range h hi n). pose proof (hi n).
    exact (expectation_plus P _ _ @ ap (fun w => w + _) IH).
  Qed.

  (** * 2. Products of square-integrable functions *)

  Lemma abs_mult_le_squares (y z : R) : Rabs (y * z) ≤ y * y + z * z.
  Proof.
    rewrite Rabs_mult.
    assert (sy : Rabs y * Rabs y = y * y).
    { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr y)). }
    assert (sz : Rabs z * Rabs z = z * z).
    { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr z)). }
    pose proof (Rle_0_sqr (Rabs y - Rabs z)) as q.
    assert (e : (Rabs y - Rabs z) * (Rabs y - Rabs z)
                = Rabs y * Rabs y - (Rabs y * Rabs z + Rabs y * Rabs z) + Rabs z * Rabs z)
      by ring_paths.
    rewrite e, sy, sz in q.
    pose proof (Rmult_le_pos _ _ (Rabs_pos y) (Rabs_pos z)). linarith.
  Qed.

  Lemma integrable_product_squares (u v : X -> R) `{!IsMeasurableMap u} `{!IsMeasurableMap v}
    `{!IsIntegrable (pmeasure P) (fun x => u x * u x)}
    `{!IsIntegrable (pmeasure P) (fun x => v x * v x)}
    : IsIntegrable (pmeasure P) (fun x => u x * v x).
  Proof.
    refine (integrable_dominated (pmeasure P) _ (fun x => u x * u x + v x * v x) _). intros x.
    exact (Rle_trans _ _ _ (abs_mult_le_squares _ _) (Rle_abs _)).
  Qed.

  (** * 3. The variance of a sum *)

  Context (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j)).

  Definition centered (k : nat) (x : X) : R := f k x - expectation P (f k).

  Example centered_at (k : nat) (x : X) : centered k x = f k x - expectation P (f k) := idpath.

  Lemma integrable_f (k : nat) : IsIntegrable (pmeasure P) (f k).
  Proof. pose proof (hm k). pose proof (hs k). exact (integrable_of_square P (f k)). Qed.

  Lemma measurable_centered (k : nat) : IsMeasurableMap (centered k).
  Proof. pose proof (hm k). exact (measurable_real_plus (f k) (fun _ => - expectation P (f k))). Qed.

  Lemma integrable_centered_sq (k : nat)
    : IsIntegrable (pmeasure P) (fun x => centered k x * centered k x).
  Proof. pose proof (hm k). pose proof (hs k). exact (integrable_square_shift P (f k) _). Qed.

  Lemma integrable_centered (k : nat) : IsIntegrable (pmeasure P) (centered k).
  Proof.
    pose proof (measurable_centered k). pose proof (integrable_centered_sq k).
    exact (integrable_of_square P (centered k)).
  Qed.

  Lemma expectation_centered (k : nat) : expectation P (centered k) = 0.
  Proof.
    pose proof (integrable_f k).
    unfold centered. rewrite (expectation_plus P (f k) (fun _ => - expectation P (f k))),
      (expectation_const P). ring_paths.
  Qed.

  Lemma expectation_centered_product (i j : nat) (ij : i <> j)
    : expectation P (fun x => centered i x * centered j x) = 0.
  Proof.
    pose proof (integrable_centered i). pose proof (integrable_centered j).
    pose proof (independent_compose P (f i) (f j) (hind i j ij)
                  (fun y => y - expectation P (f i)) (fun y => y - expectation P (f j))) as hc.
    rewrite (snd (independent_product P (centered i) (centered j) hc)), expectation_centered.
    ring_paths.
  Qed.

  Lemma centered_sum (n : nat) (x : X)
    : sum_range (fun k => f k x) n - expectation P (fun x => sum_range (fun k => f k x) n)
      = sum_range (fun k => centered k x) n.
  Proof.
    rewrite (expectation_sum_range f integrable_f n). unfold centered.
    exact (sum_range_minus (fun k => f k x) (fun k => expectation P (f k)) n)^.
  Qed.

  Lemma integrable_centered_product (i j : nat)
    : IsIntegrable (pmeasure P) (fun x => centered i x * centered j x).
  Proof.
    pose proof (measurable_centered i). pose proof (measurable_centered j).
    pose proof (integrable_centered_sq i). pose proof (integrable_centered_sq j).
    exact (integrable_product_squares (centered i) (centered j)).
  Qed.

  Lemma cross_sum (n k : nat) (x : X)
    : sum_range (fun j => centered k x * centered j x) n
      = centered k x * sum_range (fun j => centered j x) n.
  Proof. exact (sum_range_mult_l _ _ n)^. Qed.

  Lemma integrable_cross (n k : nat)
    : IsIntegrable (pmeasure P) (fun x => centered k x * sum_range (fun j => centered j x) n).
  Proof.
    refine (transport (IsIntegrable (pmeasure P)) (path_forall _ _ (cross_sum n k)) _).
    exact (integrable_sum_range _ (integrable_centered_product k) n).
  Qed.

  Lemma expectation_cross (n k : nat) (hk : (n <= k)%nat)
    : expectation P (fun x => centered k x * sum_range (fun j => centered j x) n) = 0.
  Proof.
    rewrite <- (expectation_ext P _ _ (cross_sum n k)),
      (expectation_sum_range _ (integrable_centered_product k) n).
    refine (fold_range_ext _ _ _ (fun _ : nat => 0) n _ @ sum_range_const 0 n @ _).
    2: ring_paths.
    intros j p. apply expectation_centered_product. intros e. destruct e.
    exact (lt_irrefl _ (leq_trans p hk)).
  Qed.

  Lemma integrable_sum_square (n : nat)
    : IsIntegrable (pmeasure P)
        (fun x => sum_range (fun k => centered k x) n * sum_range (fun k => centered k x) n).
  Proof.
    refine (transport (IsIntegrable (pmeasure P))
              (path_forall _ _ (fun x => (sum_range_mult_r _ (fun i => centered i x) n)^)) _).
    exact (integrable_sum_range _ (fun i => integrable_cross n i) n).
  Qed.

  Lemma expectation_sum_square (n : nat)
    : expectation P
        (fun x => sum_range (fun k => centered k x) n * sum_range (fun k => centered k x) n)
      = sum_range (fun k => expectation P (fun x => centered k x * centered k x)) n.
  Proof.
    induction n as [| n IH].
    - refine (expectation_ext P _ (fun _ => 0) (fun x => _) @ expectation_const P 0).
      change (@paths R (0 * 0) 0). ring_paths.
    - pose proof (integrable_sum_square n). pose proof (integrable_cross n n).
      pose proof (integrable_centered_sq n).
      assert (ee : forall x,
                 (sum_range (fun k => centered k x) n + centered n x)
                 * (sum_range (fun k => centered k x) n + centered n x)
                 = sum_range (fun k => centered k x) n * sum_range (fun k => centered k x) n
                   + (centered n x * sum_range (fun k => centered k x) n
                      + centered n x * sum_range (fun k => centered k x) n)
                   + centered n x * centered n x).
      { intros x. ring_paths. }
      rewrite (expectation_ext P _ _ ee).
      rewrite (expectation_plus P _ (fun x => centered n x * centered n x)),
        (expectation_plus P _ (fun x => centered n x * sum_range (fun k => centered k x) n
                                        + centered n x * sum_range (fun k => centered k x) n)),
        (expectation_plus P (fun x => centered n x * sum_range (fun k => centered k x) n)),
        (expectation_cross n n (leq_refl n)), IH.
      1: cbn [sum_range fold_range]; ring_paths.
      all: exact _.
  Qed.

  Theorem variance_sum (n : nat)
    : variance P (fun x => sum_range (fun k => f k x) n)
      = sum_range (fun k => variance P (f k)) n.
  Proof.
    unfold variance.
    rewrite (expectation_ext P _ _ (fun x => ap011 mult (centered_sum n x) (centered_sum n x))).
    exact (expectation_sum_square n).
  Qed.

End VarianceSum.
