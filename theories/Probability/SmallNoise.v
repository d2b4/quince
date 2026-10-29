(** Square-summable noise is eventually small. Let [Yₙ] be square
    integrable with [Σ E Yₙ² = l]. With the thresholds [αₙ → 0] of
    [Analysis/SeriesThresholds] for the series [Σ E Yₙ²], Chebyshev's
    inequality gives [P (Yₙ² ≥ αₙ²) ≤ E Yₙ² / αₙ²], whose partial sums
    are at most [2 √l]; by the first Borel-Cantelli lemma, almost surely
    [|Yₙ| ≤ αₙ] from some index on. Example: the event at a point.

    Re-proved from FormalML QLearn/Dvoretzky ([DS_Dvor_11_12_Y_fun],
    [DS_Dvor_11_12_Y]; lines 1522-1615 read; Koundinya Vajjha, Avraham
    Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML
    project).
    Changes: the thresholds explicit rather than chosen; the bound
    [|Yₙ| ≤ αₙ] rather than [|Yₙ| ≤ max (αₙ, aₙ)], the maximum taken
    where it is used; the probabilities' partial sums bounded rather
    than summed; Markov's inequality on [Yₙ²] in place of Chebyshev's
    for mean zero.

    Contents:
    1. The events
    2. Eventually below the thresholds

    Layer: Probability.
    Dependencies: NullEvents, BorelCantelli, MarkovIntegral,
    LebesgueExpectation, ProbabilityMeasure; Measure ExtendedArith, L2Inner,
    LpIntegrable, AlmostEverywhere, SimpleFunction, MeasurableReal, Measure,
    ExtendedReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    SeriesThresholds, AbsoluteSeries, Series, Sequences, InfiniteProduct,
    Sqrt; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets, RangeSum, OrderedSquares; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
 RangeSum OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import InfiniteProduct Sqrt Sequences Series AbsoluteSeries SeriesThresholds.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal Measure MeasurableReal SimpleFunction AlmostEverywhere LpIntegrable
  L2Inner.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  BorelCantelli NullEvents.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The events *)

Section Noise.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Y : nat -> X -> R) `{hY : forall n, IsLp (pmeasure P) 2 (Y n)}
    (l : R) (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Y n) (Y n)) l).

  Local Notation alpha := (threshold (fun n => l2_inner (pmeasure P) (Y n) (Y n)) l).

  (** The event [Yₙ² ≥ αₙ²]. *)
  Definition noise_event (n : nat) : X -> HProp := ge_event (fun x => Y n x * Y n x) (alpha n * alpha n).

  Example noise_event_at (n : nat) (x : X)
    : noise_event n x = Build_HProp (alpha n * alpha n ≤ Y n x * Y n x) := idpath.

  Lemma measurable_noise_event (n : nat) : is_measurable (noise_event n).
  Proof. exact (measurable_ge_event (fun x => Y n x * Y n x) _). Qed.

  Lemma noise_event_le (n : nat)
    : P (noise_event n) ≤ l2_inner (pmeasure P) (Y n) (Y n) / (alpha n * alpha n).
  Proof.
    pose proof (threshold_pos (fun n => l2_inner (pmeasure P) (Y n) (Y n)) l n) as a0.
    assert (pa : 0 < alpha n * alpha n) by exact (Rmult_lt_0_compat _ _ a0 a0).
    pose proof (markov P (fun x => Y n x * Y n x) (fun x => Rle_0_sqr _) (noise_event n)
                  (measurable_noise_event n) (alpha n * alpha n) (fun x e => e)) as m.
    change (expectation P (fun x => Y n x * Y n x)) with (l2_inner (pmeasure P) (Y n) (Y n)) in m.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pa)) m) as m2.
    refine (Rle_rewrite_l _ m2). field_paths. exact (Rlt_Req_neq' _ a0).
  Qed.

  (** * 2. Eventually below the thresholds *)

  Theorem noise_small
    : ae (pmeasure P) (fun x => merely {N : nat & forall n, (N <= n)%nat -> Rabs (Y n x) ≤ alpha n}).
  Proof.
    pose proof (fun n => l2_inner_self_nonneg (pmeasure P) (Y n)) as q0.
    assert (hB : forall N, sum_range (fun k => P (noise_event k)) N ≤ 2 * sqrt l).
    { intros N. refine (Rle_trans _ _ _ (sum_range_le _ _ N (fun i _ => noise_event_le i)) _).
      set (q := fun n => l2_inner (pmeasure P) (Y n) (Y n)) in *.
      exact (threshold_sum_bound q q0 l hs N). }
    pose proof (limsup_null_bounded P noise_event measurable_noise_event _ hB) as z.
    refine (Build_ae _ (limsup_event noise_event) (measurable_limsup noise_event measurable_noise_event)
              _ (fun x hx => _)).
    - rewrite (pmeasure_at P), z. exact of_real_zero.
    - pose proof (eventually_not noise_event x hx) as w. strip_truncations. destruct w as [m hm].
      apply tr. exists m. intros k hk. specialize (hm k hk).
      destruct (Rle_lt_dec (Rabs (Y k x)) (alpha k)) as [c | c]; [exact c |].
      destruct hm. change (alpha k * alpha k ≤ Y k x * Y k x).
      rewrite <- ((Rabs_mult (Y k x) (Y k x))^ @ Rabs_pos_eq _ (Rle_0_sqr (Y k x))).
      pose proof (Rlt_le_incl _ _ (threshold_pos (fun n => l2_inner (pmeasure P) (Y n) (Y n)) l k)) as a0.
      exact (mult_le_both _ _ _ _ a0 a0 (Rlt_le_incl _ _ c) (Rlt_le_incl _ _ c)).
  Qed.
End Noise.
