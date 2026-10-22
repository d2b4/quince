(** The central limit theorem by Stein's method. Let [X 0, X 1, ...]
    be independent random variables with [E Xₖ = 0], [E Xₖ² = 1] and
    [E |Xₖ|³ ≤ β], and [W = (X 0 + ... + X (n-1)) / √n]. For a bounded
    [h] with a derivative bounded by [H₁], and [c] the expectation of
    [h] under the standard normal law,
    [|E h (W) - c| ≤ 3 (2 (H + |c|) + H₁) (1 + β / 2) / √n]
    ([clt_bound]); so [E h (W)] tends to [c] ([central_limit]).

    The bounded solution [f] of [f' (w) - w f (w) = h (w) - c]
    (SteinBound) turns [E h (W) - c] into [E [f' (W) - W f (W)]].
    With [Wᵢ] the sum without [Xᵢ], divided by [√n], independent of
    [Xᵢ] (IndependentLeaveOut), [E [Xᵢ f (W)]] is
    [E [Xᵢ r] + E [Xᵢ] E f (Wᵢ) + E [Xᵢ²] E f' (Wᵢ) / √n], where
    [|r| ≤ |f''| Xᵢ² / (2 n)] by Taylor's bound (DerivativeBound); and
    [|E f' (W) - E f' (Wᵢ)| ≤ |f''| E |Xᵢ| / √n] with [E |Xᵢ| ≤ 1].
    Summing over [i], [E [W f (W)]] is within
    [|f''| (1 + β / 2) / √n] of [E f' (W)] ([stein_step]).

    The theorem is proved against test functions with a bounded
    derivative, not every bounded continuous one, so it gives
    [E h (W) → c] for those test functions only.

    Original, following Ross, Fundamentals of Stein's method,
    Probability Surveys 8 (2011), arXiv 1109.1880v1, Theorem 3.2 with
    Lemmas 3.3 and 3.4 (pages 10 and 11), in the third-moment form the
    remark after Theorem 3.2 (page 10) mentions; the variables need
    not be identically distributed.

    Contents:
    1. The normalised sum and its leave-out sums
    2. One term
    3. Stein's step
    4. The bound and the limit
    5. Examples

    Layer: Probability.
    Dependencies: SteinBound, IndependentLeaveOut, IndependentSimple,
    IndependentProduct, Independence, LebesgueExpectation,
    ProbabilityMeasure, VarianceSum, Density, NormalDensity; Measure
    MeasurableReal, MeasurableMap, Integrable, Borel, SigmaAlgebra;
    Analysis Sqrt, Sequences, Continuity, Derivatives,
    DerivativeBound, AbsoluteSeries, LimitAlgebra, LimitOrder,
    SeriesThresholds; Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, MinMax, Archimedean; Numbers Linarith;
    Hierarchy Operations, Notations, Orders, OrderedRing, RangeSum;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core,
    Projective.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core Projective.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist MinMax
  Archimedean.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Analysis Require Import Sequences Continuity Derivatives Sqrt DerivativeBound
  AbsoluteSeries LimitAlgebra LimitOrder SeriesThresholds.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSimple IndependentProduct VarianceSum IndependentLeaveOut Density NormalDensity
  SteinBound.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The normalised sum and its leave-out sums *)

(** [(X 0 + ... + X (n-1)) / √n]. *)
Definition normalized_sum {X : Type} (f : nat -> X -> R) (n : nat) (x : X) : R
  := sum_range (fun k => f k x) n / sqrt (INR n).

(** The same without [X i]. *)
Definition leave_out_normalized {X : Type} (f : nat -> X -> R) (n i : nat) (x : X) : R
  := leave_out_sum f n i x / sqrt (INR n).

Section CentralLimit.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (beta : R)
    (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
    (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
    (hint3 : forall k, IsIntegrable (pmeasure P) (fun x => Rabs (f k x) * (f k x * f k x)))
    (hmean : forall k, expectation P (f k) = 0)
    (hvar : forall k, expectation P (fun x => f k x * f k x) = 1)
    (hbeta : forall k, expectation P (fun x => Rabs (f k x) * (f k x * f k x)) ≤ beta).

  Lemma normalized_split (n i : nat) (lt : (i < n)%nat) (x : X)
    : normalized_sum f n x = leave_out_normalized f n i x + f i x / sqrt (INR n).
  Proof.
    unfold normalized_sum, leave_out_normalized, leave_out_sum.
    rewrite (leave_out_split (fun k => f k x) n i lt). ring_paths.
  Qed.

  Global Instance measurable_normalized (n : nat) : IsMeasurableMap (normalized_sum f n).
  Proof.
    pose proof (measurable_sum_range f hm n).
    exact (measurable_real_mult _ (fun _ => / sqrt (INR n))).
  Qed.

  Global Instance measurable_leave_out_normalized (n i : nat)
    : IsMeasurableMap (leave_out_normalized f n i).
  Proof.
    assert (mt : forall k, IsMeasurableMap (fun x => if all_but i k then f k x else 0)).
    { intro k. destruct (all_but i k); [exact (hm k) | exact (measurable_real_const 0)]. }
    pose proof (measurable_sum_range _ mt n).
    exact (measurable_real_mult _ (fun _ => / sqrt (INR n))).
  Qed.

  (** [E |Xₖ| ≤ 1], from [|y| ≤ (1 + y²) / 2]. *)
  Lemma abs_moment_le (k : nat) : expectation P (fun x => Rabs (f k x)) ≤ 1.
  Proof.
    assert (pt : forall y : R, Rabs y ≤ / 2 + / 2 * (y * y)).
    { intro y. assert (e : Rabs y * Rabs y = y * y).
      { rewrite <- Rabs_mult. apply Rabs_pos_eq.
        destruct (Rle_lt_dec 0 y) as [a | a]; [exact (Rmult_le_pos _ _ a a) |].
        assert (e2 : y * y = (- y) * (- y)) by ring_paths. rewrite e2.
        apply Rmult_le_pos; linarith. }
      pose proof (Rmult_le_pos _ _ (Rabs_pos y) (Rabs_pos y)).
      assert (sq : 0 ≤ (Rabs y - 1) * (Rabs y - 1)).
      { destruct (Rle_lt_dec 1 (Rabs y)) as [a | a]; [apply Rmult_le_pos; linarith |].
        assert (e2 : (Rabs y - 1) * (Rabs y - 1) = (1 - Rabs y) * (1 - Rabs y)) by ring_paths.
        rewrite e2. apply Rmult_le_pos; linarith. }
      assert (e3 : (Rabs y - 1) * (Rabs y - 1) = Rabs y * Rabs y - 2 * Rabs y + 1)
        by ring_paths.
      rewrite e3, e in sq. linarith. }
    pose proof (hint1 k). pose proof (hint2 k).
    refine (Rle_trans _ _ _ (expectation_mono P _ (fun x => / 2 + / 2 * (f k x * f k x))
                               (fun x => pt (f k x))) _).
    rewrite (expectation_plus P (fun _ => / 2) (fun x => / 2 * (f k x * f k x))),
      expectation_const, expectation_scal, hvar.
    2-4: first [exact _ | exact (measurable_real_mult _ _)].
    assert (e : / 2 + / 2 * 1 = 1) by (field_paths; apply Rlt_Req_neq'; exact Rlt_0_2).
    rewrite e. apply Rle_refl.
  Qed.

  (** [|E Y - E Z| ≤ E D] when [|Y - Z| ≤ D] pointwise. *)
  Lemma expectation_dist_le (Y Z D : X -> R) `{!IsIntegrable (pmeasure P) Y}
    `{!IsIntegrable (pmeasure P) Z} `{!IsIntegrable (pmeasure P) D}
    (h : forall x, Rabs (Y x - Z x) ≤ D x)
    : Rabs (expectation P Y - expectation P Z) ≤ expectation P D.
  Proof.
    pose proof (integrable_opp (pmeasure P) Z).
    pose proof (integrable_plus (pmeasure P) Y (fun x => - Z x)) as i1.
    pose proof (integrable_abs (pmeasure P) (fun x => Y x + - Z x)).
    assert (e : expectation P Y - expectation P Z = expectation P (fun x => Y x + - Z x)).
    { rewrite (expectation_plus P Y (fun x => - Z x)), (expectation_opp P Z). reflexivity. }
    rewrite e. refine (Rle_trans _ _ _ (expectation_abs_le P _) _).
    exact (expectation_mono P _ _ h).
  Qed.

  (** * 2. One term *)

  Section Step.

    Context (g g1 g2 : R -> R) (B0 B1 B2 : R)
      (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
      (b0 : forall w, Rabs (g w) ≤ B0) (b1 : forall w, Rabs (g1 w) ≤ B1)
      (b2 : forall w, Rabs (g2 w) ≤ B2) (n : nat) (hn : (0 < n)%nat).

    Lemma stein_term_bound (i : nat) (lt : (i < n)%nat)
      : Rabs (expectation P (fun x => f i x * g (normalized_sum f n x))
              - expectation P (fun x => g1 (normalized_sum f n x)) / sqrt (INR n))
        ≤ B2 * (1 + beta / 2) / (sqrt (INR n) * sqrt (INR n)).
    Proof.
      set (s := sqrt (INR n)).
      assert (hs : 0 < s) by exact (sqrt_lt_pos _ (INR_lt 0 n hn)).
      assert (sp : 0 ≤ / s) by exact (Rlt_le_incl _ _ (Rinv_pos _ hs)).
      assert (cdiv : forall y, continuity_pt (fun y => y / s) y)
        by (intro y; exact (continuity_pt_mult _ _ y (continuity_pt_id y) (continuity_pt_const _ y))).
      assert (cu0 : forall y, continuity_pt (fun y => g (y / s)) y)
        by (intro y; exact (continuity_pt_comp _ g y (cdiv y) (derivable_continuous_pt _ _ _ (hd0 _)))).
      assert (cu1 : forall y, continuity_pt (fun y => g1 (y / s)) y)
        by (intro y; exact (continuity_pt_comp _ g1 y (cdiv y) (derivable_continuous_pt _ _ _ (hd1 _)))).
      (* [E [g (Wᵢ) Xᵢ] = 0] and [E [g' (Wᵢ) Xᵢ²] = E g' (Wᵢ)]. *)
      destruct (leave_out_moments P f hm hi n i lt (fun y => g (y / s)) cu0 B0 (fun y => b0 _)
                  (hint1 i) (hint2 i)) as [m0 _].
      destruct (leave_out_moments P f hm hi n i lt (fun y => g1 (y / s)) cu1 B1 (fun y => b1 _)
                  (hint1 i) (hint2 i)) as [_ m1].
      cbv beta in m0, m1. rewrite (hmean i) in m0. rewrite (hvar i) in m1.
      pose proof (fun w => derivable_continuous_pt _ w _ (hd0 w)) as cg.
      pose proof (fun w => derivable_continuous_pt _ w _ (hd1 w)) as cg1.
      assert (sp_W : forall x, normalized_sum f n x = leave_out_sum f n i x / s + f i x / s)
        by (intro x; exact (normalized_split n i lt x)).
      pose proof (measurable_normalized n) as mW.
      assert (B0p : 0 ≤ B0) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
      assert (B1p : 0 ≤ B1) by exact (Rle_trans _ _ _ (Rabs_pos _) (b1 0)).
      assert (B2p : 0 ≤ B2) by exact (Rle_trans _ _ _ (Rabs_pos _) (b2 0)).
      (* Measurability of a function of [Wᵢ] is built in place each
         time, at its own universes (IndependentLeaveOut). *)
      assert (ig1Wi : IsIntegrable (pmeasure P) (fun x => g1 (leave_out_sum f n i x / s))).
      { refine (integrable_bounded P _ (IsMeasurableMap0 := measurable_real_continuous _
                  (fun y => g1 (y / s)) (IsContinuous0 := iscontinuous_of_pt _ cu1)
                  (IsMeasurableMap0 := measurable_sum_range _ (fun k => _) n)) B1 (fun x => b1 _)).
        cbn beta; destruct (all_but i k);
          [exact (measurable_compose (f k) (fun y => y)
                    (IsMeasurableMap1 := borel_continuous_R (fun y => y)
                       (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)))
          | exact (measurable_compose (f k) (fun _ => 0)
                    (IsMeasurableMap1 := borel_continuous_R (fun _ => 0)
                       (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_const 0))))]. }
      assert (mgWi : IsMeasurableMap (fun x => g (leave_out_sum f n i x / s))).
      { refine (measurable_real_continuous _ (fun y => g (y / s))
                  (IsContinuous0 := iscontinuous_of_pt _ cu0)
                  (IsMeasurableMap0 := measurable_sum_range _ (fun k => _) n)).
        cbn beta; destruct (all_but i k);
          [exact (measurable_compose (f k) (fun y => y)
                    (IsMeasurableMap1 := borel_continuous_R (fun y => y)
                       (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)))
          | exact (measurable_compose (f k) (fun _ => 0)
                    (IsMeasurableMap1 := borel_continuous_R (fun _ => 0)
                       (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_const 0))))]. }
      pose proof (measurable_real_continuous (normalized_sum f n) g
                    (IsContinuous0 := iscontinuous_of_pt g cg)) as mgW.
      pose proof (measurable_real_continuous (normalized_sum f n) g1
                    (IsContinuous0 := iscontinuous_of_pt g1 cg1)) as mg1W.
      pose proof (integrable_bounded P _ B1 (fun x => b1 (normalized_sum f n x))) as ig1W.
      pose proof (hint1 i). pose proof (hint2 i). pose proof (hint3 i).
      pose proof (integrable_abs (pmeasure P) (f i)).
      assert (absdiv : forall y, Rabs (y / s) = Rabs y / s).
      { intro y. change (Rabs (y * / s) = Rabs y * / s).
        rewrite Rabs_mult, (Rabs_pos_eq (/ s) sp). reflexivity. }
      assert (absB : forall c y, 0 ≤ c -> Rabs (c * y) = c * Rabs y)
        by (intros c y hc; rewrite Rabs_mult, (Rabs_pos_eq c hc); reflexivity).
      (* [|E g' (W) - E g' (Wᵢ)| ≤ |g''| E |Xᵢ| / √n ≤ |g''| / √n]. *)
      pose proof (integrable_scal (pmeasure P) (B2 / s) (fun x => Rabs (f i x))).
      assert (d1 : Rabs (expectation P (fun x => g1 (normalized_sum f n x))
                         - expectation P (fun x => g1 (leave_out_sum f n i x / s))) ≤ B2 / s).
      { refine (Rle_trans _ _ _ (expectation_dist_le _ _ (fun x => B2 / s * Rabs (f i x)) _) _).
        - intro x. refine (Rle_trans _ _ _ (abs_increment_le g1 g2 B2 hd1 b2 _ _) _).
          rewrite (sp_W x).
          assert (e : leave_out_sum f n i x / s + f i x / s - leave_out_sum f n i x / s
                      = f i x / s) by ring_paths.
          rewrite e, absdiv.
          assert (e2 : B2 * (Rabs (f i x) / s) = B2 / s * Rabs (f i x)) by ring_paths.
          rewrite e2. apply Rle_refl.
        - rewrite (expectation_scal P (B2 / s) (fun x => Rabs (f i x))).
          pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ B2p sp) (abs_moment_le i)) as c.
          assert (e : B2 / s * 1 = B2 / s) by ring_paths. rewrite e in c. exact c. }
      (* Taylor's bound for [g] at [Wᵢ], with step [Xᵢ / √n]. *)
      pose proof (integrable_scal (pmeasure P) B0 (fun x => Rabs (f i x))).
      pose proof (integrable_scal (pmeasure P) B1 (fun x => f i x * f i x)).
      assert (iY : IsIntegrable (pmeasure P) (fun x => f i x * g (normalized_sum f n x))).
      { refine (integrable_dominated (pmeasure P) _ (fun x => B0 * Rabs (f i x)) _).
        intro x. rewrite (absB B0) by exact B0p. rewrite Rabs_mult, Rabs_Rabsolu.
        rewrite (Rmult_comm B0). apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact (b0 _)]. }
      assert (iZ1 : IsIntegrable (pmeasure P) (fun x => g (leave_out_sum f n i x / s) * f i x)).
      { refine (integrable_dominated (pmeasure P) _ (fun x => B0 * Rabs (f i x)) _).
        intro x. rewrite (absB B0) by exact B0p. rewrite Rabs_mult, Rabs_Rabsolu.
        apply Rmult_le_compat_r; [exact (Rabs_pos _) | exact (b0 _)]. }
      assert (iZ2 : IsIntegrable (pmeasure P)
                      (fun x => g1 (leave_out_sum f n i x / s) * (f i x * f i x))).
      { refine (integrable_dominated (pmeasure P) _ (fun x => B1 * (f i x * f i x)) _).
        intro x. pose proof (Rle_0_sqr (f i x)) as sq.
        rewrite (absB B1) by exact B1p. rewrite Rabs_mult, (Rabs_pos_eq _ sq).
        apply Rmult_le_compat_r; [exact sq | exact (b1 _)]. }
      pose proof (integrable_scal (pmeasure P) (/ s) _ (IsIntegrable0 := iZ2)) as iZ2s.
      pose proof (integrable_plus (pmeasure P) _ _ (IsIntegrable0 := iZ1) (IsIntegrable1 := iZ2s)).
      pose proof (integrable_scal (pmeasure P) (B2 / (2 * (s * s))) _ (IsIntegrable0 := hint3 i)).
      assert (ez : expectation P (fun x => g (leave_out_sum f n i x / s) * f i x
                                           + / s * (g1 (leave_out_sum f n i x / s) * (f i x * f i x)))
                   = expectation P (fun x => g1 (leave_out_sum f n i x / s)) / s).
      { rewrite (expectation_plus P _ _ (IsIntegrable0 := iZ1) (IsIntegrable1 := iZ2s)).
        rewrite (expectation_scal P (/ s) _), m0, m1. ring_paths. }
      assert (d0 : Rabs (expectation P (fun x => f i x * g (normalized_sum f n x))
                         - expectation P (fun x => g (leave_out_sum f n i x / s) * f i x
                                     + / s * (g1 (leave_out_sum f n i x / s) * (f i x * f i x))))
                   ≤ B2 / (2 * (s * s)) * beta).
      { refine (Rle_trans _ _ _ (expectation_dist_le _ _
                  (fun x => B2 / (2 * (s * s)) * (Rabs (f i x) * (f i x * f i x))) _) _).
        - intro x. rewrite (sp_W x).
          pose proof (taylor1_bound g g1 g2 B2 hd0 hd1 b2 (leave_out_sum f n i x / s) (f i x / s))
            as t.
          assert (e : f i x * g (leave_out_sum f n i x / s + f i x / s)
                      - (g (leave_out_sum f n i x / s) * f i x
                         + / s * (g1 (leave_out_sum f n i x / s) * (f i x * f i x)))
                      = f i x * (g (leave_out_sum f n i x / s + f i x / s)
                                 - g (leave_out_sum f n i x / s)
                                 - g1 (leave_out_sum f n i x / s) * (f i x / s))) by ring_paths.
          rewrite e, Rabs_mult.
          refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) t) _).
          assert (e3 : Rabs (f i x) * ((B2 * (f i x / s * (f i x / s))) / 2)
                       = B2 / (2 * (s * s)) * (Rabs (f i x) * (f i x * f i x)))
            by (field_paths; constructor; apply Rlt_Req_neq'; [exact hs | exact Rlt_0_2]).
          rewrite e3. apply Rle_refl.
        - rewrite (expectation_scal P (B2 / (2 * (s * s))) _).
          refine (Rmult_le_compat_l _ _ _ _ (hbeta i)).
          exact (Rmult_le_pos _ _ B2p (Rlt_le_incl _ _ (Rinv_pos _
                   (Rmult_lt_0_compat _ _ Rlt_0_2 (Rmult_lt_0_compat _ _ hs hs))))). }
      rewrite ez in d0.
      set (a := expectation P (fun x => f i x * g (normalized_sum f n x))) in *.
      set (b := expectation P (fun x => g1 (normalized_sum f n x))) in *.
      set (c := expectation P (fun x => g1 (leave_out_sum f n i x / s))) in *.
      pose proof (Rmult_le_compat_r _ _ _ sp d1) as d1'. rewrite <- absdiv in d1'.
      pose proof (Rle_abs (a - c / s)). pose proof (Rabs_opp_le (a - c / s)).
      pose proof (Rle_abs ((b - c) / s)). pose proof (Rabs_opp_le ((b - c) / s)).
      assert (e1 : a - b / s = (a - c / s) - (b - c) / s) by ring_paths.
      assert (e2 : B2 * (1 + beta / 2) / (s * s) = B2 / (2 * (s * s)) * beta + B2 / s * / s)
        by (field_paths; constructor; apply Rlt_Req_neq'; [exact hs | exact Rlt_0_2]).
      rewrite e1, e2. apply Rabs_le; linarith.
    Qed.

    (** * 3. Stein's step *)

    Theorem stein_step
      : Rabs (expectation P (fun x => g1 (normalized_sum f n x))
              - expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x)))
        ≤ B2 * (1 + beta / 2) / sqrt (INR n).
    Proof.
      pose proof stein_term_bound as tb.
      set (s := sqrt (INR n)) in *.
      assert (hs : 0 < s) by exact (sqrt_lt_pos _ (INR_lt 0 n hn)).
      assert (ss : s * s = INR n) by exact (sqrt_sqrt _ (INR_nonneg n)).
      assert (sp : 0 ≤ / s) by exact (Rlt_le_incl _ _ (Rinv_pos _ hs)).
      assert (B0p : 0 ≤ B0) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
      pose proof (fun w => derivable_continuous_pt _ w _ (hd0 w)) as cg.
      pose proof (measurable_normalized n).
      pose proof (measurable_real_continuous (normalized_sum f n) g
                    (IsContinuous0 := iscontinuous_of_pt g cg)).
      assert (ik : forall k, IsIntegrable (pmeasure P) (fun x => f k x * g (normalized_sum f n x))).
      { intro k. pose proof (hint1 k). pose proof (integrable_abs (pmeasure P) (f k)).
        pose proof (integrable_scal (pmeasure P) B0 (fun x => Rabs (f k x))).
        refine (integrable_dominated (pmeasure P) _ (fun x => B0 * Rabs (f k x)) _).
        intro x. rewrite (Rabs_mult B0), (Rabs_pos_eq B0 B0p), Rabs_Rabsolu, Rabs_mult.
        rewrite (Rmult_comm B0). apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact (b0 _)]. }
      pose proof (integrable_sum_range P _ ik n).
      (* [E [W g (W)] = (Σ E [Xᵢ g (W)]) / √n]. *)
      assert (ew : expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x))
                   = / s * sum_range (fun k => expectation P
                                         (fun x => f k x * g (normalized_sum f n x))) n).
      { rewrite <- (expectation_sum_range P _ ik n), <- (expectation_scal P (/ s) _).
        apply ap. apply path_forall; intro x. cbv beta.
        rewrite <- (sum_range_mult_r (g (normalized_sum f n x)) (fun k => f k x) n).
        change (sum_range (fun k => f k x) n / s * g (normalized_sum f n x)
                = / s * (sum_range (fun k => f k x) n * g (normalized_sum f n x))). ring_paths. }
      rewrite ew.
      set (b := expectation P (fun x => g1 (normalized_sum f n x))) in *.
      set (a := fun k => expectation P (fun x => f k x * g (normalized_sum f n x))) in *.
      set (K := B2 * (1 + beta / 2) / (s * s)) in *.
      assert (up : sum_range (fun k => a k - b / s) n ≤ sum_range (fun _ => K) n).
      { apply sum_range_le. intros k lk. exact (Rle_trans _ _ _ (Rle_abs _) (tb k lk)). }
      assert (dn : sum_range (fun _ => - K) n ≤ sum_range (fun k => a k - b / s) n).
      { apply sum_range_le. intros k lk. pose proof (Rabs_opp_le (a k - b / s)).
        pose proof (tb k lk) as t. change (Rabs (a k - b / s) ≤ K) in t. linarith. }
      rewrite sum_range_minus, !sum_range_const, <- !INR_of_nat in up, dn.
      set (S := sum_range a n) in *.
      pose proof (Rmult_le_compat_r _ _ _ sp up) as up'.
      pose proof (Rmult_le_compat_r _ _ _ sp dn) as dn'.
      assert (e1 : b - / s * S = - ((S - INR n * (b / s)) * / s)).
      { rewrite <- ss. field_paths. apply Rlt_Req_neq'; exact hs. }
      assert (e2 : INR n * K * / s = B2 * (1 + beta / 2) / s).
      { unfold K. rewrite <- ss. field_paths.
        constructor; apply Rlt_Req_neq'; [exact hs | exact Rlt_0_2]. }
      assert (e3 : INR n * - K * / s = - (B2 * (1 + beta / 2) / s)).
      { unfold K. rewrite <- ss. field_paths.
        constructor; apply Rlt_Req_neq'; [exact hs | exact Rlt_0_2]. }
      rewrite e2 in up'. rewrite e3 in dn'. rewrite e1. apply Rabs_le; linarith.
    Qed.

  End Step.

  (** * 4. The bound and the limit *)

  Theorem clt_bound (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c) (n : nat) (hn : (0 < n)%nat)
    : Rabs (expectation P (fun x => h (normalized_sum f n x)) - c)
      ≤ 3 * (2 * (Hb + Rabs c) + Hd) * (1 + beta / 2) / sqrt (INR n).
  Proof.
    pose proof (fun x => derivable_continuous_pt _ x _ (hd x)) as hcont.
    destruct (stein_solution h hcont Hb hb c hN h' hd Hd hb1) as [g [[d0 d1] [[b0 b1] b2]]].
    set (s := sqrt (INR n)) in *.
    assert (hs : 0 < s) by exact (sqrt_lt_pos _ (INR_lt 0 n hn)).
    assert (B0p : 0 ≤ 2 * (Hb + Rabs c)) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
    assert (sp : 0 ≤ / s) by exact (Rlt_le_incl _ _ (Rinv_pos _ hs)).
    (* [|W g (W)| ≤ |g| (Σ |Xₖ|) / √n], so [W g (W)] is integrable. *)
    assert (pw : forall x, Rabs (normalized_sum f n x * g (normalized_sum f n x))
                           ≤ Rabs (2 * (Hb + Rabs c) / s * sum_range (fun k => Rabs (f k x)) n)).
    { intro x. change (normalized_sum f n x) with (sum_range (fun k => f k x) n / s).
      pose proof (Rabs_sum_range_le (fun k => f k x) n) as t.
      pose proof (sum_range_nonneg (fun k => Rabs (f k x)) n (fun k _ => Rabs_pos _)) as nn.
      rewrite (Rabs_pos_eq (2 * (Hb + Rabs c) / s * _))
        by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ B0p sp) nn).
      rewrite !Rabs_mult, (Rabs_pos_eq (/ s) sp).
      pose proof (b0 (sum_range (fun k => f k x) n / s)) as bg.
      pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (g (sum_range (fun k => f k x) n / s)))
                    (Rmult_le_compat_r _ _ _ sp t)) as m1.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ nn sp) bg) as m2.
      cbv beta in m1.
      assert (e : sum_range (fun i => Rabs (f i x)) n * / s * (2 * (Hb + Rabs c))
                  = 2 * (Hb + Rabs c) / s * sum_range (fun k => Rabs (f k x)) n) by ring_paths.
      rewrite e in m2. exact (Rle_trans _ _ _ m1 m2). }
    pose proof (stein_step g (stein_d1 h c g) (stein_d2 h c h' g) _ _ _ d0 d1 b0 b1 b2 n hn) as st.
    fold s in st.
    pose proof (fun w => derivable_continuous_pt _ w _ (d0 w)) as cg.
    pose proof (measurable_normalized n).
    pose proof (measurable_real_continuous (normalized_sum f n) g
                  (IsContinuous0 := iscontinuous_of_pt g cg)).
    pose proof (measurable_real_continuous (normalized_sum f n) h
                  (IsContinuous0 := iscontinuous_of_pt h hcont)).
    pose proof (integrable_bounded P _ Hb (fun x => hb (normalized_sum f n x))) as ihW.
    pose proof (fun k => integrable_abs (pmeasure P) (f k) (IsIntegrable0 := hint1 k)) as iab.
    pose proof (integrable_sum_range P _ iab n) as isab.
    pose proof (integrable_scal (pmeasure P) (2 * (Hb + Rabs c) * / s) _ (IsIntegrable0 := isab))
      as idom.
    pose proof (integrable_dominated (pmeasure P)
                  (fun x => normalized_sum f n x * g (normalized_sum f n x)) _
                  (IsIntegrable0 := idom) pw) as iWg.
    pose proof (integrable_const P (- c)) as ic.
    pose proof (integrable_plus (pmeasure P) _ _ (IsIntegrable0 := ihW) (IsIntegrable1 := ic)) as ihc.
    (* [E f' (W) = E [W f (W)] + E h (W) - c] for the Stein solution [f]. *)
    assert (e : expectation P (fun x => stein_d1 h c g (normalized_sum f n x))
                = expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x))
                  + (expectation P (fun x => h (normalized_sum f n x)) - c)).
    { unfold stein_d1.
      rewrite (expectation_plus P _ _ (IsIntegrable0 := iWg) (IsIntegrable1 := ihc)).
      rewrite (expectation_plus P _ _ (IsIntegrable0 := ihW) (IsIntegrable1 := ic)),
        expectation_const.
      1: reflexivity. exact _. }
    rewrite e in st.
    assert (e2 : expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x))
                 + (expectation P (fun x => h (normalized_sum f n x)) - c)
                 - expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x))
                 = expectation P (fun x => h (normalized_sum f n x)) - c) by ring_paths.
    rewrite e2 in st. exact st.
  Qed.

  (** So [E h (W)] tends to [c]. *)
  Corollary central_limit (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
    : Un_cv (fun m => expectation P (fun x => h (normalized_sum f (S m) x))) c.
  Proof.
    set (K := 3 * (2 * (Hb + Rabs c) + Hd) * (1 + beta / 2)).
    assert (inv0 : forall m, 0 ≤ / INR (S m))
      by (intro m; exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos m)))).
    pose proof (CV_scal K _ 0 (sqrt_lim_0 _ inv0 Un_cv_inv_INR)) as hv.
    assert (z : K * 0 = 0) by ring_paths. rewrite z in hv. cbv beta in hv.
    assert (hn : forall m, (0 < S m)%nat) by (intro m; exact _).
    assert (bd : forall m, Rabs (expectation P (fun x => h (normalized_sum f (S m) x)) - c)
                           ≤ K * sqrt (/ INR (S m))).
    { intro m. refine (Rle_trans _ _ _ (clt_bound h h' hd Hb Hd hb hb1 c hN (S m) (hn m)) _).
      pose proof (INR_S_pos m) as p. pose proof (sqrt_lt_pos _ p) as q.
      pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ p)) as r.
      set (t := sqrt (INR (S m))) in *.
      assert (e : sqrt (/ INR (S m)) = / t).
      { apply sqrt_unique; [exact (Rlt_le_incl _ _ (Rinv_pos _ q)) |].
        assert (w : / t * / t = / (t * t)) by (field_paths; apply Rlt_Req_neq'; exact q).
        rewrite r in w. exact w. }
      rewrite e. apply Rle_refl. }
    intros eps he. refine (Trunc_functor (-1) _ (hv eps he)). intros [N hN']. exists N.
    intros m lm. pose proof (hN' m lm) as q. unfold Rdist in q |- *.
    assert (e0 : K * sqrt (/ INR (S m)) - 0 = K * sqrt (/ INR (S m))) by ring_paths.
    rewrite e0 in q. pose proof (bd m) as b.
    pose proof (Rabs_pos (expectation P (fun x => h (normalized_sum f (S m) x)) - c)).
    rewrite (Rabs_pos_eq (K * _)) in q by linarith. linarith.
  Qed.

End CentralLimit.

(** * 5. Examples *)

(** With one variable, the normalised sum is that variable over [√1]. *)
Example normalized_sum_one {X : Type} (f : nat -> X -> R) (x : X)
  : normalized_sum f 1 x = (0 + f 0%nat x) / sqrt (INR 1)
  := idpath.

(** Leaving out the second of two variables keeps the first. *)
Example leave_out_normalized_two {X : Type} (f : nat -> X -> R) (x : X)
  : leave_out_normalized f 2 1 x = (0 + f 0%nat x + 0) / sqrt (INR 2)
  := idpath.
