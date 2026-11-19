(** Stein's method for one row of independent variables. Let
    [X 0, ..., X (n-1)] be independent with [E Xₖ = 0], and
    [W = X 0 + ... + X (n-1)] ([row_sum]). For [g] and its derivatives
    [g'] and [g''] bounded by [B₀], [B₁] and [B₂], and [i < n], write [Wᵢ]
    for the sum without [Xᵢ] (IndependentLeaveOut). Then
    [E [Xᵢ g (W)] - E Xᵢ² E g' (W)] is the Taylor remainder
    [E [Xᵢ (g (Wᵢ + Xᵢ) - g (Wᵢ) - g' (Wᵢ) Xᵢ)]] plus
    [E Xᵢ² (E g' (Wᵢ) - E g' (W))], since [E [Xᵢ g (Wᵢ)] = 0] and
    [E [Xᵢ² g' (Wᵢ)] = E Xᵢ² E g' (Wᵢ)]; so it is at most [E D + E Xᵢ² B₂ E |Xᵢ|]
    for any integrable [D] that dominates the remainder with any real
    [w] in place of [Wᵢ] ([stein_row_term]). The row is given as a whole
    sequence [X], independent with means [0], of which the first [n]
    terms are summed. Summing over [i],
    [|Σ E Xᵢ² E g' (W) - E [W g (W)]|] is at most the sum of the terms'
    bounds ([stein_row_sum]); SteinTransfer turns that into a bound on
    [|E h (W) - c|].

    CentralLimit (the third-moment bound) and LindebergBound (the
    Lindeberg condition) are instances, differing in [D].

    Original. The sums [Wᵢ] and [E [Xᵢ g (Wᵢ)] = 0] are those of Ross,
    Fundamentals of Stein's method, Probability Surveys 8 (2011), arXiv
    1109.1880v1, Lemma 3.3 and its proof (pages 10 and 11), there for
    the sum divided by [√n] with [E Xᵢ² = 1]. The split differs from
    his. Ross expands at [W], as [g (W) - g (Wᵢ) - (W - Wᵢ) g' (W)], and
    bounds the other term by fourth moments (the proof of Lemma 3.4,
    page 11). Here the expansion is at [Wᵢ], and [E [Xᵢ² g' (Wᵢ)]]
    factors by independence: the variant with third moments only that
    his remark after Theorem 3.2 (page 10) mentions without proof.

    Contents:
    1. One term
    2. The row
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Analysis Require Import Continuity Derivatives DerivativeBound AbsoluteSeries.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentProduct VarianceSum IndependentLeaveOut.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** The sum of a row. *)
Definition row_sum {X : Type} (f : nat -> X -> R) (n : nat) (x : X) : R
  := sum_range (fun k => f k x) n.

Section Row.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** * 1. One term *)

  Section Step.

    Context (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
      (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
      (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hmean : forall k, expectation P (f k) = 0)
      (g g1 g2 : R -> R) (B0 B1 B2 : R)
      (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
      (b0 : forall w, Rabs (g w) ≤ B0) (b1 : forall w, Rabs (g1 w) ≤ B1)
      (b2 : forall w, Rabs (g2 w) ≤ B2) (n : nat).

    Lemma stein_row_term (i : nat) (lt : (i < n)%nat) (D : X -> R)
      `{!IsIntegrable (pmeasure P) D}
      (hD : forall w x, Rabs (f i x * (g (w + f i x) - g w - g1 w * f i x)) ≤ D x)
      : Rabs (expectation P (fun x => f i x * g (row_sum f n x))
              - expectation P (fun x => f i x * f i x) * expectation P (fun x => g1 (row_sum f n x)))
        ≤ expectation P D
          + expectation P (fun x => f i x * f i x) * (B2 * expectation P (fun x => Rabs (f i x))).
    Proof.
      pose proof (fun w => derivable_continuous_pt _ w _ (hd0 w)) as cg.
      pose proof (fun w => derivable_continuous_pt _ w _ (hd1 w)) as cg1.
      (* [E [g (Wᵢ) Xᵢ] = 0] and [E [g' (Wᵢ) Xᵢ²] = E g' (Wᵢ) E Xᵢ²]. *)
      destruct (leave_out_moments P f hm hi n i g cg B0 b0 (hint1 i) (hint2 i)) as [m0 _].
      destruct (leave_out_moments P f hm hi n i g1 cg1 B1 b1 (hint1 i) (hint2 i)) as [_ m1].
      rewrite (hmean i) in m0.
      assert (sp_W : forall x, row_sum f n x = leave_out_sum f n i x + f i x)
        by (intro x; exact (leave_out_split (fun k => f k x) n i lt)).
      assert (B0p : 0 ≤ B0) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
      assert (B1p : 0 ≤ B1) by exact (Rle_trans _ _ _ (Rabs_pos _) (b1 0)).
      assert (B2p : 0 ≤ B2) by exact (Rle_trans _ _ _ (Rabs_pos _) (b2 0)).
      (* Measurability of a function of [Wᵢ] is built in place, at its
         own universes (IndependentLeaveOut). *)
      assert (ig1Wi : IsIntegrable (pmeasure P) (fun x => g1 (leave_out_sum f n i x))).
      { refine (integrable_bounded P _ (IsMeasurableMap0 := measurable_real_continuous _
                  g1 (IsContinuous0 := iscontinuous_of_pt _ cg1)
                  (IsMeasurableMap0 := measurable_sum_range _ (fun k => _) n)) B1 (fun x => b1 _)).
        cbn beta; destruct (all_but i k);
          [exact (measurable_compose (f k) (fun y => y)
                    (IsMeasurableMap1 := borel_continuous_R (fun y => y)
                       (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)))
          | exact (measurable_compose (f k) (fun _ => 0)
                    (IsMeasurableMap1 := borel_continuous_R (fun _ => 0)
                       (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_const 0))))]. }
      assert (mgWi : IsMeasurableMap (fun x => g (leave_out_sum f n i x))).
      { refine (measurable_real_continuous _ g (IsContinuous0 := iscontinuous_of_pt _ cg)
                  (IsMeasurableMap0 := measurable_sum_range _ (fun k => _) n)).
        cbn beta; destruct (all_but i k);
          [exact (measurable_compose (f k) (fun y => y)
                    (IsMeasurableMap1 := borel_continuous_R (fun y => y)
                       (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)))
          | exact (measurable_compose (f k) (fun _ => 0)
                    (IsMeasurableMap1 := borel_continuous_R (fun _ => 0)
                       (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_const 0))))]. }
      pose proof (measurable_sum_range f hm n) as mW.
      pose proof (measurable_real_continuous (row_sum f n) g
                    (IsContinuous0 := iscontinuous_of_pt g cg)) as mgW.
      pose proof (measurable_real_continuous (row_sum f n) g1
                    (IsContinuous0 := iscontinuous_of_pt g1 cg1)) as mg1W.
      pose proof (integrable_bounded P _ B1 (fun x => b1 (row_sum f n x))) as ig1W.
      pose proof (hint1 i). pose proof (hint2 i).
      pose proof (integrable_abs (pmeasure P) (f i)).
      set (v := expectation P (fun x => f i x * f i x)) in *.
      set (m := expectation P (fun x => Rabs (f i x))).
      assert (vp : 0 ≤ v) by exact (expectation_nonneg P _ (fun x => Rle_0_sqr _)).
      assert (absB : forall c y, 0 ≤ c -> Rabs (c * y) = c * Rabs y)
        by (intros c y hc; rewrite Rabs_mult, (Rabs_pos_eq c hc); reflexivity).
      (* [|E g' (W) - E g' (Wᵢ)| ≤ |g''| E |Xᵢ|]. *)
      pose proof (integrable_scal (pmeasure P) B2 (fun x => Rabs (f i x))).
      assert (d1 : Rabs (expectation P (fun x => g1 (row_sum f n x))
                         - expectation P (fun x => g1 (leave_out_sum f n i x)))
                   ≤ B2 * m).
      { refine (Rle_trans _ _ _ (expectation_dist_le P _ _ (fun x => B2 * Rabs (f i x)) _) _).
        - intro x. refine (Rle_trans _ _ _ (abs_increment_le g1 g2 B2 hd1 b2 _ _) _).
          rewrite (sp_W x).
          assert (e : leave_out_sum f n i x + f i x - leave_out_sum f n i x = f i x) by cring_paths.
          rewrite e. apply Rle_refl.
        - rewrite (expectation_scal P B2 (fun x => Rabs (f i x))). apply Rle_refl. }
      (* The Taylor remainder of [g] at [Wᵢ], with step [Xᵢ]. *)
      pose proof (integrable_scal (pmeasure P) B0 (fun x => Rabs (f i x))).
      assert (iY : IsIntegrable (pmeasure P) (fun x => f i x * g (row_sum f n x))).
      { refine (integrable_dominated (pmeasure P) _ (fun x => B0 * Rabs (f i x)) _).
        intro x. rewrite (absB B0) by exact B0p. rewrite Rabs_mult, Rabs_Rabsolu.
        rewrite (Rmult_comm B0). apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact (b0 _)]. }
      assert (iZ1 : IsIntegrable (pmeasure P) (fun x => g (leave_out_sum f n i x) * f i x)).
      { refine (integrable_dominated (pmeasure P) _ (fun x => B0 * Rabs (f i x)) _).
        intro x. rewrite (absB B0) by exact B0p. rewrite Rabs_mult, Rabs_Rabsolu.
        apply Rmult_le_compat_r; [exact (Rabs_pos _) | exact (b0 _)]. }
      pose proof (integrable_scal (pmeasure P) B1 (fun x => f i x * f i x)).
      assert (iZ2 : IsIntegrable (pmeasure P)
                      (fun x => g1 (leave_out_sum f n i x) * (f i x * f i x))).
      { refine (integrable_dominated (pmeasure P) _ (fun x => B1 * (f i x * f i x)) _).
        intro x. pose proof (Rle_0_sqr (f i x)) as sq.
        rewrite (absB B1) by exact B1p. rewrite Rabs_mult, (Rabs_pos_eq _ sq).
        apply Rmult_le_compat_r; [exact sq | exact (b1 _)]. }
      pose proof (integrable_plus (pmeasure P) _ _ (IsIntegrable0 := iZ1) (IsIntegrable1 := iZ2)).
      assert (ez : expectation P (fun x => g (leave_out_sum f n i x) * f i x
                                           + g1 (leave_out_sum f n i x) * (f i x * f i x))
                   = expectation P (fun x => g1 (leave_out_sum f n i x)) * v).
      { rewrite (expectation_plus P _ _ (IsIntegrable0 := iZ1) (IsIntegrable1 := iZ2)), m0, m1.
        cring_paths. }
      assert (d0 : Rabs (expectation P (fun x => f i x * g (row_sum f n x))
                         - expectation P (fun x => g (leave_out_sum f n i x) * f i x
                                           + g1 (leave_out_sum f n i x) * (f i x * f i x)))
                   ≤ expectation P D).
      { refine (expectation_dist_le P _ _ _ _). intro x. rewrite (sp_W x).
        assert (e : f i x * g (leave_out_sum f n i x + f i x)
                    - (g (leave_out_sum f n i x) * f i x
                       + g1 (leave_out_sum f n i x) * (f i x * f i x))
                    = f i x * (g (leave_out_sum f n i x + f i x) - g (leave_out_sum f n i x)
                               - g1 (leave_out_sum f n i x) * f i x)) by cring_paths.
        rewrite e. exact (hD _ x). }
      rewrite ez in d0.
      set (a := expectation P (fun x => f i x * g (row_sum f n x))) in *.
      set (b := expectation P (fun x => g1 (row_sum f n x))) in *.
      set (c := expectation P (fun x => g1 (leave_out_sum f n i x))) in *.
      pose proof (Rmult_le_compat_r _ _ _ vp d1) as d1'.
      assert (e0 : Rabs (b - c) * v = Rabs ((b - c) * v))
        by (rewrite Rabs_mult, (Rabs_pos_eq v vp); reflexivity).
      rewrite e0 in d1'.
      assert (e1 : B2 * m * v = v * (B2 * m)) by cring_paths. rewrite e1 in d1'.
      pose proof (Rle_abs (a - c * v)). pose proof (Rabs_opp_le (a - c * v)).
      pose proof (Rle_abs ((b - c) * v)). pose proof (Rabs_opp_le ((b - c) * v)).
      assert (e2 : a - v * b = (a - c * v) - (b - c) * v) by cring_paths.
      rewrite e2. apply Rabs_le; linarith.
    Qed.

  End Step.

  (** * 2. The row *)

  (** [E [W g (W)] = Σ E [Xₖ g (W)]], so per-term bounds add up. *)
  Theorem stein_row_sum (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
    (g g1 : R -> R) (B0 : R) (hd0 : forall w, derivable_pt_lim g w (g1 w))
    (b0 : forall w, Rabs (g w) ≤ B0) (n : nat) (e : nat -> R)
    (he : forall k, (k < n)%nat ->
          Rabs (expectation P (fun x => f k x * g (row_sum f n x))
                - expectation P (fun x => f k x * f k x) * expectation P (fun x => g1 (row_sum f n x)))
          ≤ e k)
    : Rabs (sum_range (fun k => expectation P (fun x => f k x * f k x)) n
              * expectation P (fun x => g1 (row_sum f n x))
            - expectation P (fun x => row_sum f n x * g (row_sum f n x)))
      ≤ sum_range e n.
  Proof.
    assert (B0p : 0 ≤ B0) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
    pose proof (fun w => derivable_continuous_pt _ w _ (hd0 w)) as cg.
    pose proof (measurable_sum_range f hm n) as mW.
    pose proof (measurable_real_continuous (row_sum f n) g
                  (IsContinuous0 := iscontinuous_of_pt g cg)).
    assert (ik : forall k, IsIntegrable (pmeasure P) (fun x => f k x * g (row_sum f n x))).
    { intro k. pose proof (hint1 k). pose proof (integrable_abs (pmeasure P) (f k)).
      pose proof (integrable_scal (pmeasure P) B0 (fun x => Rabs (f k x))).
      refine (integrable_dominated (pmeasure P) _ (fun x => B0 * Rabs (f k x)) _).
      intro x. rewrite (Rabs_mult B0), (Rabs_pos_eq B0 B0p), Rabs_Rabsolu, Rabs_mult.
      rewrite (Rmult_comm B0). apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact (b0 _)]. }
    pose proof (integrable_sum_range P _ ik n).
    assert (ew : expectation P (fun x => row_sum f n x * g (row_sum f n x))
                 = sum_range (fun k => expectation P (fun x => f k x * g (row_sum f n x))) n).
    { rewrite <- (expectation_sum_range P _ ik n). apply ap. apply path_forall; intro x.
      exact (sum_range_mult_r (g (row_sum f n x)) (fun k => f k x) n). }
    rewrite ew, sum_range_mult_r, <- sum_range_minus.
    refine (Rle_trans _ _ _ (Rabs_sum_range_le _ n) (sum_range_le _ _ n _)).
    intros k lk. cbv beta. rewrite <- Rabs_Ropp.
    assert (q : - (expectation P (fun x => f k x * f k x) * expectation P (fun x => g1 (row_sum f n x))
                   - expectation P (fun x => f k x * g (row_sum f n x)))
                = expectation P (fun x => f k x * g (row_sum f n x))
                  - expectation P (fun x => f k x * f k x) * expectation P (fun x => g1 (row_sum f n x)))
      by cring_paths.
    rewrite q. exact (he k lk).
  Qed.

End Row.

(** * 3. Examples *)

(** A row of one variable sums to that variable. *)
Example row_sum_one {X : Type} (f : nat -> X -> R) (x : X) : row_sum f 1 x = 0 + f 0%nat x
  := idpath.

(** A row of two. *)
Example row_sum_two {X : Type} (f : nat -> X -> R) (x : X)
  : row_sum f 2 x = 0 + f 0%nat x + f 1%nat x
  := idpath.

End Classical.
