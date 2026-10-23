(** The central limit theorem by Stein's method. Let [X 0, X 1, ...]
    be independent random variables with [E Xₖ = 0], [E Xₖ² = 1] and
    [E |Xₖ|³ ≤ β], and [W = (X 0 + ... + X (n-1)) / √n]. For a bounded
    [h] with a derivative bounded by [H₁], and [c] the expectation of
    [h] under the standard normal law,
    [|E h (W) - c| ≤ 3 (2 (H + |c|) + H₁) (1 + β / 2) / √n]
    ([clt_bound]); so [E h (W)] tends to [c] ([central_limit]).

    The bounded solution [f] of [f' (w) - w f (w) = h (w) - c]
    (SteinSolution) turns [E h (W) - c] into [E [f' (W) - W f (W)]]
    (SteinRow's [stein_transfer]). SteinRow's row step, for the
    unscaled row and [y ↦ f (y / √n)], whose second derivative is
    [f'' (y / √n) / n], bounds each term by the Taylor remainder
    [|f''| |Xᵢ|³ / (2 n)] and [|f''| E |Xᵢ| / n] with [E |Xᵢ| ≤ 1].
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
    1. The normalised sum
    2. Stein's step
    3. The bound and the limit
    4. Examples

    Layer: Probability.
    Dependencies: SteinRow, SteinTransfer, SteinSolution, IndependentLeaveOut, IndependentSimple,
    IndependentProduct, Independence, LebesgueExpectation,
    ProbabilityMeasure, VarianceSum, Density, NormalDensity; Measure
    MeasurableReal, MeasurableMap, Integrable, Borel, SigmaAlgebra;
    Analysis Sqrt, Sequences, Continuity, Derivatives,
    DerivativeBound, AbsoluteSeries, LimitAlgebra, LimitOrder,
    SeriesThresholds, ChainRule; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, MinMax, Archimedean; Numbers Linarith;
    Hierarchy Operations, Notations, Orders, RangeSum;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.Core,
    Projective.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core Projective.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax
  Archimedean.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Analysis Require Import Sequences Continuity Derivatives Sqrt DerivativeBound
  AbsoluteSeries LimitAlgebra LimitOrder SeriesThresholds ChainRule.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSimple IndependentProduct VarianceSum IndependentLeaveOut Density NormalDensity
  SteinSolution SteinRow SteinTransfer.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The normalised sum *)

(** [(X 0 + ... + X (n-1)) / √n]. *)
Definition normalized_sum {X : Type} (f : nat -> X -> R) (n : nat) (x : X) : R
  := sum_range (fun k => f k x) n / sqrt (INR n).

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

  Global Instance measurable_normalized (n : nat) : IsMeasurableMap (normalized_sum f n).
  Proof.
    pose proof (measurable_sum_range f hm n).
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

  (** * 2. Stein's step *)

  (** The row step of SteinRow for [y ↦ g (y / √n)], whose derivatives
      are [g' (y / √n) / √n] and [g'' (y / √n) / n]: each term is within
      [|g''| (β / 2 + 1) / n] of [E g' (W) / √n]. *)
  Theorem stein_step (g g1 g2 : R -> R) (B0 B1 B2 : R)
    (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
    (b0 : forall w, Rabs (g w) ≤ B0) (b1 : forall w, Rabs (g1 w) ≤ B1)
    (b2 : forall w, Rabs (g2 w) ≤ B2) (n : nat) (hn : (0 < n)%nat)
    : Rabs (expectation P (fun x => g1 (normalized_sum f n x))
            - expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x)))
      ≤ B2 * (1 + beta / 2) / sqrt (INR n).
  Proof.
    set (s := sqrt (INR n)).
    assert (hs : 0 < s) by exact (sqrt_lt_pos _ (INR_lt 0 n hn)).
    assert (ss : s * s = INR n) by exact (sqrt_sqrt _ (INR_nonneg n)).
    assert (sp : 0 ≤ / s) by exact (Rlt_le_incl _ _ (Rinv_pos _ hs)).
    assert (B2p : 0 ≤ B2) by exact (Rle_trans _ _ _ (Rabs_pos _) (b2 0)).
    (* The rescaled [g] and its derivatives. *)
    assert (aff : forall (u : R -> R) (l w : R), derivable_pt_lim u (w / s) l
                  -> derivable_pt_lim (fun y => u (y / s)) w (/ s * l)).
    { intros u l w hu.
      assert (e0 : w / s = 0 + w * / s) by ring_paths. rewrite e0 in hu.
      pose proof (derivable_pt_lim_affine u 0 (/ s) w l hu) as d.
      assert (e1 : (fun t => u (0 + t * / s)) = (fun y => u (y / s)))
        by (apply path_forall; intro y; apply ap; ring_paths).
      assert (e2 : l * / s = / s * l) by ring_paths.
      rewrite e1, e2 in d. exact d. }
    set (G := fun y => g (y / s)). set (G1 := fun y => / s * g1 (y / s)).
    set (G2 := fun y => / s * (/ s * g2 (y / s))).
    assert (dG : forall w, derivable_pt_lim G w (G1 w)) by (intro w; exact (aff g _ w (hd0 _))).
    assert (dG1 : forall w, derivable_pt_lim G1 w (G2 w)).
    { intro w. unfold G1, G2.
      exact (derivable_pt_lim_scal (/ s) _ w _ (aff g1 _ w (hd1 _))). }
    assert (absB : forall c y, 0 ≤ c -> Rabs (c * y) = c * Rabs y)
      by (intros c y hc; rewrite Rabs_mult, (Rabs_pos_eq c hc); reflexivity).
    assert (bG : forall w, Rabs (G w) ≤ B0) by (intro w; exact (b0 _)).
    assert (bG2 : forall w, Rabs (G2 w) ≤ / s * (/ s * B2)).
    { intro w. unfold G2. rewrite (absB _ _ sp), (absB _ _ sp).
      exact (Rmult_le_compat_l _ _ _ sp (Rmult_le_compat_l _ _ _ sp (b2 _))). }
    assert (bG1 : forall w, Rabs (G1 w) ≤ / s * B1).
    { intro w. unfold G1. rewrite (absB _ _ sp). exact (Rmult_le_compat_l _ _ _ sp (b1 _)). }
    set (K := B2 * (1 + beta / 2) / (s * s)).
    (* One term: the remainder is at most [|g''| |Xᵢ|³ / (2 n)]. *)
    assert (tb : forall i, (i < n)%nat ->
                 Rabs (expectation P (fun x => f i x * G (row_sum f n x))
                       - expectation P (fun x => f i x * f i x)
                         * expectation P (fun x => G1 (row_sum f n x))) ≤ K).
    { intros i lt.
      pose proof (hint3 i).
      pose proof (integrable_scal (pmeasure P) (/ s * (/ s * B2) / 2) _ (IsIntegrable0 := hint3 i)).
      refine (Rle_trans _ _ _ (stein_row_term P f hm hi hint1 hint2 hmean G G1 G2 B0 (/ s * B1)
                (/ s * (/ s * B2)) dG dG1 bG bG1 bG2 n i lt
                (fun x => / s * (/ s * B2) / 2 * (Rabs (f i x) * (f i x * f i x))) _) _).
      - intros w x. rewrite Rabs_mult.
        refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _)
                  (taylor1_bound G G1 G2 _ dG dG1 bG2 w (f i x))) _).
        apply Rle_of_eq. ring_paths.
      - rewrite (expectation_scal P _ _), (hvar i).
        pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ sp
                      (Rmult_le_pos _ _ sp B2p)) (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))) (hbeta i)).
        pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ sp (Rmult_le_pos _ _ sp B2p))
                      (abs_moment_le i)).
        assert (e : K = / s * (/ s * B2) / 2 * beta + 1 * (/ s * (/ s * B2) * 1))
          by (unfold K; field_paths; constructor; apply Rlt_Req_neq'; [exact hs | exact Rlt_0_2]).
        rewrite e. linarith. }
    pose proof (stein_row_sum P f hm hint1 G G1 B0 dG bG n (fun _ => K) tb) as t.
    (* [Σ E Xᵢ² = n], [E G' (W) = E g' (W / √n) / √n] and
       [E [W G (W)] = √n E [(W / √n) g (W / √n)]]. *)
    assert (ev : sum_range (fun k => expectation P (fun x => f k x * f k x)) n = s * s).
    { rewrite (path_forall _ (fun _ => 1) hvar), sum_range_const, ss, INR_of_nat. ring_paths. }
    pose proof (fun w => derivable_continuous_pt _ w _ (hd0 w)) as cg.
    pose proof (fun w => derivable_continuous_pt _ w _ (hd1 w)) as cg1.
    pose proof (measurable_normalized n).
    pose proof (measurable_real_continuous (normalized_sum f n) g1
                  (IsContinuous0 := iscontinuous_of_pt g1 cg1)).
    pose proof (integrable_bounded P _ B1 (fun x => b1 (normalized_sum f n x))).
    assert (eg1 : expectation P (fun x => G1 (row_sum f n x))
                  = / s * expectation P (fun x => g1 (normalized_sum f n x)))
      by exact (expectation_scal P (/ s) _).
    pose proof (measurable_real_continuous (normalized_sum f n) g
                  (IsContinuous0 := iscontinuous_of_pt g cg)).
    pose proof (fun k => integrable_abs (pmeasure P) (f k) (IsIntegrable0 := hint1 k)) as iab.
    pose proof (integrable_sum_range P _ iab n) as isab.
    assert (B0p : 0 ≤ B0) by exact (Rle_trans _ _ _ (Rabs_pos _) (b0 0)).
    pose proof (integrable_scal (pmeasure P) (B0 * / s) _ (IsIntegrable0 := isab)) as idom.
    assert (iNg : IsIntegrable (pmeasure P)
                    (fun x => normalized_sum f n x * g (normalized_sum f n x))).
    { refine (integrable_dominated (pmeasure P) _ _ (IsIntegrable0 := idom) _). intro x.
      change (normalized_sum f n x) with (sum_range (fun k => f k x) n / s).
      pose proof (sum_range_nonneg _ n (fun k _ => Rabs_pos (f k x))) as nn.
      rewrite (Rabs_pos_eq (B0 / s * _)) by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ B0p sp) nn).
      rewrite !Rabs_mult, (Rabs_pos_eq _ sp).
      pose proof (Rabs_sum_range_le (fun k => f k x) n) as a.
      pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (g (sum_range (fun k => f k x) n / s)))
                    (Rmult_le_compat_r _ _ _ sp a)) as m1.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ nn sp)
                    (b0 (sum_range (fun k => f k x) n / s))) as m2.
      refine (Rle_trans _ _ _ m1 (Rle_trans _ _ _ m2 (Rle_of_eq _ _ _))). ring_paths. }
    assert (ewg : expectation P (fun x => row_sum f n x * G (row_sum f n x))
                  = s * expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x))).
    { rewrite <- (expectation_scal P s _). apply ap. apply path_forall; intro x.
      change (row_sum f n x * g (row_sum f n x / s)
              = s * (row_sum f n x / s * g (row_sum f n x / s))).
      field_paths. apply Rlt_Req_neq'; exact hs. }
    rewrite ev, eg1, ewg, sum_range_const, <- INR_of_nat, <- ss in t.
    set (a := expectation P (fun x => g1 (normalized_sum f n x))) in *.
    set (b := expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x))) in *.
    assert (e1 : s * s * (/ s * a) - s * b = s * (a - b))
      by (field_paths; apply Rlt_Req_neq'; exact hs).
    rewrite e1, Rabs_mult, (Rabs_pos_eq s (Rlt_le_incl _ _ hs)) in t.
    assert (e2 : s * s * K = s * (B2 * (1 + beta / 2) / s))
      by (unfold K; field_paths; constructor; apply Rlt_Req_neq'; [exact hs | exact Rlt_0_2]).
    rewrite e2 in t. exact (Rmult_le_reg_l _ _ _ hs t).
  Qed.

  (** * 3. The bound and the limit *)

  Theorem clt_bound (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c) (n : nat) (hn : (0 < n)%nat)
    : Rabs (expectation P (fun x => h (normalized_sum f n x)) - c)
      ≤ 3 * (2 * (Hb + Rabs c) + Hd) * (1 + beta / 2) / sqrt (INR n).
  Proof.
    pose proof (measurable_normalized n).
    pose proof (integrable_scal (pmeasure P) (/ sqrt (INR n)) _
                  (IsIntegrable0 := integrable_sum_range P f hint1 n)) as i.
    pose proof (transport (IsIntegrable (pmeasure P))
                  (path_forall _ (normalized_sum f n) (fun x => Rmult_comm _ _)) i).
    exact (stein_transfer P (normalized_sum f n) h h' hd Hb Hd hb hb1 c hN _
             (fun g g1 g2 d0 d1 b0 b1 b2 => stein_step g g1 g2 _ _ _ d0 d1 b0 b1 b2 n hn)).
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

(** * 4. Examples *)

(** With one variable, the normalised sum is that variable over [√1]. *)
Example normalized_sum_one {X : Type} (f : nat -> X -> R) (x : X)
  : normalized_sum f 1 x = (0 + f 0%nat x) / sqrt (INR 1)
  := idpath.

(** With two variables, their sum over [√2]. *)
Example normalized_sum_two {X : Type} (f : nat -> X -> R) (x : X)
  : normalized_sum f 2 x = (0 + f 0%nat x + f 1%nat x) / sqrt (INR 2)
  := idpath.
