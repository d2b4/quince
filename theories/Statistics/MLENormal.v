(** Asymptotic normality of maximum likelihood. Let [Y k] be
    independent observations with one law [p θ₀ μ], for a regular model
    [p] (FisherInformation), and let the score [ℓ'(θ, x)] have the
    θ-derivative [ℓ''], and [ℓ''] the θ-derivative [ℓ'''], within [δ] of
    [θ₀], with [|ℓ'''| ≤ M] there for an [M] integrable under [p θ₀],
    and [E_θ₀ ℓ''(θ₀) = - I(θ₀) < 0]. If estimators [θ̂ₙ] tend to [θ₀]
    in probability and are roots of the score sum
    [Sₙ(θ) = Σ_{k ≤ n} ℓ'(θ, Y k)] on events [Eₙ] with [P (Eₙ) → 1], then
    [√(I (n + 1)) (θ̂ₙ - θ₀) → N(0, 1)] in law ([mle_asymptotic_normal]).

    Write [Δ = θ̂ₙ - θ₀], [c = √I √(n+1)], [Tₙ = c Δ], [S₀ = Sₙ(θ₀)] and
    [D = Σ ℓ''(θ₀, Y k)]. MLELocal's factor
    [hₙ = (- D + (S₀ + Δ D) / Δ) / c²] ([mle_factor]) satisfies
    [Tₙ hₙ = S₀ / c] on [Eₙ], also when [Δ = 0] since then [S₀ = 0]
    ([mle_factor_mult]). Near [θ₀], TaylorLocal's [taylor_local]
    summed over the sample gives [|S₀ + Δ D| ≤ Δ² Σ M(Y k)] on [Eₙ]
    ([score_sum_taylor]), so [|hₙ - 1| ≤ |- D / c² - 1| + |Δ| Σ M(Y k) / c²]
    ([mle_factor_dist]); by the strong law ([sample_average_cv]) [- D / c²]
    tends to [1] and [Σ M(Y k) / c²] to [E M / I] almost surely, so
    [hₙ → 1] in probability. Then [Tₙ hₙ] has the limit law of
    [S₀ / c], which is [N(0, 1)] ([score_clt]); [inv_clip hₙ → 1], so
    [Tₙ hₙ inv_clip hₙ → N(0, 1)] ([weak_conv_mult_one]), and that
    product equals [Tₙ] off [|hₙ - 1| > ½].

    Original. Steps 2 to 4 of the route in the repository's hints for
    section 22, "Maximum likelihood (b)", which follows the heuristic
    proof of Balakrishnan, 36-705 Intermediate Statistics, Lecture 19
    (CMU, Fall 2019), Theorem 19.1 (p. 19-3). Theorem 19.1 is for the
    maximum likelihood estimator under the notes' conditions 1–5, three
    derivatives of [p(x; θ)], differentiation under the integral,
    identifiability and [θ] interior, from which the notes say its
    consistency follows. Here consistency in probability and the root
    property on [Eₙ] are hypotheses, as are the identity
    [E_θ₀ ℓ'' = - I], the bound [|ℓ'''| ≤ M] and the measurability of
    [θ̂ₙ] and the events [Eₙ]; the limit is the standardised
    [N(0, 1)] where the notes have [√n (θ̂ - θ) → N(0, 1/I(θ))].

    Contents:
    1. Asymptotic normality

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum Projective
  OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Derivatives Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure Integrable
  MeasurableReal MeasurableInverse FiniteMeasure MeasureMonotone Pushforward ChangeOfVariables WithDensity AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  WeakConvergence Independence
  IndependentSample NormalDensity DensityMeasure CentralLimitWeak ConvergenceInProbability SlutskyLaw
  ProbabilityAlgebra NullEvents.
From Quince.Statistics Require Import FisherInformation WaldSample ScoreNormal MLELocal.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section MLENormal.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (p p' : R -> X -> R) `{!IsRegularModel mu p p'} (th0 : R)
    `{!IsMeasurableMap (p th0)} `{!IsMeasurableMap (score p p' th0)}
    (l2 l3 : R -> X -> R) (M : X -> R) (delta : R)
    (hd1 : forall th x, Rabs (th - th0) < delta -> derivable_pt_lim (fun s => score p p' s x) th (l2 th x))
    (hd2 : forall th x, Rabs (th - th0) < delta -> derivable_pt_lim (fun s => l2 s x) th (l3 th x))
    (hM : forall th x, Rabs (th - th0) < delta -> Rabs (l3 th x) ≤ M x)
    {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Y : nat -> Om -> X) (hY : forall k, IsMeasurableMap (Y k)).

  #[local] Existing Instance measurable_std_normal_density.

  (** * 1. Asymptotic normality *)

  Theorem mle_asymptotic_normal (hdelta : 0 < delta) (hind : IndependentSeq P Y)
    (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
    (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0))
    `{!IsMeasurableMap (l2 th0)} `{!IsMeasurableMap M}
    `{!IsIntegrable mu (fun x => l2 th0 x * p th0 x)} `{!IsIntegrable mu (fun x => M x * p th0 x)}
    (g : X -> R) `{!IsIntegrable mu g} (dg : R) (hdg : 0 < dg)
    (hdom : forall s x, Rabs (s - th0) < dg -> Rabs (p' s x) ≤ g x)
    `{!IsIntegrable mu (fun x => score p p' th0 x * score p p' th0 x * p th0 x)}
    (hI : 0 < fisher_info mu p p' th0)
    (hinfo : model_expect mu p th0 (l2 th0) = - fisher_info mu p p' th0)
    (that : nat -> Om -> R) `{forall n, IsMeasurableMap (that n)}
    (hc : converges_in_probability P that (fun _ => th0))
    (E : nat -> Om -> HProp) (mE : forall n, is_measurable (E n)) (pE : Un_cv (fun n => P (E n)) 1)
    (hroot : forall n w, E n w -> sum_range (fun k => score p p' (that n w) (Y k w)) (S n) = 0)
    : weak_conv (fun n => law P (fun w => sqrt (fisher_info mu p p' th0) * sqrt (INR (S n))
                                          * (that n w - th0)))
        (dprob (normal_density 0 1 Rlt_0_1)).
  Proof.
    set (I := fisher_info mu p p' th0) in *.
    set (c := fun n => sqrt I * sqrt (INR (S n))).
    set (S0 := fun n w => sum_range (fun k => score p p' th0 (Y k w)) (S n)).
    set (D := fun n w => sum_range (fun k => l2 th0 (Y k w)) (S n)).
    set (Rs := fun n w => sum_range (fun k => M (Y k w)) (S n)).
    set (dl := fun n w => that n w - th0).
    set (h := fun n w => mle_factor (S0 n w) (D n w) (dl n w) (c n)).
    pose proof (_ : IsMeasurableMap (score p p' th0)) as ms.
    pose proof (fun k => measurable_compose (Y k) (score p p' th0) (IsMeasurableMap0 := hY k)) as m1.
    pose proof (fun k => measurable_compose (Y k) (l2 th0) (IsMeasurableMap0 := hY k)) as m2.
    pose proof (fun k => measurable_compose (Y k) M (IsMeasurableMap0 := hY k)) as m3.
    pose proof (fun n => MeasurableReal.measurable_sum_range _ m1 (S n)) as mS0.
    pose proof (fun n => MeasurableReal.measurable_sum_range _ m2 (S n)) as mD.
    pose proof (fun n => MeasurableReal.measurable_sum_range _ m3 (S n)) as mR.
    change (forall n, IsMeasurableMap (S0 n)) in mS0.
    change (forall n, IsMeasurableMap (D n)) in mD.
    change (forall n, IsMeasurableMap (Rs n)) in mR.
    assert (mdl : forall n, IsMeasurableMap (dl n))
      by (intro n; exact (measurable_real_plus (that n) (fun _ => - th0))).
    assert (mh : forall n, IsMeasurableMap (h n))
      by (intro n; exact (measurable_mle_factor (S0 n) (D n) (dl n) (c n))).
    assert (cpos : forall n, 0 < c n)
      by (intro n; exact (Rmult_lt_0_compat _ _ (sqrt_lt_pos _ hI) (sqrt_lt_pos _ (INR_S_pos n)))).
    assert (cnz : forall n, c n <> 0)
      by (intros n z; pose proof (cpos n) as k; rewrite z in k; exact (Rlt_irrefl 0 k)).
    assert (Inz : I <> 0) by (intro z; rewrite z in hI; exact (Rlt_irrefl 0 hI)).
    (* [/ c² = / I · / (n+1)]. *)
    assert (icc : forall n, / (c n * c n) = / I * / INR (S n)).
    { intro n. assert (mnz : INR (S n) <> 0)
        by (intro z; pose proof (INR_S_pos n) as k; rewrite z in k; exact (Rlt_irrefl 0 k)).
      assert (e : c n * c n = I * INR (S n)).
      { unfold c. assert (e1 : sqrt I * sqrt (INR (S n)) * (sqrt I * sqrt (INR (S n)))
                               = (sqrt I * sqrt I) * (sqrt (INR (S n)) * sqrt (INR (S n))))
          by cring_paths.
        rewrite e1, (sqrt_sqrt _ (Rlt_le_incl _ _ hI)), (sqrt_sqrt _ (Rlt_le_incl _ _ (INR_S_pos n))).
        reflexivity. }
      assert (inz : I * INR (S n) <> 0) by (rewrite <- e; intro z; exact (cnz n (square_zero _ z))).
      rewrite e.
      assert (e2 : / (I * INR (S n)) = (I / I) * (INR (S n) / INR (S n)) * / (I * INR (S n)))
        by (rewrite (Rinv_l I Inz), (Rinv_l _ mnz); cring_paths).
      assert (e3 : (I / I) * (INR (S n) / INR (S n)) * / (I * INR (S n))
                   = / I * / INR (S n) * ((I * INR (S n)) / (I * INR (S n)))) by cring_paths.
      rewrite e2, e3, (Rinv_l _ inz). cring_paths. }
    (* The strong law for [ℓ''] and for [M]. *)
    pose proof (fun x => Rlt_le_incl _ _ (regular_pos mu th0 x)) as hq.
    pose proof (pairwise_of_independent_seq P Y hind) as hpw.
    assert (cA : converges_in_probability P (fun n w => - D n w * / (c n * c n)) (fun _ => 1)).
    { pose proof (sample_average_cv mu (p th0) hq P Y hpw hident hlaw (l2 th0)) as cv.
      assert (mA : forall n, IsMeasurableMap (fun w => - D n w * / (c n * c n)))
        by (intro n; exact (measurable_real_mult (fun w => - D n w) (fun _ => / (c n * c n))
                              (IsMeasurableMap0 := measurable_real_opp (D n) (IsMeasurableMap0 := mD n)))).
      refine (converges_in_probability_of_as P _ (fun _ => 1) (ae_mono _ _ _ _ cv)). intros w cw.
      pose proof (CV_mult _ _ _ _ cw (Un_cv_const (- / I))) as k. cbv beta in k.
      change (Un_cv (fun n => D n w * / INR (S n) * - / I) (model_expect mu p th0 (l2 th0) * - / I)) in k.
      rewrite hinfo in k.
      assert (e : - I * - / I = I / I) by cring_paths. rewrite (Rinv_l I Inz) in e. rewrite e in k.
      refine (Un_cv_ext _ _ _ _ k). intro n. rewrite icc. cring_paths. }
    assert (cR : converges_in_probability P (fun n w => Rs n w * / (c n * c n))
                   (fun _ => integral mu (fun x => M x * p th0 x) * / I)).
    { pose proof (sample_average_cv mu (p th0) hq P Y hpw hident hlaw M) as cv.
      assert (mB : forall n, IsMeasurableMap (fun w => Rs n w * / (c n * c n)))
        by (intro n; exact (measurable_real_mult (Rs n) (fun _ => / (c n * c n)))).
      refine (converges_in_probability_of_as P _ _ (ae_mono _ _ _ _ cv)). intros w cw.
      pose proof (CV_mult _ _ _ _ cw (Un_cv_const (/ I))) as k. cbv beta in k.
      refine (Un_cv_ext _ _ _ _ k). intro n. rewrite icc. unfold Rs. cring_paths. }
    (* The factor tends to [1]. *)
    assert (hh : converges_in_probability P h (fun _ => 1)).
    { assert (hdh : 0 < delta / 2) by exact (Rhalf_pos _ hdelta).
      pose (B := fun n => join (complement (E n)) (level_gt (fun w => Rdist (that n w) th0) (delta / 2))).
      assert (mB : forall n, is_measurable (B n))
        by (intro n; exact (measurable_join _ _ (measurable_compl _ (mE n)) (measurable_far _ _ _ _ _))).
      assert (pB : Un_cv (fun n => P (B n)) 0)
        by exact (prob_join_cv P _ _ (fun n => measurable_compl _ (mE n)) (fun n => measurable_far _ _ _ _ _)
                    (prob_compl_cv P E mE pE) (hc _ hdh)).
      assert (mA : forall n, IsMeasurableMap (fun w => - D n w * / (c n * c n)))
        by (intro n; exact (measurable_real_mult (fun w => - D n w) (fun _ => / (c n * c n))
                              (IsMeasurableMap0 := measurable_real_opp (D n) (IsMeasurableMap0 := mD n)))).
      assert (mR' : forall n, IsMeasurableMap (fun w => Rs n w * / (c n * c n)))
        by (intro n; exact (measurable_real_mult (Rs n) (fun _ => / (c n * c n)))).
      assert (mA1 : forall n, IsMeasurableMap (fun w => Rdist (- D n w * / (c n * c n)) 1))
        by (intro n; exact (measurable_real_dist _ (fun _ => 1))).
      assert (madl : forall n, IsMeasurableMap (fun w => Rabs (dl n w)))
        by (intro n; exact (measurable_real_abs (dl n))).
      assert (mb : forall n, IsMeasurableMap (fun w => Rabs (dl n w) * (Rs n w * / (c n * c n))))
        by (intro n; exact (measurable_real_mult (fun w => Rabs (dl n w)) (fun w => Rs n w * / (c n * c n)))).
      assert (mf : forall n, IsMeasurableMap
                     (fun w => Rdist (- D n w * / (c n * c n)) 1 + Rabs (dl n w) * (Rs n w * / (c n * c n))))
        by (intro n; exact (measurable_real_plus _ _)).
      assert (z0 : forall u : R, u - 0 = u) by (intro u; cring_paths).
      assert (cA1 : converges_in_probability P (fun n w => Rdist (- D n w * / (c n * c n)) 1) (fun _ => 0)).
      { refine (close_in_probability_le P _ _ _ _ _ cA). intros n w.
        unfold Rdist at 1. rewrite z0, (Rabs_pos_eq _ (Rabs_pos _)). exact (Rle_refl _). }
      assert (cdl : converges_in_probability P (fun n w => Rabs (dl n w)) (fun _ => 0)).
      { refine (close_in_probability_le P _ _ that (fun _ _ => th0) _ hc). intros n w.
        unfold Rdist at 1. rewrite z0, (Rabs_pos_eq _ (Rabs_pos _)). exact (Rle_refl _). }
      pose proof (converges_in_probability_plus_zero P _ _ cA1
                    (converges_in_probability_mult_zero P _ _ _ cdl cR)) as cf.
      refine (close_off P h (fun _ _ => 1) _ (fun _ _ => 0) 1 Rlt_0_1 B mB pB _ cf).
      intros n w nb.
      assert (ew : E n w).
      { destruct (LEM (E n w) _) as [e | e]; [exact e | exact (Empty_rec (nb (tr (inl e))))]. }
      assert (nf : Rdist (that n w) th0 ≤ delta / 2).
      { destruct (Rle_lt_dec (Rdist (that n w) th0) (delta / 2)) as [l | l];
          [exact l | exact (Empty_rec (nb (tr (inr l))))]. }
      assert (near : Rabs (that n w - th0) < delta).
      { pose proof (Rhalf_lt_self _ hdelta). unfold Rdist in nf. linarith. }
      assert (hr : 0 ≤ Rs n w).
      { refine (sum_range_nonneg _ _ _). intros k _.
        refine (Rle_trans _ _ _ (Rabs_pos _) (hM th0 _ _)).
        assert (z : th0 - th0 = 0) by cring_paths. rewrite z, Rabs_R0. exact hdelta. }
      assert (ht : Rabs (S0 n w + dl n w * D n w) ≤ dl n w * dl n w * Rs n w).
      { pose proof (score_sum_taylor p p' th0 l2 l3 M delta hd1 hd2 hM Y n (that n w) near w) as k. rewrite (hroot n w ew) in k.
        assert (e : 0 - S0 n w - (that n w - th0) * D n w = - (S0 n w + dl n w * D n w))
          by (unfold dl; cring_paths).
        change (Rabs (0 - S0 n w - (that n w - th0) * D n w) ≤ dl n w * dl n w * Rs n w) in k.
        rewrite e, Rabs_Ropp in k. exact k. }
      refine (Rle_trans _ _ _ (mle_factor_dist _ _ _ _ _ hr ht) _).
      assert (e0 : forall u, Rdist u 0 = Rabs u) by (intro u; unfold Rdist; rewrite z0; reflexivity).
      rewrite Rmult_1_l, e0. exact (Rle_abs _). }
    (* [Tₙ hₙ = S₀ / c] on [Eₙ], so [Tₙ hₙ → N(0, 1)]. *)
    assert (hident' : IdenticalLaws P Y).
    { intros k V mV. exact (ap (fun Q => Q V) (hident k)). }
    pose proof (score_clt mu p p' th0 P Y hY hind hident' hlaw g dg hdg hdom hI) as wz.
    assert (mZ : forall n, IsMeasurableMap (fun w => S0 n w * / c n))
      by (intro n; exact (measurable_real_mult (S0 n) (fun _ => / c n))).
    assert (mT : forall n, IsMeasurableMap (fun w => c n * dl n w))
      by (intro n; exact (measurable_real_mult (fun _ => c n) (dl n))).
    assert (mTh : forall n, IsMeasurableMap (fun w => c n * dl n w * h n w))
      by (intro n; exact (measurable_real_mult (fun w => c n * dl n w) (h n))).
    assert (cz : close_in_probability P (fun n w => S0 n w * / c n) (fun n w => c n * dl n w * h n w)).
    { refine (close_off_eq P _ _ (fun n => complement (E n)) (fun n => measurable_compl _ (mE n))
                (prob_compl_cv P E mE pE) _).
      intros n w nb.
      assert (ew : E n w).
      { destruct (LEM (E n w) _) as [e | e]; [exact e | exact (Empty_rec (nb e))]. }
      unfold h. refine (_ @ (mle_factor_mult _ _ _ _ (cnz n) _)^); [reflexivity |].
      intro z. assert (t : that n w = th0).
      { unfold dl in z. assert (e : that n w = that n w - th0 + th0) by cring_paths.
        rewrite e, z. cring_paths. }
      pose proof (hroot n w ew) as r. rewrite t in r. exact r. }
    change (weak_conv (fun n => law P (fun w => S0 n w * / c n)) (dprob (normal_density 0 1 Rlt_0_1)))
      in wz.
    pose proof (weak_conv_of_close P (fun n w => S0 n w * / c n) (fun n w => c n * dl n w * h n w)
                  (dprob (normal_density 0 1 Rlt_0_1)) wz cz) as wth.
    (* Slutsky with [inv_clip hₙ → 1]. *)
    pose proof (fun n => measurable_inv_clip (h n)) as mic.
    pose proof (weak_conv_mult_one P (fun n w => c n * dl n w * h n w) (fun n w => inv_clip (h n w)) _
                  wth (converges_in_probability_inv_clip P h hh)) as wtc.
    assert (mTc : forall n, IsMeasurableMap (fun w => c n * dl n w * h n w * inv_clip (h n w)))
      by (intro n; exact (measurable_real_mult (fun w => c n * dl n w * h n w) (fun w => inv_clip (h n w)))).
    refine (weak_conv_of_close P _ (fun n w => c n * dl n w) _ wtc _).
    refine (close_off_eq P _ _ (fun n => level_gt (fun w => Rdist (h n w) 1) (/ 2))
              (fun n => measurable_far _ _ _ _ _) (hh (/ 2) (Rinv_pos _ Rlt_0_2)) _).
    intros n w nb.
    assert (l : Rdist (h n w) 1 ≤ / 2).
    { destruct (Rle_lt_dec (Rdist (h n w) 1) (/ 2)) as [l | l]; [exact l | exact (Empty_rec (nb l))]. }
    assert (hl : / 2 ≤ h n w).
    { unfold Rdist in l. pose proof (Rle_abs (1 - h n w)) as k.
      assert (e : Rabs (1 - h n w) = Rabs (h n w - 1)) by (rewrite <- Rabs_Ropp; apply ap; cring_paths).
      rewrite e in k. pose proof (Rhalf_sum 1). linarith. }
    assert (hz : h n w <> 0).
    { intro z. rewrite z in hl. pose proof (Rinv_pos _ Rlt_0_2). linarith. }
    unfold inv_clip. rewrite (Rmax_left _ _ hl).
    assert (e : c n * dl n w * h n w * / h n w = c n * dl n w * (h n w / h n w)) by cring_paths.
    rewrite e, (Rinv_l _ hz). cring_paths.
  Qed.

End MLENormal.

End Classical.
