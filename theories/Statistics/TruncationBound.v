(** The truncation bound for characteristic functions: for a
    probability measure [Q] on [R] and [u > 0],
    [Q {|x| > 2/u} ≤ (1/u) ∫_{-u}^{u} (1 - Re φ(t)) dt]
    ([truncation_bound]), the step from [φₙ → φ] to tightness in Lévy's
    continuity theorem.

    The exchange of the [t]-integral with the expectation is done with
    Riemann sums rather than Fubini. Cut [[-u, u]] into [n + 1] pieces
    of length [h] and take [M] with [Q (|x| > M)] small. On a piece
    [|cos (s x) - cos (t x)| ≤ h M + 2 [|x| > M]]
    (Statistics/CharFnRiemann's [cos_scale_dist]), so
    for each [x] the Riemann sum of [1 - cos (· x)] plus
    [2u (h M + 2 [|x| > M])] is an upper sum (Analysis/RiemannSum's [riemann_upper]),
    at least
    [∫_{-u}^{u} (1 - cos (t x)) dt = 2u - 2 sin (u x) / x], which is at
    least [u] when [|x| > 2/u] ([one_minus_cos_upper]). The expectation of
    the Riemann sum is the Riemann sum of [1 - Re φ]
    (Statistics/CharFnRiemann's [expectation_riemann_cos]), and that, less
    [2u (h M + 2 Q (|x| > M))], is a lower sum of [1 - Re φ]
    ([riemann_lower], [re_char_fn_dist]), so below the integral. Hence
    [u Q (|x| > 2/u) ≤ ∫ + 4u (h M + 2 Q (|x| > M))]
    ([truncation_approx]), and the error is as small as we like.

    Original. The statement is that of Mathlib's
    [measureReal_abs_gt_le_integral_charFun] (Mathlib commit 56a00585,
    [Mathlib/MeasureTheory/Measure/IntegralCharFun.lean]) at [r = 2/u],
    which is proved there by Fubini and [sinc]; the Riemann-sum proof is
    this library's. Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.4,
    use the bound for tightness in Lévy's continuity theorem.

    Contents:
    1. The truncation bound

    Layer: Statistics.
    Dependencies: Statistics CharFnRiemann, CharFnContinuity,
    CharacteristicFunction; Probability Slutsky, LebesgueExpectation,
    ProbabilityMeasure; Measure IndicatorReal, Integrable, MeasurableReal,
    Borel, MeasurableMap, SigmaAlgebra; Analysis RiemannSum, Integral,
    DarbouxSums, TrigBounds, TrigSeries, Complex, Continuity; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle; Hierarchy Operations, Notations; HoTT Basics, Types,
    Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)


From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Complex TrigSeries TrigBounds DarbouxSums Integral
  RiemannSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Slutsky.
From Quince.Statistics Require Import CharacteristicFunction CharFnContinuity CharFnRiemann.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Truncation.

  Context `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}.

  (** * 1. The truncation bound *)

  Lemma truncation_approx (u I M : R) (n : nat) (hu : 0 < u) (M0 : 0 ≤ M)
    (hI : is_integral (fun t => 1 - Re (char_fn Q t)) (- u) u I)
    : u * Q (level_gt (fun x : R => Rabs x) (2 / u))
      ≤ I + 4 * u * (2 * u / INR (S n) * M + 2 * Q (level_gt (fun x : R => Rabs x) M)).
  Proof.
    pose proof (INR_S_pos n) as N0. set (N := INR (S n)) in *.
    set (h := 2 * u / N).
    assert (h0 : 0 ≤ h)
      by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 hu) N0)).
    assert (Nh : N * h = 2 * u) by (unfold h; field_paths; exact (Rlt_Req_neq' _ N0)).
    assert (pb : u = - u + N * h) by (rewrite Nh; ring_paths).
    set (A := level_gt (fun x : R => Rabs x) (2 / u)).
    set (B := level_gt (fun x : R => Rabs x) M).
    set (e := h * M + 2 * Q B).
    (* The Riemann sum of [1 - Re φ], less [2u e], is a lower sum. *)
    assert (hf : forall y z, z ≤ y -> y ≤ z + h -> z + h ≤ u
                 -> (1 - Re (char_fn Q z)) - e ≤ 1 - Re (char_fn Q y)).
    { intros y z h1 h2 _.
      assert (yz : Rabs (y - z) ≤ h) by (apply Rabs_le; linarith).
      pose proof (re_char_fn_dist Q M h y z M0 yz) as d.
      pose proof (Rle_abs (Re (char_fn Q y) - Re (char_fn Q z))).
      change (Rabs (Re (char_fn Q y) - Re (char_fn Q z)) ≤ h * M + 2 * Q B) in d.
      unfold e. linarith. }
    pose proof (riemann_lower (fun t => 1 - Re (char_fn Q t)) e h u h0 hf (S n) (- u) u pb
                  (Rle_refl u)) as lo.
    pose proof (fst hI _ lo) as lI. rewrite riemann_sum_one_minus in lI. fold N in lI.
    rewrite Nh in lI.
    (* Pointwise, [u [|x| > 2/u]] is below an upper sum of [1 - cos (· x)]. *)
    assert (pt : forall x, u * rind A x
                           ≤ (2 * u + 2 * u * (h * M))
                             + (- riemann_sum (fun t => cos (t * x)) (- u) h (S n)
                                + (2 * u * 2) * rind B x)).
    { intro x.
      assert (cn : forall t, 0 ≤ 1 - cos (t * x)).
      { intro t. pose proof (cos_abs_le (t * x)). pose proof (Rle_abs (cos (t * x))). linarith. }
      pose proof (riemann_sum_nonneg (fun t => 1 - cos (t * x)) (- u) h h0 cn (S n)) as rn.
      rewrite riemann_sum_one_minus in rn. fold N in rn. rewrite Nh in rn.
      assert (rB : 0 ≤ rind B x) by exact (rind_nonneg B x).
      set (r := riemann_sum (fun t => cos (t * x)) (- u) h (S n)) in *.
      assert (hM0 : 0 ≤ h * M) by exact (Rmult_le_pos _ _ h0 M0).
      destruct (LEM (A x) _) as [a | na].
      - rewrite (rind_in A x a).
        assert (hfx : forall y z, z ≤ y -> y ≤ z + h -> z + h ≤ u
                      -> 1 - cos (y * x) ≤ 1 - cos (z * x) + (h * M + 2 * rind B x)).
        { intros y z h1 h2 _.
          assert (yz : Rabs (z - y) ≤ h) by (apply Rabs_le; linarith).
          pose proof (cos_scale_dist M h z y x M0 yz) as d.
          pose proof (Rle_abs (cos (z * x) - cos (y * x))).
          change (Rabs (cos (z * x) - cos (y * x)) ≤ h * M + 2 * rind B x) in d. linarith. }
        pose proof (riemann_upper (fun t => 1 - cos (t * x)) _ h u h0 hfx (S n) (- u) u pb
                      (Rle_refl u)) as up.
        pose proof (one_minus_cos_upper u x _ hu a up) as k.
        rewrite riemann_sum_one_minus in k. fold N r in k. rewrite Nh in k.
        assert (q : 2 * u - r + 2 * u * (h * M + 2 * rind B x)
                    = (2 * u + 2 * u * (h * M)) + (- r + (2 * u * 2) * rind B x)) by ring_paths.
        rewrite q in k. assert (q1 : u * 1 = u) by ring_paths. rewrite q1. exact k.
      - rewrite (rind_out A x na).
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hu) hM0).
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hu Rlt_0_2)) rB).
        assert (q1 : u * 0 = 0) by ring_paths. rewrite q1. linarith. }
    (* Take expectations. *)
    pose proof (measurable_abs_gt idmap _ (2 / u) : is_measurable A) as mA.
    pose proof (measurable_abs_gt idmap _ M : is_measurable B) as mB.
    assert (rb : forall (C : R -> HProp) x, Rabs (rind C x) ≤ 1).
    { intros C x. pose proof Rlt_0_1. destruct (LEM (C x) _) as [a | na].
      - rewrite (rind_in C x a). apply Rabs_le; linarith.
      - rewrite (rind_out C x na). apply Rabs_le; linarith. }
    pose proof (measurable_rind A mA). pose proof (measurable_rind B mB).
    pose proof (integrable_scal_bounded Q u (rind A) (rb A)).
    pose proof (integrable_scal_bounded Q (2 * u * 2) (rind B) (rb B)) as iB.
    pose proof (integrable_riemann_cos Q (- u) h (S n)).
    pose proof (integrable_opp (pmeasure Q)
                  (fun x => riemann_sum (fun t => cos (t * x)) (- u) h (S n))) as io.
    pose proof (integrable_plus (pmeasure Q) _ _ (IsIntegrable0 := io) (IsIntegrable1 := iB)) as i2.
    pose proof (integrable_const Q (2 * u + 2 * u * (h * M))) as ic.
    pose proof (integrable_plus (pmeasure Q) _ _ (IsIntegrable0 := ic) (IsIntegrable1 := i2)).
    pose proof (expectation_mono Q _ _ pt) as m.
    rewrite (expectation_scal Q u (rind A)), (expectation_rind Q A mA) in m.
    rewrite (expectation_plus Q (fun _ => 2 * u + 2 * u * (h * M))
               (fun x => - riemann_sum (fun t => cos (t * x)) (- u) h (S n)
                         + 2 * u * 2 * rind B x)) in m.
    rewrite expectation_const in m. 2: exact _.
    rewrite (expectation_plus Q (fun x => - riemann_sum (fun t => cos (t * x)) (- u) h (S n))
               (fun x => 2 * u * 2 * rind B x)) in m.
    rewrite (expectation_opp Q), (expectation_riemann_cos Q),
      (expectation_scal Q (2 * u * 2) (rind B)), (expectation_rind Q B mB) in m.
    assert (q : 4 * u * e = 2 * u * e + (2 * u * (h * M) + 2 * u * 2 * Q B))
      by (unfold e; ring_paths).
    rewrite q. linarith.
  Qed.

  Theorem truncation_bound (u I : R) (hu : 0 < u)
    (hI : is_integral (fun t => 1 - Re (char_fn Q t)) (- u) u I)
    : Q (level_gt (fun x : R => Rabs x) (2 / u)) ≤ / u * I.
  Proof.
    set (A := level_gt (fun x : R => Rabs x) (2 / u)).
    assert (k : u * Q A ≤ I).
    { apply Rle_of_le_plus. intros eps he.
      assert (u12 : 0 < 12 * u) by (pose proof Rlt_0_1; linarith).
      set (d := eps / (12 * u)).
      assert (d0 : 0 < d) by exact (Rdiv_pos _ _ he u12).
      (* [Q (|x| > M) < d] and [2u M / (n + 1) < d]. *)
      refine (Trunc_rec _ (tail_small Q d d0)). intros [M [M0 tM]].
      refine (Trunc_rec _ (archimedes (2 * u * M / d))). intros [n hn].
      pose proof (truncation_approx u I M n hu M0 hI) as t.
      pose proof (INR_S_pos n) as N0. set (N := INR (S n)) in *.
      set (p := 2 * u / N * M) in *.
      assert (hN : 2 * u * M / d < N)
        by (unfold N; change (INR (S n)) with (1 + INR n); pose proof Rlt_0_1; linarith).
      assert (pd : p < d).
      { refine (Rmult_lt_reg_l _ _ _ N0 _).
        assert (q1 : N * p = 2 * u * M / d * d)
          by (unfold p; field_paths; repeat split;
              first [exact (Rlt_Req_neq' _ N0) | exact (Rlt_Req_neq' _ d0)]).
        rewrite q1. refine (Rlt_le_trans _ _ _ (Rmult_lt_compat_r _ _ _ d0 hN) _).
        right. ring_paths. }
      assert (q2 : 12 * u * d = eps).
      { unfold d. generalize (12 * u) u12. intros w w0. field_paths. exact (Rlt_Req_neq' _ w0). }
      assert (four : (0 : R) < 4 * u) by (pose proof Rlt_0_1; linarith).
      assert (s3 : p + 2 * Q (level_gt (fun x : R => Rabs x) M) < 3 * d) by linarith.
      pose proof (Rmult_lt_compat_l _ _ _ four s3) as m.
      assert (q3 : 4 * u * (3 * d) = 12 * u * d) by ring_paths. rewrite q3, q2 in m.
      linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hu)) k) as m.
    assert (q : / u * (u * Q A) = Q A) by (field_paths; exact (Rlt_Req_neq' _ hu)).
    rewrite q in m. exact m.
  Qed.

End Truncation.
