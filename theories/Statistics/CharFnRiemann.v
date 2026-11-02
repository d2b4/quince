(** Riemann sums of characteristic functions, three steps of the
    truncation bound in Statistics/TruncationBound. The expectation of a
    Riemann sum of [cos (· x)] is the Riemann sum of [Re φ]
    ([expectation_riemann_cos]). If [|s - t| ≤ h] then
    [|cos (s x) - cos (t x)| ≤ h M + 2 [|x| > M]] ([cos_scale_dist]),
    and so [|Re φ(s) - Re φ(t)| ≤ h M + 2 Q (|x| > M)]
    ([re_char_fn_dist]), the bound of Statistics/CharFnContinuity with
    the step size kept. Every upper sum of [1 - cos (· x)] on [[-u, u]]
    is at least [2u - 2 sin (u x) / x], by Analysis/FTC with the primitive
    [t - sin (t x) / x], and so at least [u] when [|x| > 2/u]
    ([one_minus_cos_upper]).

    Original; the integral [∫_{-u}^{u} cos (t x) dt = 2 sin (u x) / x] is
    the computation behind Mathlib's [integral_charFun_Icc] (Mathlib
    commit 56a00585, [Mathlib/MeasureTheory/Measure/IntegralCharFun.lean]),
    for the statement only.

    Contents:
    1. Expectations of Riemann sums
    2. A modulus for [cos (t x)]
    3. The integral of [1 - cos (t x)]

    Layer: Statistics.
    Dependencies: Statistics CharacteristicFunction; Probability Slutsky,
    LebesgueExpectation, ProbabilityMeasure; Measure IndicatorReal,
    Integrable, MeasurableReal, Borel, MeasurableMap, SigmaAlgebra;
    Analysis RiemannSum, FTC, DarbouxSums, ChainRule, Derivatives,
    TrigBounds, TrigIdentities, TrigDerivative, TrigSeries, Complex,
    Continuity; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations; HoTT
    Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Complex TrigSeries TrigDerivative TrigIdentities
  TrigBounds Derivatives ChainRule DarbouxSums FTC RiemannSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Slutsky.
From Quince.Statistics Require Import CharacteristicFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CharFnRiemann.

  Context `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}.

  (** * 1. Expectations of Riemann sums *)

  Lemma integrable_riemann_cos (a h : R) (n : nat)
    : IsIntegrable (pmeasure Q) (fun x => riemann_sum (fun t => cos (t * x)) a h n).
  Proof.
    revert a. induction n as [| n IH]; intro a.
    - exact (integrable_const Q 0).
    - pose proof (measurable_cos_scale a).
      pose proof (integrable_scal_bounded Q h (fun x => cos (a * x)) (fun x => cos_abs_le _)).
      exact (integrable_plus (pmeasure Q) (fun x => h * cos (a * x))
               (fun x => riemann_sum (fun t => cos (t * x)) (a + h) h n)).
  Qed.

  Lemma expectation_riemann_cos (a h : R) (n : nat)
    : expectation Q (fun x => riemann_sum (fun t => cos (t * x)) a h n)
      = riemann_sum (fun t => Re (char_fn Q t)) a h n.
  Proof.
    revert a. induction n as [| n IH]; intro a.
    - exact (expectation_const Q 0).
    - pose proof (measurable_cos_scale a).
      pose proof (integrable_scal_bounded Q h (fun x => cos (a * x)) (fun x => cos_abs_le _)).
      pose proof (integrable_riemann_cos (a + h) h n).
      change (expectation Q (fun x => h * cos (a * x)
                                      + riemann_sum (fun t => cos (t * x)) (a + h) h n)
              = h * expectation Q (fun x => cos (a * x))
                + riemann_sum (fun t => Re (char_fn Q t)) (a + h) h n).
      rewrite (expectation_plus Q (fun x => h * cos (a * x))
                 (fun x => riemann_sum (fun t => cos (t * x)) (a + h) h n)),
        expectation_scal, IH.
      1: reflexivity. all: exact _.
  Qed.

  (** * 2. A modulus for [cos (t x)] *)

  (** [|cos (s x) - cos (t x)| ≤ h M + 2 [|x| > M]] when [|s - t| ≤ h]. *)
  Lemma cos_scale_dist (M h s t x : R) (M0 : 0 ≤ M) (hst : Rabs (s - t) ≤ h)
    : Rabs (cos (s * x) - cos (t * x)) ≤ h * M + 2 * rind (level_gt (fun y : R => Rabs y) M) x.
  Proof.
    set (A := level_gt (fun y : R => Rabs y) M).
    pose proof (Rabs_pos (s - t)) as p0.
    pose proof (Rmult_le_pos _ _ (Rle_trans _ _ _ p0 hst) M0) as c0.
    destruct (LEM (A x) _) as [a | n].
    - rewrite (rind_in A x a).
      pose proof (Rabs_triang (cos (s * x)) (- cos (t * x))) as k. rewrite Rabs_Ropp in k.
      pose proof (cos_abs_le (s * x)). pose proof (cos_abs_le (t * x)). cbn in k |- *. linarith.
    - rewrite (rind_out A x n).
      assert (xM : Rabs x ≤ M).
      { destruct (Rle_lt_dec (Rabs x) M) as [l | l]; [exact l | destruct (n l)]. }
      refine (Rle_trans _ _ _ (cos_lipschitz _ _) _).
      assert (e : s * x - t * x = (s - t) * x) by ring_paths. rewrite e, Rabs_mult.
      pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos x) hst).
      pose proof (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ p0 hst) xM).
      assert (z2 : (2 : R) * 0 = 0) by ring_paths. rewrite z2. linarith.
  Qed.

  Lemma re_char_fn_dist (M h s t : R) (M0 : 0 ≤ M) (hst : Rabs (s - t) ≤ h)
    : Rabs (Re (char_fn Q s) - Re (char_fn Q t))
      ≤ h * M + 2 * Q (level_gt (fun y : R => Rabs y) M).
  Proof.
    set (A := level_gt (fun y : R => Rabs y) M).
    pose proof (measurable_abs_gt idmap _ M : is_measurable A) as mA.
    pose proof (integrable_prind Q A mA). pose proof (measurable_rind A mA).
    pose proof (measurable_cos_scale s). pose proof (measurable_cos_scale t).
    pose proof (integrable_bounded Q (fun x => cos (s * x)) 1 (fun x => cos_abs_le _)) as i1.
    pose proof (integrable_bounded Q (fun x => cos (t * x)) 1 (fun x => cos_abs_le _)) as i2.
    assert (rb : forall x, Rabs (rind A x) ≤ 1).
    { intro x. pose proof Rlt_0_1. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). apply Rabs_le; linarith.
      - rewrite (rind_out A x n). apply Rabs_le; linarith. }
    pose proof (integrable_scal_bounded Q 2 (rind A) rb) as i3.
    pose proof (integrable_plus (pmeasure Q) (fun _ : R => h * M) (fun x => 2 * rind A x)) as i4.
    refine (Rle_trans _ _ _ (expectation_dist_le Q _ _ (fun x => h * M + 2 * rind A x)
                               (fun x => cos_scale_dist M h s t x M0 hst)) _).
    rewrite (expectation_plus Q (fun _ => h * M) (fun x => 2 * rind A x)), expectation_const,
      expectation_scal, (expectation_rind Q A mA).
    1: exact (Rle_refl _). all: exact _.
  Qed.

  (** * 3. The integral of [1 - cos (t x)] *)

  (** Every upper sum of [1 - cos (· x)] on [[-u, u]] is at least
      [2u - 2 sin (u x) / x], which is at least [u] when [|x| > 2/u]. *)
  Lemma one_minus_cos_upper (u x S : R) (hu : 0 < u) (hx : 2 / u < Rabs x)
    (hS : upper_sum (fun t => 1 - cos (t * x)) (- u) u S)
    : u ≤ S.
  Proof.
    assert (u2 : 0 < 2 / u) by exact (Rdiv_pos _ _ Rlt_0_2 hu).
    assert (x0 : x <> 0) by (intro p; rewrite p, Rabs_R0 in hx; linarith).
    assert (hlin : forall t, derivable_pt_lim (fun y => y * x) t x).
    { intro t. refine (derivable_pt_lim_ext (fun y => x * y) _ t _ (fun y => Rmult_comm _ _) _).
      exact (transport (derivable_pt_lim _ t) (Rmult_1_r x)
               (derivable_pt_lim_scal x _ t _ (derivable_pt_lim_id t))). }
    (* [t - sin (t x) / x] is a primitive of [1 - cos (t x)]. *)
    assert (hF : forall t, - u ≤ t -> t ≤ u
                 -> derivable_pt_lim (fun y => y - / x * sin (y * x)) t (1 - cos (t * x))).
    { intros t _ _.
      pose proof (derivable_pt_lim_minus (fun y => y) (fun y => / x * sin (y * x)) t _ _
                    (derivable_pt_lim_id t)
                    (derivable_pt_lim_scal (/ x) _ t _
                       (derivable_pt_lim_comp (fun y => y * x) sin t _ _ (hlin t)
                          (derivable_pt_lim_sin _)))) as k.
      refine (transport (derivable_pt_lim _ t) _ k). field_paths. exact (neq_not_Req _ _ x0). }
    pose proof (upper_ge_increment _ _ _ _ _ hS hF) as k. cbn beta in k.
    assert (e : - u * x = - (u * x)) by ring_paths. rewrite e, (fst (sin_cos_neg _)) in k.
    set (w := / x * sin (u * x)) in k.
    assert (q4 : / x * - sin (u * x) = - w) by (unfold w; ring_paths). rewrite q4 in k.
    (* [2 |w| ≤ u |w| |x| = u |sin (u x)| ≤ u]. *)
    assert (wx : w * x = sin (u * x)) by (unfold w; field_paths; exact (neq_not_Req _ _ x0)).
    assert (w1 : Rabs w * Rabs x ≤ 1) by (rewrite <- Rabs_mult, wx; exact (sin_abs_le _)).
    assert (ux : 2 < u * Rabs x).
    { pose proof (Rmult_lt_compat_l _ _ _ hu hx) as m.
      assert (q : u * (2 / u) = 2) by (field_paths; exact (Rlt_Req_neq' _ hu)).
      rewrite q in m. exact m. }
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos w) (Rlt_le_incl _ _ ux)) as m.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hu) w1) as m2.
    pose proof (Rle_abs w).
    assert (q1 : Rabs w * (u * Rabs x) = u * (Rabs w * Rabs x)) by ring_paths.
    assert (q2 : u * 1 = u) by ring_paths.
    assert (q3 : Rabs w * 2 = 2 * Rabs w) by ring_paths.
    rewrite q1, q3 in m. rewrite q2 in m2.
    linarith.
  Qed.

End CharFnRiemann.
