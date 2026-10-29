(** Step functions are dense in [Lᵖ] of Lebesgue measure on [R], for
    every [0 < p] ([step_dense_lp]). For [f] in [Lᵖ], the simple
    approximant [s - t] of Measure/SimpleDense has [∫ |f - (s - t)|ᵖ]
    small; Measure/SimpleStep gives step functions [gₛ], [gₜ] with
    [|s - gₛ| + |t - gₜ| ≤ B χ_D] and [λ(D)] small. Then
    [|f - (gₛ - gₜ)| ≤ |f - (s - t)| + B χ_D], so by
    [(a + b)ᵖ ≤ 2ᵖ (aᵖ + bᵖ)] the [p]-th power of [f - (gₛ - gₜ)] is
    dominated by an integrable function whose integral is below [εᵖ].

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), 3.47
    (p. 97), for [p = 1], and Exercise 7A.18 (p. 201), for
    [0 < p < ∞], read on the rendered pages. The bound through [2ᵖ]
    replaces the triangle inequality, which fails for [p < 1].

    [lp_perturb] states the estimate once, for Measure/ContinuousDense
    too.

    Contents:
    1. Density

    Layer: Measure.
    Dependencies: SimpleStep, StepFunction, LpIndicatorBound, ExtendedToReal, SimpleDense, SimpleFunction,
    LpIntegrable, IntegralLinear, Integrable, IntegralScaling,
    IndicatorReal, LebesgueBorel, Measure, MeasurableExtended,
    MeasurableReal, Borel, SigmaAlgebra, ExtendedSeries, ExtendedReal;
    Analysis Sequences, RealPower; Topology Space, Metric, RealMetric; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, MinMax; Hierarchy Operations, Notations, Orders,
    Subsets, Projective, List; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective List.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences RealPower.
From Quince.Topology Require Import Space Metric RealMetric.
From Quince.Measure Require Import ExtendedReal ExtendedSeries SigmaAlgebra Borel
  MeasurableReal Measure LebesgueBorel IndicatorReal Integrable IntegralLinear IntegralScaling
  LpIntegrable SimpleFunction SimpleDense MeasurableExtended ExtendedToReal StepFunction LpIndicatorBound SimpleStep.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance open_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Density *)

Section Dense.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The estimate the density theorems share: for [ε > 0] there is
      [a > 0], and for each [B ≥ 0] a [δ > 0], such that
      [|v| ≤ |u| + B χ_D] with [∫ |u|ᵖ < a] and [λ(D) ≤ δ] puts [v] in
      [Lᵖ] with [‖v‖ₚ < ε], since [|v|ᵖ ≤ 2ᵖ (|u|ᵖ + Bᵖ χ_D)]. *)
  Lemma lp_perturb (p : R) (hp : 0 < p) (eps : R) (he : 0 < eps)
    : {a : R & (0 < a) * forall B, 0 ≤ B -> {d : R & (0 < d)
        * forall (u v : R -> R) (D : R -> HProp), MeasurableMap.IsMeasurableMap v -> IsLp lebesgue p u
          -> lp_integral lebesgue p u < a -> is_measurable D -> lebesgue D ≤ of_real d
          -> (forall x, Rabs (v x) ≤ Rabs (u x) + B * rind D x)
          -> IsLp lebesgue p v * (lp_norm lebesgue p v < eps)}}%type.
  Proof.
    (** Constants: [∫ |v|ᵖ < 2ᵖ (a + a) = εᵖ]. *)
    pose (P2 := power (1 + 1) p).
    assert (pP2 : 0 < P2) by (apply power_pos; pose proof Rlt_0_1; linarith).
    pose (te := power eps p). assert (pte : 0 < te) by exact (power_pos eps p he).
    assert (two : (0 : R) < 1 + 1) by (pose proof Rlt_0_1; linarith).
    pose (a := te * / (P2 * (1 + 1))).
    assert (pa : 0 < a).
    { apply Rmult_lt_0_compat; [exact pte |]. apply Rinv_pos.
      exact (Rmult_lt_0_compat _ _ pP2 two). }
    assert (e2 : (P2 * (1 + 1)) * a = te).
    { unfold a. assert (nz : P2 * (1 + 1) <> 0).
      { intro z. pose proof (Rmult_lt_0_compat _ _ pP2 two) as q.
        rewrite z in q. exact (Rlt_irrefl 0 q). }
      transitivity (te * (/ (P2 * (1 + 1)) * (P2 * (1 + 1)))).
      1: ring_paths.
      rewrite (Rinv_l_left _ nz). ring_paths. }
    refine (a; (pa, fun B hB => _)).
    pose proof (power_nonneg B p) as hPB.
    assert (pB1 : 0 < power B p + 1) by (pose proof Rlt_0_1; linarith).
    pose (d := a * / (power B p + 1)).
    assert (pd : 0 < d) by exact (Rmult_lt_0_compat _ _ pa (Rinv_pos _ pB1)).
    assert (e1 : (power B p + 1) * d = a).
    { unfold d. transitivity (a * (/ (power B p + 1) * (power B p + 1))).
      1: ring_paths.
      rewrite (Rinv_l_left _ (fun z => Rlt_irrefl 0 (transport (fun r => 0 < r) z pB1))).
      ring_paths. }
    refine (d; (pd, fun u v D mv iu Lu mD lD pw => _)).
    assert (fD : lebesgue D <> infty) by exact (finite_le _ _ lD (of_real_ne_infty _)).
    pose (F := fun x => P2 * (power (Rabs (u x)) p + power B p * rind D x)).
    assert (pp : forall x, power (Rabs (v x)) p ≤ F x).
    { intro x. pose proof (Rmult_le_pos _ _ hB (rind_nonneg D x)) as hb.
      refine (Rle_trans _ _ _ (power_le_base _ _ _ (Rlt_le_incl _ _ hp) (pw x)) _).
      refine (Rle_trans _ _ _ (power_plus_le _ _ _ (Rabs_pos _) hb hp) _).
      rewrite (power_rind_mult B p hB hp D x). exact (Rle_refl _). }
    pose proof (@lp_integrable _ _ _ _ lebesgue p u iu) as i1.
    pose proof (integrable_rind lebesgue D mD fD) as i2.
    assert (iF : IsIntegrable lebesgue F) by (unfold F; exact _).
    assert (iv : IsLp lebesgue p v).
    { split; [exact _ |].
      pose proof (measurable_power p hp v).
      apply (integrable_dominated lebesgue _ F). intro x.
      rewrite (Rabs_pos_eq _ (power_nonneg _ _)).
      exact (Rle_trans _ _ _ (pp x) (Rle_abs _)). }
    refine (iv, _).
    (** [∫ |v|ᵖ ≤ 2ᵖ (∫ |u|ᵖ + Bᵖ λ(D)) < 2ᵖ (a + a)]. *)
    pose proof (@lp_integrable _ _ _ _ lebesgue p _ iv).
    assert (IF : integral lebesgue F
                 = P2 * (lp_integral lebesgue p u + power B p * to_real (lebesgue D))).
    { unfold F. rewrite (integral_scal lebesgue P2 _).
      rewrite (integral_plus lebesgue _ (fun x => power B p * rind D x)).
      rewrite (integral_scal lebesgue (power B p) (rind D)), (integral_rind lebesgue D mD).
      reflexivity. }
    assert (Lv : lp_integral lebesgue p v ≤ integral lebesgue F)
      by exact (integral_mono lebesgue _ F pp).
    assert (td : to_real (lebesgue D) ≤ d).
    { rewrite <- (to_real_of_real d (Rlt_le_incl _ _ pd)).
      exact (to_real_mono _ _ lD (of_real_ne_infty _)). }
    assert (k : power B p * to_real (lebesgue D) ≤ a).
    { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hPB td) _).
      rewrite <- e1. assert (q : (power B p + 1) * d = power B p * d + d) by ring_paths.
      rewrite q. linarith. }
    assert (lt' : lp_integral lebesgue p v < te).
    { refine (Rle_lt_trans _ _ _ Lv _). rewrite IF, <- e2.
      assert (q : P2 * (1 + 1) * a = P2 * (a + a)) by ring_paths. rewrite q.
      apply Rmult_lt_compat_l; [exact pP2 | linarith]. }
    unfold lp_norm. rewrite <- (power_inv_cancel eps p (Rlt_le_incl _ _ he) hp).
    exact (power_lt_base _ _ _ (integral_nonneg lebesgue _ (fun x => power_nonneg _ _)) lt'
             (Rinv_pos p hp)).
  Qed.

  (** [‖g‖ₚ < a^(1/p)] gives [∫ |g|ᵖ < a]. *)
  Lemma lp_integral_lt_of_norm (p : R) (hp : 0 < p) (g : R -> R) (a : R) (pa : 0 < a)
    (h : lp_norm lebesgue p g < power a (/ p)) : lp_integral lebesgue p g < a.
  Proof.
    rewrite <- (lp_norm_power lebesgue p hp g), <- (power_cancel_inv a p (Rlt_le_incl _ _ pa) hp).
    exact (power_lt_base _ _ _ (lp_norm_nonneg lebesgue _ _) h hp).
  Qed.

  (** Axler's Exercise 7A.18: for [0 < p < ∞], a step function lies
      within [ε] of [f] in [Lᵖ] of Lebesgue measure. *)
  Theorem step_dense_lp (p : R) (hp : 0 < p) (f : R -> R) `{!IsLp lebesgue p f} (eps : R)
    (he : 0 < eps)
    : merely {g : list (R * (R * R)) & (IsLp lebesgue p (fun x => f x - step_fun g x)
        * (lp_norm lebesgue p (fun x => f x - step_fun g x) < eps))%type}.
  Proof.
    destruct (lp_perturb p hp eps he) as [a [pa ka]].
    (** A simple approximant [s - t] with [∫ |f - (s - t)|ᵖ < a]. *)
    pose proof (lp_norm_simple_approx_cv lebesgue p hp f (power a (/ p)) (power_pos a _ pa)) as c.
    strip_truncations. destruct c as [N c]. pose proof (c N (leq_refl N)) as cN.
    rewrite Rdist_0_r, (Rabs_pos_eq _ (lp_norm_nonneg lebesgue _ _)) in cN.
    pose (h := fun x => f x - simple_approx f N x).
    pose proof (lp_integral_lt_of_norm p hp h a pa cN) as Lh.
    pose (s := fun x => approx (of_real (f x)) N).
    pose (t := fun x => approx (of_real (- f x)) N).
    assert (ih : IsLp lebesgue p h)
      by exact (islp_dominated lebesgue p hp f h (fun x => approx_real_dist (f x) N)).
    assert (ss : IsSimple s) by (unfold s; exact _).
    assert (st : IsSimple t) by (unfold t; exact _).
    assert (is : IsLp lebesgue p s)
      by exact (islp_dominated lebesgue p hp f s (fun x => approx_of_real_abs (f x) N)).
    assert (it : IsLp lebesgue p t).
    { refine (islp_dominated lebesgue p hp f t (fun x => _)).
      rewrite <- (Rabs_Ropp (f x)). exact (approx_of_real_abs (- f x) N). }
    (** Step functions within [(Σ cₖ) χ_D] of [s] and of [t]. *)
    pose proof (simple_srep_finite p hp s) as rs. pose proof (simple_srep_finite p hp t) as rt.
    strip_truncations. destruct rs as [ls [[mls fls] els]], rt as [lt [[mlt flt] elt]].
    pose (B := srep_mass ls + srep_mass lt).
    assert (hB : 0 ≤ B).
    { pose proof (srep_mass_nonneg ls). pose proof (srep_mass_nonneg lt). unfold B. linarith. }
    destruct (ka B hB) as [d [pd kd]].
    pose (dl := d * / (1 + 1)).
    assert (pdl : 0 < dl).
    { apply Rmult_lt_0_compat; [exact pd |]. apply Rinv_pos. pose proof Rlt_0_1. linarith. }
    pose proof (srep_step_approx ls mls fls dl pdl) as ts.
    pose proof (srep_step_approx lt mlt flt dl pdl) as tt.
    strip_truncations. destruct ts as [gs [Ds [[mDs lDs] bDs]]], tt as [gt [Dt [[mDt lDt] bDt]]].
    refine (tr (app gs (step_scale (-1) gt); _)).
    pose (g := app gs (step_scale (-1) gt)).
    change (IsLp lebesgue p (fun x => f x - step_fun g x)
            * (lp_norm lebesgue p (fun x => f x - step_fun g x) < eps)).
    pose (D := Ds ⊔ Dt).
    assert (mD : is_measurable D) by exact (SigmaAlgebra.measurable_join _ _ mDs mDt).
    assert (lD : lebesgue D ≤ of_real d).
    { assert (q : d = dl + dl) by (unfold dl; linarith). rewrite q.
      refine (transitivity (emeasure_join_le lebesgue _ _ mDs mDt) _).
      rewrite (of_real_plus _ _ (Rlt_le_incl _ _ pdl) (Rlt_le_incl _ _ pdl)).
      exact (ennreal_plus_le_compat _ _ _ _ lDs lDt). }
    (** [|f - g| ≤ |f - (s - t)| + B χ_D]. *)
    assert (pw : forall x, Rabs (f x - step_fun g x) ≤ Rabs (h x) + B * rind D x).
    { intro x. unfold g. rewrite step_fun_app, step_fun_scale.
      assert (e : f x - (step_fun gs x + -1 * step_fun gt x)
                  = h x + (srep_rvalue ls x - step_fun gs x) - (srep_rvalue lt x - step_fun gt x)).
      { rewrite <- els, <- elt. unfold h, simple_approx, approx_real, s, t. ring_paths. }
      rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_Ropp.
      pose proof (Rabs_triang (h x) (srep_rvalue ls x - step_fun gs x)).
      pose proof (bDs x). pose proof (bDt x).
      pose proof (Rmult_le_compat_l _ _ _ (srep_mass_nonneg ls)
                    (rind_mono Ds D x (fun w => tr (n := -1) (inl w)))).
      pose proof (Rmult_le_compat_l _ _ _ (srep_mass_nonneg lt)
                    (rind_mono Dt D x (fun w => tr (n := -1) (inr w)))).
      unfold B. rewrite Rmult_plus_distr_r. linarith. }
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    exact (kd h (fun x => f x - step_fun g x) D _ ih Lh mD lD pw).
  Qed.

End Dense.
