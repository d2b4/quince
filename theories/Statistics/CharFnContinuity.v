(** Continuity of the characteristic function: [s ↦ Re φ(s)] and
    [s ↦ Im φ(s)] are continuous at every point
    ([char_fn_re_continuous], [char_fn_im_continuous]). Given [ε],
    choose [M] with [Q (|x| > M) < ε/4] from the distribution function's
    tails ([tail_small]); on [|x| ≤ M],
    [|cos (s x) - cos (t x)| ≤ |s - t| M], as [cos] and [sin] are
    1-Lipschitz ([cos_lipschitz], [sin_lipschitz]: [x ± cos x] and
    [x ± sin x] are nondecreasing), and beyond [M] the difference is at
    most [2] ([expectation_scale_continuous]).

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.2,
    p. 26: [continuous_char], for the statement.

    Contents:
    1. Lipschitz bounds
    2. Tails
    3. Continuity
    4. Examples

    Layer: Statistics.
    Dependencies: Statistics CharacteristicFunction; Probability Slutsky,
    WeakConverse, DistributionFunction, LebesgueExpectation,
    ProbabilityMeasure; Measure IndicatorReal, Integrable,
    MeasurableReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    MeanValue, Derivatives, TrigDerivative, TrigSeries, Complex,
    Continuity; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist; Hierarchy Operations, Notations; HoTT Basics,
    Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Complex TrigSeries TrigDerivative Derivatives
  MeanValue.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation DistributionFunction
  WeakConverse Slutsky.
From Quince.Statistics Require Import CharacteristicFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CharFnContinuity.

  Context `{Univalence} `{ExcludedMiddle}.

  (** * 1. Lipschitz bounds *)

  (** A function whose derivative is bounded by [1] is 1-Lipschitz:
      [x - g x] and [x + g x] are nondecreasing. *)
  Lemma lipschitz_of_deriv (g d : R -> R) (hd : forall x, derivable_pt_lim g x (d x))
    (hb : forall x, Rabs (d x) ≤ 1) (a b : R)
    : Rabs (g a - g b) ≤ Rabs (a - b).
  Proof.
    assert (side : forall u v, u ≤ v -> Rabs (g u - g v) ≤ v - u).
    { intros u v uv.
      assert (dl : forall x, - 1 ≤ d x)
        by (intro x; pose proof (Rabs_opp_le (d x)); pose proof (hb x); linarith).
      assert (du : forall x, d x ≤ 1) by (intro x; exact (Rle_trans _ _ _ (Rle_abs _) (hb x))).
      pose proof (increasing_of_deriv (fun y => y - g y) (fun y => 1 - d y)
                    (fun x => derivable_pt_lim_minus idmap g x 1 (d x) (derivable_pt_lim_id x)
                                (hd x))
                    u v (fun x _ _ => ltac:(pose proof (du x); cbn beta; linarith)) uv) as k1.
      pose proof (increasing_of_deriv (fun y => y + g y) (fun y => 1 + d y)
                    (fun x => derivable_pt_lim_plus idmap g x 1 (d x) (derivable_pt_lim_id x)
                                (hd x))
                    u v (fun x _ _ => ltac:(pose proof (dl x); cbn beta; linarith)) uv) as k2.
      cbn beta in k1, k2. apply Rabs_le; linarith. }
    destruct (Rle_lt_dec a b) as [l | l].
    - pose proof (side a b l). assert (e : b - a = Rabs (a - b)).
      { rewrite <- Rabs_minus_sym. symmetry. apply Rabs_pos_eq. linarith. }
      rewrite <- e. assumption.
    - pose proof (side b a ltac:(linarith)). rewrite Rabs_minus_sym.
      assert (e : a - b = Rabs (a - b)) by (symmetry; apply Rabs_pos_eq; linarith).
      rewrite <- e. assumption.
  Qed.

  Lemma cos_lipschitz (a b : R) : Rabs (cos a - cos b) ≤ Rabs (a - b).
  Proof.
    refine (lipschitz_of_deriv cos (fun y => - sin y) derivable_pt_lim_cos _ a b).
    intro x. rewrite Rabs_Ropp. exact (sin_abs_le x).
  Qed.

  Lemma sin_lipschitz (a b : R) : Rabs (sin a - sin b) ≤ Rabs (a - b).
  Proof. exact (lipschitz_of_deriv sin cos derivable_pt_lim_sin cos_abs_le a b). Qed.

  (** * 2. Tails *)

  (** A probability measure puts less than [ε] beyond some [M]. *)
  Lemma tail_small (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (eps : R) (he : 0 < eps)
    : merely {M : R & ((0 ≤ M) * (Q (level_gt (fun x => Rabs x) M) < eps))%type}.
  Proof.
    assert (h2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he Rlt_0_2).
    pose proof (left_tail Q _ h2) as hl. pose proof (right_tail Q _ h2) as hr.
    strip_truncations. destruct hl as [lo [lo0 flo]], hr as [hi [hi0 fhi]].
    apply tr. exists (hi - lo). split; [linarith|].
    pose proof (prob_abs_gt_le Q idmap _ (hi - lo) lo hi ltac:(linarith) ltac:(linarith)) as k.
    unfold distribution_function, ray_le in flo, fhi.
    assert (e : eps / 2 + eps / 2 = eps) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    cbn in k |- *. linarith.
  Qed.

  (** * 3. Continuity *)

  (** [s ↦ E g (s x)] is continuous for a continuous, 1-Lipschitz [g]
      bounded by [1]: on [|x| ≤ M] the integrand moves by at most
      [|s - t| M], and beyond [M] by at most [2]. *)
  Lemma expectation_scale_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}
    (g : R -> R) (cg : forall y, continuity_pt g y) (gb : forall y, Rabs (g y) ≤ 1)
    (gl : forall a b, Rabs (g a - g b) ≤ Rabs (a - b)) (t : R)
    : continuity_pt (fun s => expectation Q (fun x => g (s * x))) t.
  Proof.
    intros eps he.
    assert (h2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he Rlt_0_2).
    assert (h4 : 0 < eps / 2 / 2) by exact (Rdiv_pos _ _ h2 Rlt_0_2).
    refine (Trunc_rec _ (tail_small Q _ h4)). intros [M [M0 tM]].
    assert (hM : 0 < M + 1) by (pose proof Rlt_0_1; linarith).
    apply tr. exists (eps / 2 / (M + 1)). split; [exact (Rdiv_pos _ _ h2 hM)|].
    intros s _ hs. unfold Rdist in *.
    set (A := level_gt (fun x : R => Rabs x) M).
    pose proof (measurable_abs_gt idmap _ M : is_measurable A) as mA.
    pose proof (integrable_prind Q A mA). pose proof (measurable_rind A mA).
    pose proof (integrable_bounded Q (fun x => g (s * x))
                  (IsMeasurableMap0 := borel_continuous_R _
                     (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_scale g cg s))) 1
                  (fun x => gb _)) as i1.
    pose proof (integrable_bounded Q (fun x => g (t * x))
                  (IsMeasurableMap0 := borel_continuous_R _
                     (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_scale g cg t))) 1
                  (fun x => gb _)) as i2.
    set (c := Rabs (s - t) * M).
    assert (rb : forall x, Rabs (rind A x) ≤ 1).
    { intro x. pose proof Rlt_0_1. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). apply Rabs_le; linarith.
      - rewrite (rind_out A x n). apply Rabs_le; linarith. }
    pose proof (integrable_scal_bounded Q 2 (rind A) rb) as i3.
    pose proof (integrable_plus (pmeasure Q) (fun _ : R => c) (fun x => 2 * rind A x)) as i4.
    (* [|g (s x) - g (t x)| ≤ |s - t| M + 2 [|x| > M]]. *)
    refine (Rle_lt_trans _ _ _ (expectation_dist_le Q _ _ (fun x => c + 2 * rind A x) _) _).
    { intro x. pose proof (Rabs_pos (s - t)) as p0.
      pose proof (Rmult_le_compat_l _ _ _ p0 M0) as c0.
      assert (z : Rabs (s - t) * 0 = 0) by ring_paths. rewrite z in c0.
      destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a).
        pose proof (Rabs_triang (g (s * x)) (- g (t * x))) as k. rewrite Rabs_Ropp in k.
        pose proof (gb (s * x)). pose proof (gb (t * x)). cbn in k |- *. unfold c; linarith.
      - rewrite (rind_out A x n).
        assert (xM : Rabs x ≤ M).
        { destruct (Rle_lt_dec (Rabs x) M) as [l | l]; [exact l | destruct (n l)]. }
        refine (Rle_trans _ _ _ (gl _ _) _).
        assert (e : s * x - t * x = (s - t) * x) by ring_paths. rewrite e, Rabs_mult.
        pose proof (Rmult_le_compat_l _ _ _ p0 xM).
        assert (z2 : (2 : R) * 0 = 0) by ring_paths. rewrite z2. unfold c. linarith. }
    rewrite (expectation_plus Q (fun _ => c) (fun x => 2 * rind A x)), expectation_const,
      expectation_scal, (expectation_rind Q A mA).
    2-4: exact _.
    pose proof (scaled_small M (Rabs (s - t)) (eps / 2) M0 (Rabs_pos _) hs) as k.
    assert (e : eps / 2 / 2 + eps / 2 / 2 = eps / 2)
      by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (e2 : eps / 2 + eps / 2 = eps) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (k2 : Rabs (s - t) * M = M * Rabs (s - t)) by ring_paths.
    unfold c. rewrite k2. linarith.
  Qed.

  (** [φ] is continuous: both its parts are. *)
  Theorem char_fn_re_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
    : continuity_pt (fun s => Re (char_fn Q s)) t.
  Proof.
    exact (expectation_scale_continuous Q cos continuity_pt_cos cos_abs_le cos_lipschitz t).
  Qed.

  Theorem char_fn_im_continuous (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
    : continuity_pt (fun s => Im (char_fn Q s)) t.
  Proof.
    exact (expectation_scale_continuous Q sin continuity_pt_sin sin_abs_le sin_lipschitz t).
  Qed.

End CharFnContinuity.

(** * 4. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}.

  (** At [t = 0], where [φ(0) = 1]. *)
  Example char_fn_re_continuous_0 : continuity_pt (fun s => Re (char_fn Q s)) 0
    := char_fn_re_continuous Q 0.

End Examples.
