(** Step functions on a grid, approximating a bounded function. For an
    increasing grid [s 0 < s 1 < ...], [step_fn g s m] takes the value
    [g (s (k + 1))] on [(s k, s (k + 1)]] for [k < m] and is zero off
    [(s 0, s m]]. It is a sum of differences of indicators of rays, so
    its expectation under a law on the reals is a sum over the
    distribution function at the grid points ([expectation_step_fn]),
    and when the distribution functions of laws [Q n] converge at the
    grid points, so do the expectations ([step_fn_conv]). If [g] moves
    by at most [eps] across each of the first [m] cells and is bounded by [c],
    [g - step_fn g s m] is at most [eps] in size on [(s 0, s m]] and at
    most [eps + c] off it ([step_fn_close]); in expectation the
    difference is at most [eps + c F (s 0) + c (1 - F (s m))]
    ([expectation_step_fn_close]).

    Original. Avigad, Hölzl and Serafin, A formally verified proof of
    the central limit theorem, arXiv 1405.7012v3, section 4.1, page 26,
    approximate the indicator of the ray up to [x] by continuous step
    functions, for condition 3 of the Portmanteau theorem giving
    condition 1; the step functions here are piecewise constant,
    approximate a bounded function, and serve the converse
    (WeakConverse), so that paper gives only the idea of a step
    approximation.

    Contents:
    1. The step functions
    2. Their values
    3. The approximation bound
    4. Expectations
    5. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra MonotoneConvergence.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation DistributionFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The step functions *)

Fixpoint step_fn `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (s : nat -> R) (m : nat) (x : R) : R
  := match m with
     | O => 0
     | S k => step_fn g s k x + g (s (S k)) * (rind (ray_le (s (S k))) x - rind (ray_le (s k)) x)
     end.

Section StepFn.

  Context (g : R -> R) (s : nat -> R)
    (hs : forall k, s k < s (S k)).

  (** * 2. Their values *)

  Lemma grid_le (j k : nat) : (j <= k)%nat -> s j ≤ s k.
  Proof. exact (growing_from s j (fun i _ => Rlt_le_incl _ _ (hs i)) k). Qed.

  Lemma rind_ray_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (t x : R) : x ≤ t -> rind (ray_le t) x = 1.
  Proof. exact (rind_in (ray_le t) x). Qed.

  Lemma rind_ray_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (t x : R) : t < x -> rind (ray_le t) x = 0.
  Proof. intros h. exact (rind_out (ray_le t) x (Rlt_not_le _ _ h)). Qed.

  Lemma step_fn_below `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (x : R) (hx : x ≤ s 0) : step_fn g s m x = 0.
  Proof.
    induction m as [| k IH]; simpl.
    - reflexivity.
    - pose proof (grid_le 0 k (leq_zero_l k)). pose proof (hs k).
      rewrite IH, (rind_ray_in (s (S k)) x ltac:(linarith)), (rind_ray_in (s k) x ltac:(linarith)).
      cring_paths.
  Qed.

  Lemma step_fn_above `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (x : R) (hx : s m < x) : step_fn g s m x = 0.
  Proof.
    induction m as [| k IH]; simpl.
    - reflexivity.
    - pose proof (hs k).
      rewrite (IH ltac:(linarith)), (rind_ray_out (s (S k)) x hx),
        (rind_ray_out (s k) x ltac:(linarith)).
      cring_paths.
  Qed.

  Lemma step_fn_earlier `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : R) (hx : x ≤ s k) : step_fn g s (S k) x = step_fn g s k x.
  Proof.
    simpl. pose proof (hs k).
    rewrite (rind_ray_in (s (S k)) x ltac:(linarith)), (rind_ray_in (s k) x hx). cring_paths.
  Qed.

  Lemma step_fn_cell `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (x : R) (h1 : s k < x) (h2 : x ≤ s (S k))
    : step_fn g s (S k) x = g (s (S k)).
  Proof.
    simpl. rewrite (step_fn_above k x h1), (rind_ray_in (s (S k)) x h2), (rind_ray_out (s k) x h1).
    cring_paths.
  Qed.

  (** * 3. The approximation bound *)

  Theorem step_fn_close `{lem : ExcludedMiddle} `{ua : Univalence}
      (eps c : R) (he : 0 ≤ eps) (hc : forall x, Rabs (g x) ≤ c)
    (m : nat)
    (hmod : forall k x, (k < m)%nat -> s k < x -> x ≤ s (S k) -> Rdist (g x) (g (s (S k))) ≤ eps)
    (x : R)
    : Rabs (g x - step_fn g s m x)
      ≤ eps + c * rind (ray_le (s 0)) x + c * (1 - rind (ray_le (s m)) x).
  Proof.
    induction m as [| k IH].
    - simpl. assert (e : g x - 0 = g x) by cring_paths. rewrite e.
      assert (e' : eps + c * rind (ray_le (s 0)) x + c * (1 - rind (ray_le (s 0)) x) = eps + c)
        by cring_paths.
      rewrite e'. pose proof (hc x). linarith.
    - destruct (Rle_lt_dec x (s k)) as [hk | hk].
      + rewrite (step_fn_earlier k x hk). pose proof (hs k).
        rewrite (rind_ray_in (s (S k)) x ltac:(linarith)).
        rewrite (rind_ray_in (s k) x hk) in IH. exact (IH (fun j y hj => hmod j y (lt_succ_r hj))).
      + pose proof (grid_le 0 k (leq_zero_l k)).
        rewrite (rind_ray_out (s 0) x ltac:(linarith)).
        destruct (Rle_lt_dec x (s (S k))) as [hk1 | hk1].
        * rewrite (step_fn_cell k x hk hk1), (rind_ray_in (s (S k)) x hk1).
          pose proof (hmod k x (leq_refl _) hk hk1) as hm. unfold Rdist in hm.
          assert (e : eps + c * 0 + c * (1 - 1) = eps) by cring_paths. rewrite e. exact hm.
        * rewrite (step_fn_above (S k) x hk1), (rind_ray_out (s (S k)) x hk1).
          assert (e : g x - 0 = g x) by cring_paths. rewrite e.
          assert (e' : eps + c * 0 + c * (1 - 0) = eps + c) by cring_paths. rewrite e'.
          pose proof (hc x). linarith.
  Qed.

  (** * 4. Expectations *)

  Context (Q : (R -> HProp) -> R).

  Lemma integrable_ray `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      (t : R) : IsIntegrable (pmeasure Q) (rind (ray_le t)).
  Proof. exact (integrable_prind Q (ray_le t) (borel_ray_le t)). Qed.

  Lemma integrable_step_fn `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      (m : nat) : IsIntegrable (pmeasure Q) (step_fn g s m).
  Proof.
    induction m as [| k IH].
    - exact (integrable_zero _).
    - pose proof (integrable_ray (s (S k))). pose proof (integrable_ray (s k)).
      exact _.
  Qed.

  Lemma expectation_step_fn `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (k : nat)
    : expectation Q (step_fn g s (S k))
      = expectation Q (step_fn g s k)
        + g (s (S k)) * (distribution_function Q (s (S k)) - distribution_function Q (s k)).
  Proof.
    pose proof (integrable_ray (s (S k))). pose proof (integrable_ray (s k)).
    pose proof (integrable_step_fn k).
    change (step_fn g s (S k)) with (fun x => step_fn g s k x
      + g (s (S k)) * (rind (ray_le (s (S k))) x - rind (ray_le (s k)) x)).
    rewrite (expectation_plus Q (step_fn g s k) _), (expectation_scal Q _ _),
      (expectation_plus Q _ (fun x => - rind (ray_le (s k)) x)), (expectation_opp Q _),
      (expectation_rind Q _ (borel_ray_le _)), (expectation_rind Q _ (borel_ray_le _)).
    reflexivity.
  Qed.

  Theorem expectation_step_fn_close `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      (eps c : R) (he : 0 ≤ eps) (hc : forall x, Rabs (g x) ≤ c)
    `{!IsIntegrable (pmeasure Q) g} (m : nat)
    (hmod : forall k x, (k < m)%nat -> s k < x -> x ≤ s (S k) -> Rdist (g x) (g (s (S k))) ≤ eps)
    : Rdist (expectation Q g) (expectation Q (step_fn g s m))
      ≤ eps + c * distribution_function Q (s 0) + c * (1 - distribution_function Q (s m)).
  Proof.
    pose proof (integrable_step_fn m). pose proof (integrable_ray (s 0)).
    pose proof (integrable_ray (s m)).
    assert (e : expectation Q g - expectation Q (step_fn g s m)
                = expectation Q (fun x => g x - step_fn g s m x)).
    { rewrite (expectation_plus Q g (fun x => - step_fn g s m x)), (expectation_opp Q _).
      reflexivity. }
    unfold Rdist. rewrite e.
    refine (Rle_trans _ _ _ (expectation_abs_le Q _) _).
    refine (Rle_trans _ _ _ (expectation_mono Q _
      (fun x => eps + c * rind (ray_le (s 0)) x + c * (1 - rind (ray_le (s m)) x))
      (step_fn_close eps c he hc m hmod)) _).
    rewrite (expectation_plus Q _ _), (expectation_plus Q _ _), (expectation_const Q),
      (expectation_scal Q _ _), (expectation_scal Q _ _), (expectation_plus Q _ _),
      (expectation_const Q), (expectation_opp Q _), (expectation_rind Q _ (borel_ray_le _)),
      (expectation_rind Q _ (borel_ray_le _)).
    exact (Rle_refl _).
  Qed.

End StepFn.

Section Convergence.

  Context (g : R -> R) (s : nat -> R) (Q : nat -> (R -> HProp) -> R).

  Theorem step_fn_conv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0}
      (hF : forall k, Un_cv (fun n => distribution_function (Q n) (s k)) (distribution_function Q0 (s k)))
      (m : nat)
    : Un_cv (fun n => expectation (Q n) (step_fn g s m)) (expectation Q0 (step_fn g s m)).
  Proof.
    induction m as [| k IH].
    - change (step_fn g s 0) with (fun _ : R => (0 : R)).
      rewrite (expectation_const Q0).
      refine (Un_cv_ext (fun _ => 0) _ _ (fun n => (expectation_const (Q n) 0)^) (Un_cv_const 0)).
    - rewrite (expectation_step_fn g s Q0 k).
      refine (Un_cv_ext _ _ _ (fun n => (expectation_step_fn g s (Q n) k)^) _).
      exact (CV_plus _ _ _ _ IH (CV_scal _ _ _ (CV_minus _ _ _ _ (hF (S k)) (hF k)))).
  Qed.

End Convergence.

(** * 5. Examples *)

Example step_fn_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (s : nat -> R) (x : R) : step_fn g s 0 x = 0 := idpath.

Example step_fn_one `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (s : nat -> R) (x : R)
  : step_fn g s 1 x = 0 + g (s 1%nat) * (rind (ray_le (s 1%nat)) x - rind (ray_le (s 0%nat)) x)
  := idpath.
