(** The Fourier coefficients of the heat equation's solution, the contraction in [L²],
    and the semigroup law. For [|a n| ≤ B] and [t > 0] the solution
    [u (t, ·) = heat_sol a t] of [PDE/HeatSolution] is a trigonometric series whose
    coefficients [a n exp (−ν² t)] are dominated by the summable weights of
    [PDE/HeatWeights], so its coefficient [n] is [a n exp (−ν² t)]
    ([Fourier/UniformTrigSeries]). For [f] in [L²] of the circle and
    [a = fourier_coef f], which is bounded by Bessel's inequality, Parseval's identity
    for [u (t, ·)] and for [f] gives [∫ u (t, ·)² ≤ ∫ f²]. The solution started from
    the coefficients of [u (s, ·)] is [u (s + t, ·)]: the weights multiply.

    Original, for the heat equation on the circle of J. K. Hunter and B. Nachtergaele,
    Applied Analysis (2001), section 7.3: the contraction [‖T (t) f‖ ≤ ‖f‖] for [t ≥ 0],
    p. 162 (whose display is off by the factor [2π] on both sides, as
    [docs/hints/28-pde.md] notes; the inequality is unaffected), and the semigroup law
    [T (s) T (t) = T (s + t)], p. 163, item (b), here for [s, t > 0] and [T (t)] given by
    the series.

    Contents:
    1. The coefficients of the solution
    2. The contraction
    3. The semigroup law

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Exp.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import L2Inner.
From Quince.Probability Require Import MarkovIntegral.
From Quince.Fourier Require Import CircleMeasure.
From Quince.Fourier Require Import TrigSystem.
From Quince.Fourier Require Import RiemannLebesgue.
From Quince.Fourier Require Import Parseval.
From Quince.Fourier Require Import TrigDerivative.
From Quince.Fourier Require Import UniformTrigSeries.
From Quince.PDE Require Import HeatWeights.
From Quince.PDE Require Import HeatSolution.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The coefficients of the solution *)

Section Coefficients.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (B : R)
    (hB : forall n, Rabs (a n) ≤ B) (t : R) (ht : 0 < t).

  (** The coefficient [n] of [u (t, ·)], [a n exp (−ν² t)], is at most [B exp (−ν² t)]. *)
  Lemma heat_coef_bound (n : nat)
    : Rabs (a n * exp (- (pow (INR (trig_freq n)) 2 * t)))
      ≤ B * (pow (pow (INR (trig_freq n)) 2) 0 * exp (- (pow (INR (trig_freq n)) 2 * t))).
  Proof.
    assert (he : Rabs (exp (- (pow (INR (trig_freq n)) 2 * t)))
                 ≤ exp (- (pow (INR (trig_freq n)) 2 * t))).
    { rewrite Rabs_pos_eq; [exact (Rle_refl _) | exact (Rlt_le_incl _ _ (exp_pos _))]. }
    refine (transport (fun y => _ ≤ y) _ (Rabs_mult_le _ _ _ _ (hB n) he)).
    change (pow (pow (INR (trig_freq n)) 2) 0) with 1. cring_paths.
  Qed.

  Lemma continuity_pt_heat_sol (x : R) : continuity_pt (heat_sol a t) x.
  Proof.
    destruct (heat_weight_summable t ht 0) as [l hl].
    exact (continuity_pt_trig_series _ _ _ (infinite_sum_scal B _ _ hl) heat_coef_bound x).
  Qed.

  Theorem heat_sol_coef `{HasTrChoice 0 nat} (n : nat)
    : fourier_coef (heat_sol a t) n = a n * exp (- (pow (INR (trig_freq n)) 2 * t)).
  Proof.
    destruct (heat_weight_summable t ht 0) as [l hl].
    exact (fourier_coef_trig_series _ _ _ (infinite_sum_scal B _ _ hl) heat_coef_bound n).
  Qed.
End Coefficients.

(** * 2. The contraction *)

Section Contraction.
  Context `{HasTrChoice 0 nat}.

  (** The coefficients of an [L²] function are bounded: [|a n| ≤ 1 + (a n)² ≤ 1 + ∫ f²]. *)
  Lemma fourier_coef_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f} (n : nat)
    : Rabs (fourier_coef f n) ≤ 1 + l2_inner circle_measure f f.
  Proof.
    pose proof (bessel_trig f n.+1) as b. cbn in b.
    pose proof (sum_range_nonneg (fun k => fourier_coef f k * fourier_coef f k) n
                  (fun k _ => Rle_0_sqr _)) as p.
    pose proof (abs_le_one_plus_square (fourier_coef f n)). linarith.
  Qed.

  Theorem heat_sol_contraction `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f} (t : R) (ht : 0 < t)
    : l2_inner circle_measure (heat_sol (fourier_coef f) t) (heat_sol (fourier_coef f) t)
      ≤ l2_inner circle_measure f f.
  Proof.
    set (a := fourier_coef f).
    pose proof (fourier_coef_bounded f) as hB.
    pose proof (islp_circle_continuous _ (continuity_pt_heat_sol a _ hB t ht)) as lu.
    refine (infinite_sum_le _ _ _ _ (fun n => _) (trig_parseval (heat_sol a t))
              (trig_parseval f)).
    rewrite (heat_sol_coef a _ hB t ht n).
    set (e := exp (- (pow (INR (trig_freq n)) 2 * t))).
    assert (he0 : 0 < e) by exact (exp_pos _).
    assert (he1 : e ≤ 1).
    { rewrite <- exp_0. apply exp_le.
      assert (0 ≤ pow (INR (trig_freq n)) 2 * t) by positivity. linarith. }
    assert (hee : e * e ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he0) he1). linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr (a n)) hee) as q.
    assert (r : a n * e * (a n * e) = a n * a n * (e * e)) by cring_paths.
    rewrite r. linarith.
  Qed.
End Contraction.

(** * 3. The semigroup law *)

(** Damping the coefficients by [exp (−ν² s)] and running for time [t] is running for
    time [s + t]; this holds termwise, for every [s] and [t]. *)
Lemma heat_sol_shift `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (s t x : R)
  : heat_sol (fun n => a n * exp (- (pow (INR (trig_freq n)) 2 * s))) t x
    = heat_sol a (s + t) x.
Proof.
  unfold heat_sol. apply ap. apply path_forall. intros n. unfold heat_term.
  assert (e : - (pow (INR (trig_freq n)) 2 * (s + t))
              = - (pow (INR (trig_freq n)) 2 * s) + - (pow (INR (trig_freq n)) 2 * t))
    by cring_paths.
  rewrite e, exp_plus. cring_paths.
Qed.

(** [T (t) T (s) = T (s + t)]: the solution started at time [s] from [u (s, ·)] is
    [u (s + t, ·)]. *)
Theorem heat_semigroup `{HasTrChoice 0 nat} `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (B : R) (hB : forall n, Rabs (a n) ≤ B) (s t x : R) (hs : 0 < s)
  : heat_sol (fourier_coef (heat_sol a s)) t x = heat_sol a (s + t) x.
Proof.
  refine (_ @ heat_sol_shift a s t x).
  unfold heat_sol. apply ap. apply path_forall. intros n. unfold heat_term.
  rewrite (heat_sol_coef a B hB s hs n). reflexivity.
Qed.
