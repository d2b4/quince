(** How the solution of the heat equation on the circle attains its data. For [f] in
    [L²] of the circle with coefficients [a = fourier_coef f], the solution
    [u (t, ·) = heat_sol a t] of [PDE/HeatSolution] tends to [f] in [L²] as [t → 0⁺]:
    the coefficients of [f − u (t, ·)] are [a n (1 − exp (−ν² t))] ([PDE/HeatCoefficients]),
    so by Parseval's identity [‖f − u (t, ·)‖₂² = Σ_n a n² (1 − exp (−ν² t))²], and each
    term is at most [a n²] and at most [a n² ν² t], so the sum is small for small [t]
    ([Analysis/DampedSeries]). When [Σ |a n|] converges, [u (t, ·)] tends uniformly to
    [g = Σ_n a n trig n], with [|u (t, x) − g x| ≤ Σ_n |a n| (1 − exp (−ν² t)) / √π]; and
    when [a] are the coefficients of a continuous periodic [f], [g = f]
    ([Fourier/UniformTrigSeries]).

    Original, for the heat equation on the circle of J. K. Hunter and B. Nachtergaele,
    Applied Analysis (2001), section 7.3, p. 163, item (c): [T (t) f → f] as [t → 0⁺] for
    each [f ∈ L² (T)], here with [T (t) f] given by the series for [t > 0]. The uniform
    statement is not in the source; it is the form proposed in [docs/hints/28-pde.md].

    Contents:
    1. The damping factor
    2. Attainment in [L²]
    3. Uniform attainment

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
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
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import DampedSeries.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Exp.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import CondExpSets.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import CircleMeasure.
From Quince.Fourier Require Import TrigSystem.
From Quince.Fourier Require Import RiemannLebesgue.
From Quince.Fourier Require Import Parseval.
From Quince.Fourier Require Import Periodic.
From Quince.Fourier Require Import TrigDerivative.
From Quince.Fourier Require Import UniformTrigSeries.
From Quince.PDE Require Import HeatSolution.
From Quince.PDE Require Import HeatCoefficients.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The damping factor *)

(** For [y ≥ 0], [1 − exp (−y)] lies in [[0, 1]] and is at most [y]. *)
Lemma damping_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (hy : 0 ≤ y)
  : ((0 ≤ 1 - exp (- y)) * (1 - exp (- y) ≤ 1) * (1 - exp (- y) ≤ y))%type.
Proof.
  pose proof (exp_pos (- y)). pose proof (exp_ineq1_le (- y)).
  assert (exp (- y) ≤ 1) by (rewrite <- exp_0; apply exp_le; linarith).
  refine ((_, _), _); linarith.
Qed.

(** * 2. Attainment in [L²] *)

Theorem heat_sol_initial_l2 `{HasTrChoice 0 nat} `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) `{!IsLp circle_measure 2 f} (eps : R) (he : 0 < eps)
  : merely {d : R & ((0 < d) * forall t, 0 < t -> t < d
      -> lp_norm circle_measure 2 (fun x => f x - heat_sol (fourier_coef f) t x) < eps)%type}.
Proof.
  set (a := fourier_coef f).
  pose proof (fourier_coef_bounded f) as hB.
  pose proof (damped_series_small (fun n => a n * a n) (fun n => pow (INR (trig_freq n)) 2) _
                (trig_parseval f) (eps * eps) (Rmult_lt_0_compat _ _ he he)) as w.
  strip_truncations. destruct w as [d [hd H]].
  refine (tr (d; (hd, fun t ht htd => _))).
  pose proof (islp_circle_continuous _ (continuity_pt_heat_sol a _ hB t ht)).
  pose proof (integrable_l2 circle_measure circle_measure_finite f).
  pose proof (integrable_circle_continuous _ (continuity_pt_heat_sol a _ hB t ht)).
  assert (h12 : 1 ≤ (2 : R)) by (pose proof Rlt_0_1; linarith).
  pose proof (islp_minus circle_measure 2 h12 f (heat_sol a t)).
  set (e := fun n => exp (- (pow (INR (trig_freq n)) 2 * t))).
  (* the coefficients of [f − u (t, ·)] are [a n (1 − exp (−ν² t))] *)
  assert (hc : forall n, fourier_coef (fun x => f x - heat_sol a t x) n = a n * (1 - e n)).
  { intros n. rewrite (fourier_coef_minus (heat_sol a t) f n), (heat_sol_coef a _ hB t ht n).
    unfold e, a. cring_paths. }
  assert (hD : forall n, ((1 - e n) * (1 - e n) ≤ 1)
                         * ((1 - e n) * (1 - e n) ≤ pow (INR (trig_freq n)) 2 * t)).
  { intros n.
    assert (hy : 0 ≤ pow (INR (trig_freq n)) 2 * t)
      by (pose proof (Rlt_le_incl _ _ ht); positivity).
    destruct (damping_bounds _ hy) as [[h0 h1] h2].
    change (exp (- (pow (INR (trig_freq n)) 2 * t))) with (e n) in h0, h1, h2.
    pose proof (Rmult_le_compat_l _ _ _ h0 h1).
    assert ((1 - e n) * 1 = 1 - e n) by cring_paths.
    split; linarith. }
  (* Parseval's identity for [f − u (t, ·)] *)
  assert (hl : l2_inner circle_measure (fun x => f x - heat_sol a t x)
                 (fun x => f x - heat_sol a t x) < eps * eps).
  { refine (H t _ _ (Rlt_le_incl _ _ ht) htd (fun n => _) (fun n => _)
              (trig_parseval (fun x => f x - heat_sol a t x)));
      rewrite hc;
      assert (r : a n * (1 - e n) * (a n * (1 - e n)) = a n * a n * ((1 - e n) * (1 - e n)))
        by cring_paths;
      rewrite r.
    - pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr (a n)) (fst (hD n))).
      assert (a n * a n * 1 = a n * a n) by cring_paths. linarith.
    - pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr (a n)) (snd (hD n))).
      assert (a n * a n * (pow (INR (trig_freq n)) 2 * t)
              = a n * a n * pow (INR (trig_freq n)) 2 * t) by cring_paths.
      linarith. }
  rewrite <- (lp_norm_square circle_measure) in hl.
  exact (lt_of_sqr_lt _ _ he hl).
Qed.

(** * 3. Uniform attainment *)

Theorem heat_sol_initial_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (s : R) (hs : infinite_sum (fun n => Rabs (a n)) s) (eps : R) (he : 0 < eps)
  : merely {d : R & ((0 < d) * forall t x, 0 < t -> t < d
      -> Rabs (heat_sol a t x - trig_series a x) < eps)%type}.
Proof.
  set (m := fun n => / sqrt pi * Rabs (a n)).
  pose proof (infinite_sum_scal (/ sqrt pi) _ _ hs) as hm.
  pose proof (damped_series_small m (fun n => pow (INR (trig_freq n)) 2) _ hm eps he) as w.
  strip_truncations. destruct w as [d [hd H]].
  refine (tr (d; (hd, fun t x ht htd => _))).
  set (e := fun n => exp (- (pow (INR (trig_freq n)) 2 * t))).
  assert (hm0 : forall n, 0 ≤ m n).
  { intros n. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)) (Rabs_pos _)). }
  assert (hg : forall n, Rabs (a n * trig n x) ≤ m n)
    by exact (fun n => trig_series_term_bound a (fun k => Rabs (a k)) (fun k => Rle_refl _) n x).
  assert (he1 : forall n,
             (0 ≤ 1 - e n) * (1 - e n ≤ 1) * (1 - e n ≤ pow (INR (trig_freq n)) 2 * t)).
  { intros n. refine (damping_bounds _ _). pose proof (Rlt_le_incl _ _ ht). positivity. }
  (* the term [n] of [u − g] is [a n trig n x (exp (−ν² t) − 1)] *)
  assert (hb : forall n, Rabs (heat_term a t x n - a n * trig n x) ≤ m n * (1 - e n)).
  { intros n.
    assert (q : heat_term a t x n - a n * trig n x = (a n * trig n x) * - (1 - e n))
      by (unfold heat_term, e; cring_paths).
    rewrite q. refine (Rabs_mult_le _ _ _ _ (hg n) _).
    rewrite Rabs_Ropp, Rabs_pos_eq; [exact (Rle_refl _) | exact (fst (fst (he1 n)))]. }
  assert (hc1 : forall n, Rabs (heat_term a t x n - a n * trig n x) ≤ m n).
  { intros n. pose proof (Rmult_le_compat_l _ _ _ (hm0 n) (snd (fst (he1 n)))).
    pose proof (hb n). assert (m n * 1 = m n) by cring_paths. linarith. }
  assert (hc2 : forall n, Rabs (heat_term a t x n - a n * trig n x)
                          ≤ m n * pow (INR (trig_freq n)) 2 * t).
  { intros n. pose proof (Rmult_le_compat_l _ _ _ (hm0 n) (snd (he1 n))). pose proof (hb n).
    assert (m n * (pow (INR (trig_freq n)) 2 * t) = m n * pow (INR (trig_freq n)) 2 * t)
      by cring_paths.
    linarith. }
  assert (hu : infinite_sum (heat_term a t x) (heat_sol a t x)).
  { refine (series_value_dominated _ m _ hm (fun n => _)).
    assert (q : heat_term a t x n = (a n * trig n x) * e n) by (unfold heat_term, e; cring_paths).
    rewrite q. assert (r : m n = m n * 1) by cring_paths. rewrite r.
    refine (Rabs_mult_le _ _ _ _ (hg n) _).
    rewrite Rabs_pos_eq; [| exact (Rlt_le_incl _ _ (exp_pos _))].
    pose proof (fst (fst (he1 n))). linarith. }
  pose proof (infinite_sum_minus _ _ _ _ hu
                (trig_series_sum a (fun k => Rabs (a k)) s hs (fun k => Rle_refl _) x)) as hd'.
  destruct (sum_cv_compare (fun n => Rabs (heat_term a t x n - a n * trig n x)) m
              (fun n => Rle_trans _ _ _ (Rle_rewrite_l (Rabs_Rabsolu _)^ (Rle_refl _)) (hc1 n))
              _ hm) as [l hl].
  refine (Rle_lt_trans _ _ _ (sum_abs_le _ _ _ hd' hl) _).
  exact (H t _ l (Rlt_le_incl _ _ ht) htd hc1 hc2 hl).
Qed.

(** For a continuous periodic [f] with absolutely summable coefficients, the solution
    tends to [f] uniformly. *)
Corollary heat_sol_initial_continuous `{HasTrChoice 0 nat} `{lem : ExcludedMiddle}
    `{ua : Univalence} (f : R -> R) (hf : forall x, continuity_pt f x) (hp : periodic f)
    (s : R) (hs : infinite_sum (fun n => Rabs (fourier_coef f n)) s) (eps : R) (he : 0 < eps)
  : merely {d : R & ((0 < d) * forall t x, 0 < t -> t < d
      -> Rabs (heat_sol (fourier_coef f) t x - f x) < eps)%type}.
Proof.
  refine (Trunc_functor (-1) (fun w => (w.1; (fst w.2, fun t x ht htd => _)))
            (heat_sol_initial_uniform (fourier_coef f) s hs eps he)).
  rewrite <- (trig_series_fourier f hf hp s hs x). exact (snd w.2 t x ht htd).
Qed.
