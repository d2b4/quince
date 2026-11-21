(** Bessel's inequality for the trigonometric system, and the Riemann–Lebesgue
    lemma. [fourier_coef f n] is the [L²] inner product of [f] with [trig n]. For
    [f] in [L²] the squares of the coefficients sum to at most [‖f‖²], by
    [bessel] on the classes, so the coefficients tend to [0]. For integrable [f],
    each coefficient is at most [‖f‖₁/√π], and the truncations of [f] lie in [L²]
    and converge to [f] in [L¹], so the coefficients of [f] tend to [0] as well.

    Original over [Fourier/TrigSystem], [LinearAlgebra/Orthonormal] and
    [Measure/IntegrableTruncation]. S. Axler, Measure, Integration & Real
    Analysis (GTM 282, 2020), author's PDF dated 12 June 2026, 8.57, p. 241
    (Bessel) and 11.10, p. 344 (Riemann–Lebesgue, on the unit circle); this proof
    takes truncations where Axler appeals to 3.44. J. Lebl, Basic Analysis II,
    version 6.3, Theorem 11.8.9, p. 199, states Bessel for Riemann integrable
    functions.

    Contents:
    1. The coefficients
    2. Bessel's inequality
    3. Coefficients of [L²] functions tend to [0]
    4. The bound by the [L¹] norm
    5. The Riemann–Lebesgue lemma
    6. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist Sum
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder MonotoneConvergence Series
  Pi Sqrt.
From Quince.LinearAlgebra Require Import Orthonormal.
From Quince.Measure Require Import MeasurableReal Borel Integrable IntegralLinear LpIntegrable
  LpSpace L2Inner L2Hilbert IntegrableTruncation.
From Quince.Fourier Require Import CircleMeasure TrigFunctions TrigSystem.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section RiemannLebesgue.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The coefficients *)

  Definition fourier_coef `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (n : nat) : R := l2_inner circle_measure f (trig n).

  (** * 2. Bessel's inequality *)

  Theorem bessel_trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f} (n : nat)
    : sum_range (fun k => fourier_coef f k * fourier_coef f k) n ≤ l2_inner circle_measure f f.
  Proof.
    exact (bessel (l2_qinner circle_measure) trig_class trig_class_orthonormal
             (lp_class circle_measure 2 (Build_LpFun circle_measure 2 f _)) n).
  Qed.

  (** * 3. Coefficients of [L²] functions tend to [0] *)

  Theorem fourier_coef_square_summable `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f}
    : {s : R & prod (infinite_sum (fun k => fourier_coef f k * fourier_coef f k) s)
                    (s ≤ l2_inner circle_measure f f)}.
  Proof.
    pose (a := fun k => fourier_coef f k * fourier_coef f k).
    assert (g : Un_growing (fun n => sum_f_R0 a n)).
    { intros n. unfold sum_f_R0, a.
      pose proof (square_nonneg (fourier_coef f n.+1)). unfold sum_range. cbn. linarith. }
    assert (b : bound (EUn (fun n => sum_f_R0 a n))).
    { refine (tr (l2_inner circle_measure f f; _)). intros x e. strip_truncations.
      destruct e as [n e]. rewrite e. exact (bessel_trig f (S n)). }
    destruct (growing_cv _ g b) as [s hs].
    exists s. split; [exact hs |].
    exact (Un_cv_le_const _ _ _ hs (fun n => bessel_trig f (S n))).
  Qed.

  Theorem riemann_lebesgue_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f}
    : Un_cv (fourier_coef f) 0.
  Proof.
    destruct (fourier_coef_square_summable f) as [s [hs _]].
    pose proof (infinite_sum_cv_0 _ _ hs) as c.
    intros eps he.
    pose proof (c (eps * eps) (Rmult_lt_0_compat _ _ he he)) as t. strip_truncations.
    destruct t as [N hN]. refine (tr (N; fun n hn => _)).
    pose proof (hN n hn) as l. rewrite Rdist_0_r in l. rewrite Rdist_0_r.
    apply (abs_lt_of_sqr_lt _ _ he).
    exact (Rle_lt_trans _ _ _ (Rle_abs _) l).
  Qed.

  (** * 4. The bound by the [L¹] norm *)

  Local Lemma trig_mult_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (n : nat) (x : R)
    : Rabs (f x * trig n x) ≤ / sqrt pi * Rabs (f x).
  Proof.
    rewrite Rabs_mult, (Rmult_comm (/ sqrt pi)).
    exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (trig_bound n x)).
  Qed.

  Global Instance integrable_mult_trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f} (n : nat)
    : IsIntegrable circle_measure (fun x => f x * trig n x).
  Proof.
    refine (integrable_dominated circle_measure _ (fun x => Rabs (/ sqrt pi * Rabs (f x))) _).
    intros x. rewrite Rabs_Rabsolu.
    exact (Rle_trans _ _ _ (trig_mult_bound f n x) (Rle_abs _)).
  Qed.

  Lemma fourier_coef_l1_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f} (n : nat)
    : Rabs (fourier_coef f n) ≤ / sqrt pi * integral circle_measure (fun x => Rabs (f x)).
  Proof.
    unfold fourier_coef. rewrite l2_inner_at.
    refine (Rle_trans _ _ _ (integral_abs_le circle_measure (fun x => f x * trig n x)) _).
    rewrite <- (integral_scal circle_measure (/ sqrt pi) (fun x => Rabs (f x))).
    refine (integral_mono circle_measure _ _ _).
    intros x. exact (trig_mult_bound f n x).
  Qed.

  Lemma fourier_coef_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> R) `{!IsIntegrable circle_measure f}
    `{!IsIntegrable circle_measure g} (n : nat)
    : fourier_coef (fun x => g x - f x) n = fourier_coef g n - fourier_coef f n.
  Proof.
    unfold fourier_coef. rewrite !l2_inner_at.
    assert (e : (fun x => (g x - f x) * trig n x)
                = (fun x => g x * trig n x + - (f x * trig n x))).
    { apply path_forall. intros x. cring_paths. }
    rewrite e, (integral_plus circle_measure _ _), integral_opp. reflexivity.
  Qed.

  (** * 5. The Riemann–Lebesgue lemma *)

  Theorem riemann_lebesgue `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsIntegrable circle_measure f}
    : Un_cv (fourier_coef f) 0.
  Proof.
    intros eps he.
    pose proof (sqrt_lt_pos _ pi_pos) as hc.
    pose proof Rlt_0_2 as h2.
    assert (hh : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ h2)).
    pose proof (trunc_cv circle_measure f (eps / 2 * sqrt pi)
                  (Rmult_lt_0_compat _ _ hh hc)) as t.
    strip_truncations. destruct t as [m hm].
    pose (g := trunc f m).
    pose proof (integrable_trunc circle_measure f m : IsIntegrable circle_measure g).
    pose proof (islp_trunc circle_measure f circle_measure_finite m : IsLp circle_measure 2 g).
    pose proof (riemann_lebesgue_l2 g (eps / 2) hh) as u.
    strip_truncations. destruct u as [N hN].
    refine (tr (N; fun n hn => _)).
    pose proof (hN n hn) as lg. rewrite Rdist_0_r in lg. rewrite Rdist_0_r.
    pose proof (fourier_coef_l1_bound (fun x => g x - f x) n) as lb.
    pose proof (hm m (leq_refl m)) as lm. rewrite Rdist_0_r in lm.
    assert (ld : / sqrt pi * integral circle_measure (fun x => Rabs (g x - f x)) < eps / 2).
    { pose proof (Rmult_lt_compat_l (/ sqrt pi) _ _ (Rinv_pos _ hc)
                    (Rle_lt_trans _ _ _ (Rle_abs _) lm)) as r.
      assert (q : / sqrt pi * (eps / 2 * sqrt pi) = eps / 2) by cfield_lra.
      rewrite q in r. exact r. }
    assert (e : fourier_coef f n = fourier_coef g n - fourier_coef (fun x => g x - f x) n).
    { rewrite (fourier_coef_minus f g n). cring_paths. }
    rewrite e.
    pose proof (Rabs_triang (fourier_coef g n) (- fourier_coef (fun x => g x - f x) n)) as tri.
    rewrite Rabs_Ropp in tri.
    assert (q : eps / 2 + eps / 2 = eps) by cfield_lra.
    linarith.
  Qed.

End RiemannLebesgue.

(** * 6. Examples *)

Example fourier_coef_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (f : R -> R) (n : nat)
  : fourier_coef f n = integral circle_measure (fun x => f x * trig n x)
  := l2_inner_at circle_measure f (trig n).

Example fourier_coef_trig `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (n : nat)
  : fourier_coef (trig n) n = 1.
Proof.
  unfold fourier_coef. rewrite trig_orthonormal.
  destruct (dec (n = n)) as [_ | ne]; [reflexivity | elim (ne idpath)].
Qed.
