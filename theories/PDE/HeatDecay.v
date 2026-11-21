(** Exponential decay of the heat equation on the circle to the mean of its data. For
    [f ∈ L²] of the circle with coefficients [a = fourier_coef f], the series solution
    [u = heat_sol a] satisfies, for [t ≥ t₀ > 0] and every [x],
    [|u (t, x) − ⟨f⟩| ≤ C (t₀) ‖f‖₂ e^{−t}], where [⟨f⟩ = (1/2π) ∫ f] is the mean, equal
    to the constant term [a 0 · trig 0 x] ([heat_mean]), [‖f‖₂ = √(∫ f²)], and
    [C (t₀) = e^{t₀} Σ_{n ≥ 1} e^{−ν_n² t₀} / √π] depends on [t₀] alone. Each
    coefficient is at most [‖f‖₂] (Bessel), each [trig n] at most [1/√π], and for
    [n ≥ 1], [ν_n ≥ 1] gives [e^{−ν² t} ≤ e^{−t} e^{t₀} e^{−ν² t₀}].

    Written here, following J. K. Hunter and B. Nachtergaele, Applied Analysis (2001),
    section 7.3, p. 164: [sup_x |Σ f_n e^{−n²t} e^{inx} − ⟨u⟩| ≤ C ‖f‖_{L²} e^{−t}], with
    [⟨u⟩ = (1/2π) ∫_T f]. Two differences. Their last step holds only for [t ≥ t₀ > 0]
    with [C] depending on [t₀]: for [f_n = |n|^{−0.6}] the left side at [x = 0] is
    unbounded as [t → 0⁺]. And they bound [Σ_{n≠0} |f_n| e^{−n²t}] by Cauchy–Schwarz,
    where this file bounds each coefficient by [‖f‖₂], so its constant is larger.

    Contents:
    1. The coefficients and the mean
    2. The weights for [n ≥ 1]
    3. The decay

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import Exp.
From Quince.Analysis Require Import TrigSeries.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import IntegralLinear.
From Quince.Complex Require Import CGammaPower.
From Quince.Fourier Require Import CircleMeasure.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import RiemannLebesgue.
From Quince.Fourier Require Import TrigDerivative.
From Quince.PDE Require Import HeatWeights.
From Quince.PDE Require Import HeatSolution.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The coefficients and the mean *)

Section Coefficients.
  Context `{HasTrChoice 0 nat}.

  (** Each coefficient of an [L²] function is at most its norm: [(a n)² ≤ ∫ f²]. *)
  Lemma fourier_coef_abs_le_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f} (n : nat)
    : Rabs (fourier_coef f n) ≤ sqrt (l2_inner circle_measure f f).
  Proof.
    apply abs_le_sqrt.
    pose proof (bessel_trig f n.+1) as b. cbn in b.
    pose proof (sum_range_nonneg (fun k => fourier_coef f k * fourier_coef f k) n
                  (fun k _ => Rle_0_sqr _)) as p.
    linarith.
  Qed.

  (** The constant term is the mean: [a 0 · trig 0 x = (1/2π) ∫ f]. *)
  Lemma heat_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) `{!IsLp circle_measure 2 f} (x : R)
    : fourier_coef f 0 * trig 0 x = / (2 * pi) * integral circle_measure f.
  Proof.
    assert (c : forall y, trig 0 y = / sqrt (2 * pi)).
    { intros y. rewrite trig_zero_at. assert (z : INR 0 * y = 0) by (cbn [INR]; cring_paths).
      rewrite z, cos_0. cring_paths. }
    assert (e : (fun y => f y * trig 0 y) = (fun y => / sqrt (2 * pi) * f y)).
    { apply path_forall. intros y. rewrite c. cring_paths. }
    unfold fourier_coef, l2_inner. rewrite e, c, (integral_scal circle_measure _ f).
    assert (h2 : 0 < 2 * pi) by (pose proof pi_pos; positivity).
    pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ h2)) as q.
    pose proof (sqrt_lt_pos _ h2) as hs. set (r := sqrt (2 * pi)) in *.
    assert (i : / (2 * pi) = / r * / r) by (rewrite <- q; cfield_paths; positivity).
    rewrite i. cring_paths.
  Qed.
End Coefficients.

(** * 2. The weights for [n ≥ 1] *)

Lemma trig_freq_succ_sq_ge `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : 1 ≤ pow (INR (trig_freq n.+1)) 2.
Proof.
  pose proof (trig_freq_lower n.+1 (leq_succ (leq_zero_l n))) as h.
  pose proof (INR_S_pos n.+1) as p.
  revert h. destruct (trig_freq n.+1) as [| m]; intros h.
  - assert (z : 4 * INR 0 = 0) by (cbn [INR]; cring_paths). rewrite z in h. linarith.
  - apply pow_R1_Rle. pose proof (INR_nonneg m). cbn [INR]. linarith.
Qed.

(** For [s ≥ 1] and [t ≥ t₀]: [e^{−s t} ≤ e^{−t} (e^{t₀} e^{−s t₀})]. *)
Lemma heat_exp_split `{lem : ExcludedMiddle} `{ua : Univalence} (s t0 t : R)
    (hs : 1 ≤ s) (ht : t0 ≤ t)
  : exp (- (s * t)) ≤ exp (- t) * (exp t0 * exp (- (s * t0))).
Proof.
  rewrite <- !exp_plus. apply exp_le.
  assert (q : 0 ≤ (s - 1) * (t - t0)) by (apply Rmult_le_pos; linarith).
  assert (e : - t + (t0 + - (s * t0)) - - (s * t) = (s - 1) * (t - t0)) by cring_paths.
  linarith.
Qed.

(** The term [n + 1] of the solution, for [|a n| ≤ N] and [t ≥ t₀]:
    [|a e^{−ν² t} trig| ≤ (N/√π) e^{−t} e^{t₀} e^{−ν² t₀}]. *)
Lemma heat_term_decay_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
    (N t0 t x : R) (k : nat) (hB : forall n, Rabs (a n) ≤ N) (ht : t0 ≤ t)
  : Rabs (heat_term a t x k.+1)
    ≤ N * / sqrt pi * exp (- t) * exp t0
      * (pow (pow (INR (trig_freq k.+1)) 2) 0 * exp (- (pow (INR (trig_freq k.+1)) 2 * t0))).
Proof.
  assert (hN : 0 ≤ N) by exact (Rle_trans _ _ _ (Rabs_pos _) (hB 0%nat)).
  assert (hp : 0 ≤ / sqrt pi) by exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)).
  unfold heat_term.
  refine (Rle_trans _ _ _ (heat_abs_le _ _ _ N _ (/ sqrt pi) (hB _)
            (Rlt_le_incl _ _ (exp_pos _)) (Rle_refl _) (trig_bound _ _)) _).
  pose proof (heat_exp_split _ t0 t (trig_freq_succ_sq_ge k) ht) as e.
  assert (hNp : 0 ≤ N * / sqrt pi) by positivity.
  pose proof (Rmult_le_compat_l _ _ _ hNp e) as e2.
  change (pow (pow (INR (trig_freq k.+1)) 2) 0) with 1.
  refine (transport (fun y => y ≤ _) _ (transport (fun y => _ ≤ y) _ e2)); cring_paths.
Qed.

(** * 3. The decay *)

Section Decay.
  Context `{HasTrChoice 0 nat}.

  (** H&N's decay, p. 164, for [t ≥ t₀ > 0]: the constant is
      [C (t₀) = e^{t₀} Σ_{n ≥ 1} e^{−ν_n² t₀} / √π], whatever [f]. *)
  Theorem heat_decay_mean `{lem : ExcludedMiddle} `{ua : Univalence} (t0 : R) (h0 : 0 < t0)
    : {C : R & forall (f : R -> R) (hf : IsLp circle_measure 2 f) (t x : R), t0 ≤ t ->
         Rabs (heat_sol (fourier_coef f) t x - / (2 * pi) * integral circle_measure f)
         ≤ C * sqrt (l2_inner circle_measure f f) * exp (- t)}.
  Proof.
    destruct (heat_weight_summable t0 h0 0) as [L hL].
    pose proof (infinite_sum_shift _ _ hL) as hW.
    set (w := fun n => pow (pow (INR (trig_freq n)) 2) 0
                       * exp (- (pow (INR (trig_freq n)) 2 * t0))) in hW.
    exists (exp t0 * (L - w 0%nat) * / sqrt pi).
    intros f hf t x ht. rewrite <- (heat_mean f x).
    set (a := fourier_coef f). set (N := sqrt (l2_inner circle_measure f f)).
    assert (hB : forall n, Rabs (a n) ≤ N) by (intros n; exact (fourier_coef_abs_le_norm f n)).
    assert (htp : 0 < t) by linarith.
    pose proof (infinite_sum_shift _ _ (heat_sol_sum a N hB t x htp)) as hs.
    rewrite (heat_term_freq_zero a t x) in hs.
    set (K := N * / sqrt pi * exp (- t) * exp t0).
    pose proof (infinite_sum_scal K _ _ hW) as hM.
    pose proof (fun k => heat_term_decay_bound a N t0 t x k hB ht) as hb.
    destruct (sum_cv_compare (fun k => Rabs (heat_term a t x k.+1)) _
                (fun k => transport (fun y => y ≤ _) (Rabs_Rabsolu _)^ (hb k)) _ hM) as [S hS].
    pose proof (sum_abs_le _ _ _ hs hS) as h1.
    pose proof (infinite_sum_le _ _ _ _ hb hS hM) as h2.
    assert (e : K * (L - w 0%nat) = exp t0 * (L - w 0%nat) * / sqrt pi * N * exp (- t))
      by (unfold K; cring_paths).
    linarith.
  Qed.
End Decay.
