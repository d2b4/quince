(** The Gamma function is positive and logarithmically convex: under
    [ExcludedMiddle], [Γ s > 0] for [s > 0] ([gamma_pos]), and for
    [x, y > 0] and [0 ≤ λ ≤ 1],
    [Γ (λ x + (1 - λ) y) ≤ Γ x ^ λ Γ y ^ (1 - λ)] ([gamma_log_convex]),
    that is [ln Γ] is convex ([ln_gamma_convex]).

    Positivity: on [[1, 2]] the integrand [e_s t = exp ((s - 1) ln t - t)]
    is at least [exp (- |s - 1| - 2)], and the half over [[1, ∞)]
    bounds its integral there. Convexity, the integral form of Hölder's
    inequality done by hand: with [z = λ x + (1 - λ) y] and
    [C = Γ x ^ λ Γ y ^ (1 - λ)], the convexity of [exp] (Young) gives
    [e_z ≤ C (λ e_x / Γ x + (1 - λ) e_y / Γ y)] pointwise, and the
    right side integrates over each half to [C] in sum. The pointwise
    bound holds for any exponent affine in [x] ([exp_affine_convex]),
    which BetaGamma uses for the Beta function.

    Original; the statement is E. Artin, The Gamma Function (transl.
    M. Butler, 1964), chapter 2, p. 13, where the log-convexity of
    [Γ] follows from Theorem 1.9 of chapter 1, p. 10 (an integral
    [∫ φ t tˣ⁻¹ dt] of a positive continuous [φ] is log-convex in [x]).

    Contents:
    1. The integrand as one exponential; [Γ] is positive
    2. The pointwise bound
    3. [ln Γ] is convex

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Exp Ln Rpower Young Continuity Integral IntegralLinear
  IntegralContinuous Primitive Improper ImproperLeft ImproperComparison ImproperExp GammaReal.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The integrand as one exponential; [Γ] is positive *)

Lemma euler_integrand_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) : euler_integrand s t = exp ((s - 1) * ln t - t).
Proof.
  unfold euler_integrand, exp_decay, Rpower. rewrite <- exp_plus. apply ap. cring_paths.
Qed.

Lemma euler_integrand_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (s t : R) (h1 : 1 ≤ t) (h2 : t ≤ 2)
  : exp (- Rabs (s - 1) - 2) ≤ euler_integrand s t.
Proof.
  rewrite euler_integrand_exp. apply exp_le.
  pose proof (ln_le 1 t Rlt_0_1 h1) as l0. rewrite ln_1 in l0.
  pose proof (ln_le_sub1 t ltac:(linarith)) as l1.
  pose proof (Rle_abs (s - 1)) as a1. pose proof (Rle_abs (- (s - 1))) as a2.
  rewrite Rabs_Ropp in a2.
  assert (q1 : 0 ≤ Rabs (s - 1) + (s - 1)) by linarith.
  assert (q2 : 0 ≤ 1 - ln t) by linarith.
  pose proof (Rmult_le_pos _ _ q1 l0) as m1. pose proof (Rmult_le_pos _ _ (Rabs_pos (s - 1)) q2) as m2.
  assert (E1 : (Rabs (s - 1) + (s - 1)) * ln t = Rabs (s - 1) * ln t + (s - 1) * ln t) by cring_paths.
  assert (E2 : Rabs (s - 1) * (1 - ln t) = Rabs (s - 1) - Rabs (s - 1) * ln t) by cring_paths.
  rewrite E1 in m1. rewrite E2 in m2. clear E1 E2.
  linarith.
Qed.

Section GammaConvex.

  Theorem gamma_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : R) (hs : 0 < s) : 0 < gamma s hs.
  Proof.
    assert (h12 : 1 ≤ (2 : R)) by (pose proof Rlt_0_2; linarith).
    pose proof (exp_pos (- Rabs (s - 1) - 2)) as k0.
    unfold gamma.
    pose proof (integral_le_improper_left _ 0 1 _ 1 (fun y h _ => euler_integrand_nonneg s y)
                  (euler_head s hs).2 (euler_integrable s 1 1 Rlt_0_1 (Rle_refl 1)) Rlt_0_1) as h0.
    rewrite RiemannInt_degenerate in h0.
    pose proof (euler_integrable s 1 2 Rlt_0_1 h12) as p12.
    pose proof (integral_le_improper _ 1 _ 2 (fun y _ => euler_integrand_nonneg s y)
                  (euler_tail s).2 p12) as h1.
    pose (pk := continuity_implies_RiemannInt (fun _ => exp (- Rabs (s - 1) - 2)) 1 2 h12
                  (fun x _ _ => continuity_pt_const _ x)).
    pose proof (RiemannInt_le _ _ 1 2 pk p12 (fun t h h' => euler_integrand_lower s t h h')) as h2.
    rewrite RiemannInt_const in h2.
    linarith.
  Qed.

  (** * 2. The pointwise bound *)

  Lemma exp_minus_ln `{lem : ExcludedMiddle} `{ua : Univalence}
    (a A : R) (hA : 0 < A) : exp (a - ln A) = / A * exp a.
  Proof.
    assert (e : a - ln A = - ln A + a) by cring_paths.
    rewrite e, exp_plus, exp_Ropp, (exp_ln A hA). reflexivity.
  Qed.

  (** With [z = λ x₁ + (1 - λ) x₂], [A, B > 0] and [C = A ^ λ B ^ (1 - λ)],
      for an exponent affine in [x]:
      [exp (z g + h) ≤ C (λ exp (x₁ g + h) / A + (1 - λ) exp (x₂ g + h) / B)]. *)
  Lemma exp_affine_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (g h x1 x2 lam A B : R) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hA : 0 < A) (hB : 0 < B)
    : exp ((lam * x1 + (1 - lam) * x2) * g + h)
      ≤ Rpower A lam * Rpower B (1 - lam)
        * (lam * / A * exp (x1 * g + h) + (1 - lam) * / B * exp (x2 * g + h)).
  Proof.
    set (u := x1 * g + h - ln A). set (v := x2 * g + h - ln B).
    assert (e1 : exp ((lam * x1 + (1 - lam) * x2) * g + h)
                 = Rpower A lam * Rpower B (1 - lam) * exp (lam * u + (1 - lam) * v)).
    { unfold Rpower. rewrite <- !exp_plus. apply ap. unfold u, v. cring_paths. }
    rewrite e1.
    refine (Rmult_le_compat_l _ _ _ _ _).
    - exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (Rpower_pos _ _))).
    - refine (Rle_rewrite_r _ (convex_exp u v lam tt tt h0 h1)).
      unfold u, v. rewrite (exp_minus_ln _ A hA), (exp_minus_ln _ B hB). cring_paths.
  Qed.

  (** The case [g = ln t], [h = - ln t - t]:
      [e_z ≤ C (λ e_x / A + (1 - λ) e_y / B)]. *)
  Lemma euler_integrand_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y lam A B t : R) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hA : 0 < A) (hB : 0 < B)
    : euler_integrand (lam * x + (1 - lam) * y) t
      ≤ Rpower A lam * Rpower B (1 - lam)
        * (lam * / A * euler_integrand x t + (1 - lam) * / B * euler_integrand y t).
  Proof.
    assert (e : forall s, euler_integrand s t = exp (s * ln t + (- ln t - t)))
      by (intro s; rewrite euler_integrand_exp; apply ap; cring_paths).
    rewrite !e. exact (exp_affine_convex _ _ x y lam A B h0 h1 hA hB).
  Qed.

  (** * 3. [ln Γ] is convex *)

  Theorem gamma_log_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y lam : R) (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hz : 0 < lam * x + (1 - lam) * y)
    : gamma (lam * x + (1 - lam) * y) hz ≤ Rpower (gamma x hx) lam * Rpower (gamma y hy) (1 - lam).
  Proof.
    pose proof (gamma_pos x hx) as hA. pose proof (gamma_pos y hy) as hB.
    set (A := gamma x hx) in *. set (B := gamma y hy) in *.
    set (C := Rpower A lam * Rpower B (1 - lam)).
    set (z := lam * x + (1 - lam) * y) in *.
    set (a := lam * / A). set (b := (1 - lam) * / B).
    pose proof (improper_left_scal C _ 0 1 _
                  (improper_left_plus _ _ 0 1 _ _
                     (improper_left_scal a _ 0 1 _ (euler_head x hx).2)
                     (improper_left_scal b _ 0 1 _ (euler_head y hy).2))) as gl.
    pose proof (improper_from_scal C _ 1 _
                  (improper_from_plus _ _ 1 _ _
                     (improper_from_scal a _ 1 _ (euler_tail x).2)
                     (improper_from_scal b _ 1 _ (euler_tail y).2))) as gt.
    pose proof (improper_left_le _ _ 0 1 _ _ Rlt_0_1
                  (fun t _ _ => euler_integrand_convex x y lam A B t h0 h1 hA hB)
                  (euler_head z hz).2 gl) as il.
    pose proof (improper_from_le _ _ 1 _ _
                  (fun t _ => euler_integrand_convex x y lam A B t h0 h1 hA hB)
                  (euler_tail z).2 gt) as it.
    assert (e : C * (a * (euler_head x hx).1 + b * (euler_head y hy).1)
                + C * (a * (euler_tail x).1 + b * (euler_tail y).1) = C * (a * A + b * B))
      by (unfold A, B, gamma; cring_paths).
    assert (e' : C * (a * A + b * B) = C).
    { unfold a, b. cfield_paths. split; apply Rlt_neq; assumption. }
    unfold gamma at 1. rewrite <- e', <- e. clearbody A B C a b z. clear e e'.
    linarith.
  Qed.

  Corollary ln_gamma_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y lam : R) (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hz : 0 < lam * x + (1 - lam) * y)
    : ln (gamma (lam * x + (1 - lam) * y) hz) ≤ lam * ln (gamma x hx) + (1 - lam) * ln (gamma y hy).
  Proof.
    refine (Rle_rewrite_r _ (ln_le _ _ (gamma_pos _ hz) (gamma_log_convex x y lam hx hy h0 h1 hz))).
    rewrite (ln_mult _ _ (Rpower_pos _ _) (Rpower_pos _ _)). unfold Rpower. rewrite !ln_exp.
    reflexivity.
  Qed.

End GammaConvex.
