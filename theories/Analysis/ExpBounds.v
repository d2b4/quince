(** Inequalities of the real exponential: [e^{λ|x|} ≤ e^{λx} + e^{-λx}]
    for [λ ≥ 0] ([exp_abs_le]), [t² ≤ 4 (eᵗ + e⁻ᵗ)] ([square_le_exp]),
    [|e^t - 1| ≤ |t| e^{|t|}] ([exp_minus_one_bound]) and its scaled
    form, the increments of [y ↦ e^{μy}] and [y ↦ y e^{μy}] in [μ]
    bounded by [|d|] times [e^{(μ+2)y} + e^{(μ-2)y}] ([exp_shift_bound],
    [mul_exp_shift_bound]), and the lower bounds [h e^{λh} ≥ -1/λ] and
    [h e^{λh} ≥ λ d²] for [h ≥ d > 0] ([mul_exp_ge_neg_inv],
    [mul_exp_ge_tail]). Until known defect S22-5 moved them here
    (2026-11-11), with their statements unchanged, they were sections of
    Statistics/TiltedMean, Statistics/CramerTilt and Learning/SignMassart,
    which use them.

    Contents:
    1. The exponential of an absolute value
    2. Increments of the exponential
    3. Lower bounds on [h e^{λh}]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpPolyDecay.

Local Open Scope hierarchy_scope.

(** * 1. The exponential of an absolute value *)

(** [e^{λ|x|} ≤ e^{λx} + e^{-λx}] for [λ ≥ 0]. *)
Lemma exp_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (lam x : R) (hl : 0 ≤ lam)
  : exp (lam * Rabs x) ≤ exp (lam * x) + exp (- (lam * x)).
Proof.
  destruct (Rle_lt_dec 0 x) as [hx | hx].
  - rewrite (Rabs_right _ hx). pose proof (exp_pos (- (lam * x))). linarith.
  - rewrite (Rabs_left1 _ (Rlt_le_incl _ _ hx)).
    assert (e : lam * - x = - (lam * x)) by cring_paths. rewrite e.
    pose proof (exp_pos (lam * x)). linarith.
Qed.

(** [e^{2|y|} ≤ e^{2y} + e^{-2y}]: [exp_abs_le] at [λ = 2]. *)
Lemma exp_two_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) : exp (Rabs y) * exp (Rabs y) ≤ exp (2 * y) + exp (- (2 * y)).
Proof.
  rewrite <- exp_plus. assert (q : Rabs y + Rabs y = 2 * Rabs y) by cring_paths. rewrite q.
  exact (exp_abs_le 2 y (Rlt_le_incl _ _ Rlt_0_2)).
Qed.

(** [t² ≤ 4 (eᵗ + e⁻ᵗ)], from [(y/2)² ≤ e^y] for [y ≥ 0]. *)
Lemma square_le_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : t * t ≤ 4 * (exp t + exp (- t)).
Proof.
  assert (k : forall y, 0 ≤ y -> y * y ≤ 4 * exp y).
  { intros y hy. pose proof (exp_ge_pow y 1 hy) as e. cbn in e.
    assert (q2 : y / (1 + (1 + 0)) * (y / (1 + (1 + 0)) * 1) = / 4 * (y * y)).
    { cfield_paths. pose proof Rlt_0_1. repeat split; apply Rlt_neq; linarith. }
    rewrite q2 in e. pose proof (Rmult_le_compat_l 4 _ _ ltac:(linarith) e) as e2.
    assert (q3 : 4 * (/ 4 * (y * y)) = y * y).
    { cfield_paths. pose proof Rlt_0_1. repeat split; apply Rlt_neq; linarith. }
    rewrite q3 in e2. exact e2. }
  pose proof (exp_pos t). pose proof (exp_pos (- t)).
  destruct (Rle_lt_dec 0 t) as [ht | ht].
  - pose proof (k t ht). linarith.
  - assert (ht' : 0 ≤ - t) by linarith. pose proof (k (- t) ht') as kk.
    assert (q : - t * - t = t * t) by cring_paths. rewrite q in kk. linarith.
Qed.

(** * 2. Increments of the exponential *)

(** [|e^t - 1| ≤ |t| e^{|t|}]. *)
Lemma exp_minus_one_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : Rabs (exp t - 1) ≤ Rabs t * exp (Rabs t).
Proof.
  pose proof (exp_tangent 0 t) as t0. rewrite exp_0 in t0.
  pose proof (exp_tangent 0 (Rabs t)) as s0. rewrite exp_0 in s0.
  pose proof (Rabs_pos t) as a0. pose proof (Rabs_opp_le t) as a1.
  assert (sE : Rabs t ≤ Rabs t * exp (Rabs t)).
  { pose proof (Rmult_le_compat_l (Rabs t) 1 (exp (Rabs t)) a0 ltac:(linarith)). linarith. }
  apply Rabs_le; [linarith |].
  destruct (Rle_lt_dec 0 t) as [p | n].
  - rewrite (Rabs_pos_eq t p) in *. pose proof (exp_tangent t 0) as u. rewrite exp_0 in u. linarith.
  - pose proof (exp_le t 0 (Rlt_le_incl _ _ n)) as u. rewrite exp_0 in u.
    pose proof (Rmult_le_pos _ _ a0 (Rlt_le_incl _ _ (exp_pos (Rabs t)))). linarith.
Qed.

(** For [|d| ≤ 1], [|e^{dy} - 1| ≤ |d| |y| e^{|y|}]. *)
Lemma exp_scaled_minus_one `{lem : ExcludedMiddle} `{ua : Univalence} (d y : R) (hd : Rabs d ≤ 1)
  : Rabs (exp (d * y) - 1) ≤ Rabs d * (Rabs y * exp (Rabs y)).
Proof.
  refine (Rle_trans _ _ _ (exp_minus_one_bound (d * y)) _). rewrite Rabs_mult.
  pose proof (Rabs_pos d) as d0. pose proof (Rabs_pos y) as y0.
  assert (k : Rabs d * Rabs y ≤ Rabs y).
  { pose proof (Rmult_le_compat_l (Rabs y) _ _ y0 hd). rewrite (Rmult_comm (Rabs d)). linarith. }
  pose proof (Rmult_le_compat_l (Rabs d * Rabs y) _ _ (Rmult_le_pos _ _ d0 y0) (exp_le _ _ k)) as e.
  assert (q : Rabs d * Rabs y * exp (Rabs y) = Rabs d * (Rabs y * exp (Rabs y))) by cring_paths.
  rewrite q in e. exact e.
Qed.

(** The moving factor of [M]: [|e^{(μ + d)y} - e^{μy}| ≤ |d| (e^{(μ+2)y} + e^{(μ-2)y})]. *)
Lemma exp_shift_bound `{lem : ExcludedMiddle} `{ua : Univalence} (mu d y : R) (hd : Rabs d ≤ 1)
  : Rabs (exp ((mu + d) * y) - exp (mu * y))
    ≤ Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y)).
Proof.
  assert (q : exp ((mu + d) * y) - exp (mu * y) = exp (mu * y) * (exp (d * y) - 1)).
  { assert (r : (mu + d) * y = mu * y + d * y) by cring_paths. rewrite r, exp_plus. cring_paths. }
  rewrite q, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (exp_pos _))).
  pose proof (exp_pos (mu * y)) as m0.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ m0) (exp_scaled_minus_one d y hd)) as e1.
  refine (Rle_trans _ _ _ e1 _).
  pose proof (exp_tangent 0 (Rabs y)) as s0. rewrite exp_0 in s0.
  assert (k : Rabs y * exp (Rabs y) ≤ exp (2 * y) + exp (- (2 * y))).
  { refine (Rle_trans _ _ _ _ (exp_two_abs_le y)).
    apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (exp_pos _)) | linarith]. }
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ m0) (Rabs_pos d)) k) as e2.
  assert (q2 : exp (mu * y) * (exp (2 * y) + exp (- (2 * y)))
               = exp ((mu + 2) * y) + exp ((mu - 2) * y)).
  { assert (r1 : (mu + 2) * y = mu * y + 2 * y) by cring_paths.
    assert (r2 : (mu - 2) * y = mu * y + - (2 * y)) by cring_paths.
    rewrite r1, r2, !exp_plus. cring_paths. }
  assert (q3 : exp (mu * y) * (Rabs d * (Rabs y * exp (Rabs y)))
               = exp (mu * y) * Rabs d * (Rabs y * exp (Rabs y))) by cring_paths.
  assert (q4 : Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y))
               = exp (mu * y) * Rabs d * (exp (2 * y) + exp (- (2 * y)))).
  { rewrite <- q2. cring_paths. }
  rewrite q3, q4. exact e2.
Qed.

(** The moving factor of the numerator, with [y² e^{|y|} ≤ 8 e^{2|y|}]. *)
Lemma mul_exp_shift_bound `{lem : ExcludedMiddle} `{ua : Univalence} (mu d y : R) (hd : Rabs d ≤ 1)
  : Rabs (y * exp ((mu + d) * y) - y * exp (mu * y))
    ≤ 8 * Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y)).
Proof.
  assert (q : y * exp ((mu + d) * y) - y * exp (mu * y) = exp (mu * y) * y * (exp (d * y) - 1)).
  { assert (r : (mu + d) * y = mu * y + d * y) by cring_paths. rewrite r, exp_plus. cring_paths. }
  rewrite q, !Rabs_mult, (Rabs_pos_eq (exp (mu * y)) (Rlt_le_incl _ _ (exp_pos _))).
  pose proof (exp_pos (mu * y)) as m0.
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ m0) (Rabs_pos y))
    (exp_scaled_minus_one d y hd)) as e1.
  refine (Rle_trans _ _ _ e1 _).
  assert (yy : Rabs y * Rabs y ≤ 8 * exp (Rabs y)).
  { rewrite <- Rabs_mult, (Rabs_pos_eq _ (Rle_0_sqr y)).
    pose proof (square_le_exp y). pose proof (exp_le _ _ (Rle_abs y)).
    pose proof (Rabs_opp_le y). pose proof (exp_le (- y) (Rabs y) ltac:(linarith)). linarith. }
  assert (k : Rabs y * (Rabs y * exp (Rabs y)) ≤ 8 * (exp (2 * y) + exp (- (2 * y)))).
  { pose proof (Rmult_le_compat_r (exp (Rabs y)) _ _ (Rlt_le_incl _ _ (exp_pos _)) yy) as w.
    pose proof (exp_two_abs_le y). pose proof (exp_pos (Rabs y)).
    assert (q1 : Rabs y * (Rabs y * exp (Rabs y)) = Rabs y * Rabs y * exp (Rabs y)) by cring_paths.
    assert (q2 : 8 * exp (Rabs y) * exp (Rabs y) = 8 * (exp (Rabs y) * exp (Rabs y))) by cring_paths.
    rewrite q1. rewrite q2 in w. linarith. }
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ m0) (Rabs_pos d)) k) as e2.
  assert (q2 : exp (mu * y) * (exp (2 * y) + exp (- (2 * y)))
               = exp ((mu + 2) * y) + exp ((mu - 2) * y)).
  { assert (r1 : (mu + 2) * y = mu * y + 2 * y) by cring_paths.
    assert (r2 : (mu - 2) * y = mu * y + - (2 * y)) by cring_paths.
    rewrite r1, r2, !exp_plus. cring_paths. }
  assert (q3 : exp (mu * y) * Rabs y * (Rabs d * (Rabs y * exp (Rabs y)))
               = exp (mu * y) * Rabs d * (Rabs y * (Rabs y * exp (Rabs y)))) by cring_paths.
  assert (q4 : 8 * Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y))
               = exp (mu * y) * Rabs d * (8 * (exp (2 * y) + exp (- (2 * y))))).
  { rewrite <- q2. cring_paths. }
  rewrite q3, q4. exact e2.
Qed.

(** * 3. Lower bounds on [h e^{λh}] *)

(** [h e^{λh} ≥ -1/λ] for [λ > 0]: [s e^{-s} ≤ 1] at [s = -λh]. *)
Lemma mul_exp_ge_neg_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (lam h : R) (hl : 0 < lam) : - / lam ≤ h * exp (lam * h).
Proof.
  pose proof (Rinv_pos _ hl) as il.
  pose proof (mul_exp_neg_le_one (- (lam * h))) as w. rewrite Ropp_involutive in w.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ il) w) as w3.
  assert (q : / lam * (- (lam * h) * exp (lam * h)) = - (h * exp (lam * h))).
  { cfield_paths. exact (Rlt_neq _ hl). }
  assert (r : / lam * 1 = / lam) by cring_paths.
  rewrite q, r in w3. linarith.
Qed.

(** [h e^{λh} ≥ λ d²] for [h ≥ d > 0] and [λ ≥ 0]. *)
Lemma mul_exp_ge_tail `{lem : ExcludedMiddle} `{ua : Univalence}
  (lam d h : R) (hl : 0 ≤ lam) (hd : 0 < d) (hh : d ≤ h)
  : lam * (d * d) ≤ h * exp (lam * h).
Proof.
  assert (h0 : 0 ≤ h) by linarith.
  pose proof (exp_tangent 0 (lam * h)) as t. rewrite exp_0 in t.
  pose proof (Rmult_le_compat_l _ _ _ h0 t) as w.
  assert (dd : d * d ≤ h * h).
  { pose proof (Rmult_le_compat_l d _ _ (Rlt_le_incl _ _ hd) hh).
    pose proof (Rmult_le_compat_r h _ _ h0 hh). linarith. }
  pose proof (Rmult_le_compat_l _ _ _ hl dd) as w2.
  pose proof (Rmult_le_pos _ _ hl (Rle_0_sqr h)). linarith.
Qed.
