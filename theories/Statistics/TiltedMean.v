(** The tilted mean of a real variable [g] with every exponential moment
    finite: [m(λ) = E[g e^{λg}] / M(λ)], the mean of [g] under the law
    tilted by [e^{λg}]. It is [E g] at [λ = 0] ([tilted_mean_zero]) and
    continuous ([tilted_mean_continuous]): near [μ] both [M] and the
    numerator move by at most a constant times [|λ - μ|], the constant
    being [M(μ + 2) + M(μ - 2)] up to a factor [8], from
    [|e^t - 1| ≤ |t| e^{|t|}]. When [P (g ≥ c) > 0] for some [c > b],
    [m(λ) > b] at [λ = 1 + 1/((c - b)² P (g ≥ c))]
    ([tilted_mean_above]), from the pointwise bound
    [h e^{λh} ≥ λ (c - b)² 1{h ≥ c - b} - 1/λ] for [h = g - b]; so the
    intermediate value theorem on [[0, λ₀]] gives a [λ] with
    [m(λ) = b] for every [b] from [E g] up to [m(λ₀)]
    ([tilted_mean_ivt]), and for every [b ≥ E g] below the top of the
    support ([tilted_mean_reaches]). At that [λ] the tilted moment
    [E[e^{λg}(g - b)]] is [0] ([tilted_moment_zero]), the hypothesis of
    [CramerLower.cramer_lower_tilted].

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, 2025), the tilted law
    (1.6) in the proof of Theorem 1.1 (pp. 3-4), as
    `docs/hints/22-statistics.md` records it; the bounds replacing
    dominated convergence are this file's.

    Contents:
    1. Bounds on the exponential
    2. Continuity from a local Lipschitz bound
    3. The tilted mean and its continuity
    4. Reaching a value

    Layer: Statistics.
    Dependencies: Probability ProbabilityMeasure, LebesgueExpectation,
    MarkovIntegral; Measure SigmaAlgebra, MeasurableMap, Borel,
    MeasurableReal, Integrable, IndicatorReal; Analysis Exp, Continuity,
    Reciprocal, ExtremeValue, IntermediateValue; Statistics CramerUpper,
    CramerTilt; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle, MinMax, Dist; Hierarchy Operations,
    Notations; HoTT Basics, Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Continuity Reciprocal ExtremeValue IntermediateValue.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral.
From Quince.Statistics Require Import CramerUpper CramerTilt.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Bounds on the exponential *)

(** [|e^t - 1| ≤ |t| e^{|t|}]. *)
Lemma exp_minus_one_bound (t : R) : Rabs (exp t - 1) ≤ Rabs t * exp (Rabs t).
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

(** [e^{2|y|} ≤ e^{2y} + e^{-2y}]. *)
Lemma exp_two_abs_le (y : R) : exp (Rabs y) * exp (Rabs y) ≤ exp (2 * y) + exp (- (2 * y)).
Proof.
  rewrite <- exp_plus. pose proof (exp_pos (2 * y)). pose proof (exp_pos (- (2 * y))).
  destruct (Rle_lt_dec 0 y) as [p | n].
  - rewrite (Rabs_pos_eq y p). assert (q : y + y = 2 * y) by ring_paths. rewrite q. linarith.
  - rewrite (Rabs_left y n). assert (q : - y + - y = - (2 * y)) by ring_paths. rewrite q. linarith.
Qed.

(** For [|d| ≤ 1], [|e^{dy} - 1| ≤ |d| |y| e^{|y|}]. *)
Lemma exp_scaled_minus_one (d y : R) (hd : Rabs d ≤ 1)
  : Rabs (exp (d * y) - 1) ≤ Rabs d * (Rabs y * exp (Rabs y)).
Proof.
  refine (Rle_trans _ _ _ (exp_minus_one_bound (d * y)) _). rewrite Rabs_mult.
  pose proof (Rabs_pos d) as d0. pose proof (Rabs_pos y) as y0.
  assert (k : Rabs d * Rabs y ≤ Rabs y).
  { pose proof (Rmult_le_compat_l (Rabs y) _ _ y0 hd). rewrite (Rmult_comm (Rabs d)). linarith. }
  pose proof (Rmult_le_compat_l (Rabs d * Rabs y) _ _ (Rmult_le_pos _ _ d0 y0) (exp_le _ _ k)) as e.
  assert (q : Rabs d * Rabs y * exp (Rabs y) = Rabs d * (Rabs y * exp (Rabs y))) by ring_paths.
  rewrite q in e. exact e.
Qed.

(** The moving factor of [M]: [|e^{(μ + d)y} - e^{μy}| ≤ |d| (e^{(μ+2)y} + e^{(μ-2)y})]. *)
Lemma exp_shift_bound (mu d y : R) (hd : Rabs d ≤ 1)
  : Rabs (exp ((mu + d) * y) - exp (mu * y))
    ≤ Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y)).
Proof.
  assert (q : exp ((mu + d) * y) - exp (mu * y) = exp (mu * y) * (exp (d * y) - 1)).
  { assert (r : (mu + d) * y = mu * y + d * y) by ring_paths. rewrite r, exp_plus. ring_paths. }
  rewrite q, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (exp_pos _))).
  pose proof (exp_pos (mu * y)) as m0.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ m0) (exp_scaled_minus_one d y hd)) as e1.
  refine (Rle_trans _ _ _ e1 _).
  pose proof (exp_tangent 0 (Rabs y)) as s0. rewrite exp_0 in s0.
  assert (k : Rabs y * exp (Rabs y) ≤ exp (2 * y) + exp (- (2 * y))).
  { refine (Rle_trans _ _ _ _ (exp_two_abs_le y)). rewrite (Rmult_comm (exp (Rabs y))).
    apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (exp_pos _)) | linarith]. }
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ m0) (Rabs_pos d)) k) as e2.
  assert (q2 : exp (mu * y) * (exp (2 * y) + exp (- (2 * y)))
               = exp ((mu + 2) * y) + exp ((mu - 2) * y)).
  { assert (r1 : (mu + 2) * y = mu * y + 2 * y) by ring_paths.
    assert (r2 : (mu - 2) * y = mu * y + - (2 * y)) by ring_paths.
    rewrite r1, r2, !exp_plus. ring_paths. }
  assert (q3 : exp (mu * y) * (Rabs d * (Rabs y * exp (Rabs y)))
               = exp (mu * y) * Rabs d * (Rabs y * exp (Rabs y))) by ring_paths.
  assert (q4 : Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y))
               = exp (mu * y) * Rabs d * (exp (2 * y) + exp (- (2 * y)))).
  { rewrite <- q2. ring_paths. }
  rewrite q3, q4. exact e2.
Qed.

(** The moving factor of the numerator, with [y² e^{|y|} ≤ 8 e^{2|y|}]. *)
Lemma mul_exp_shift_bound (mu d y : R) (hd : Rabs d ≤ 1)
  : Rabs (y * exp ((mu + d) * y) - y * exp (mu * y))
    ≤ 8 * Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y)).
Proof.
  assert (q : y * exp ((mu + d) * y) - y * exp (mu * y) = exp (mu * y) * y * (exp (d * y) - 1)).
  { assert (r : (mu + d) * y = mu * y + d * y) by ring_paths. rewrite r, exp_plus. ring_paths. }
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
    assert (q1 : Rabs y * (Rabs y * exp (Rabs y)) = Rabs y * Rabs y * exp (Rabs y)) by ring_paths.
    assert (q2 : 8 * exp (Rabs y) * exp (Rabs y) = 8 * (exp (Rabs y) * exp (Rabs y))) by ring_paths.
    rewrite q1. rewrite q2 in w. linarith. }
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ m0) (Rabs_pos d)) k) as e2.
  assert (q2 : exp (mu * y) * (exp (2 * y) + exp (- (2 * y)))
               = exp ((mu + 2) * y) + exp ((mu - 2) * y)).
  { assert (r1 : (mu + 2) * y = mu * y + 2 * y) by ring_paths.
    assert (r2 : (mu - 2) * y = mu * y + - (2 * y)) by ring_paths.
    rewrite r1, r2, !exp_plus. ring_paths. }
  assert (q3 : exp (mu * y) * Rabs y * (Rabs d * (Rabs y * exp (Rabs y)))
               = exp (mu * y) * Rabs d * (Rabs y * (Rabs y * exp (Rabs y)))) by ring_paths.
  assert (q4 : 8 * Rabs d * (exp ((mu + 2) * y) + exp ((mu - 2) * y))
               = exp (mu * y) * Rabs d * (8 * (exp (2 * y) + exp (- (2 * y))))).
  { rewrite <- q2. ring_paths. }
  rewrite q3, q4. exact e2.
Qed.

(** [h e^{λh} ≥ -1/λ] for [λ > 0]: [s e^{-s} ≤ 1]. *)
Lemma mul_exp_ge_neg_inv (lam h : R) (hl : 0 < lam) : - / lam ≤ h * exp (lam * h).
Proof.
  pose proof (Rinv_pos _ hl) as il. pose proof (exp_pos (lam * h)) as e0.
  destruct (Rle_lt_dec 0 h) as [p | n].
  - pose proof (Rmult_le_pos _ _ p (Rlt_le_incl _ _ e0)). linarith.
  - pose proof (exp_tangent 0 (- (lam * h))) as t. rewrite exp_0 in t.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ e0) t) as w.
    assert (e : exp (lam * h) * exp (- (lam * h)) = 1).
    { rewrite <- exp_plus. assert (z : lam * h + - (lam * h) = 0) by ring_paths. rewrite z. exact exp_0. }
    rewrite e in w.
    assert (w2 : - (lam * (h * exp (lam * h))) ≤ 1) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ il) w2) as w3.
    assert (q : / lam * - (lam * (h * exp (lam * h))) = - (h * exp (lam * h))).
    { field_paths. exact (Rlt_Req_neq' _ hl). }
    rewrite q in w3. linarith.
Qed.

(** [h e^{λh} ≥ λ d²] for [h ≥ d > 0] and [λ ≥ 0]. *)
Lemma mul_exp_ge_tail (lam d h : R) (hl : 0 ≤ lam) (hd : 0 < d) (hh : d ≤ h)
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

(** * 2. Continuity from a local Lipschitz bound *)

Lemma continuity_pt_of_near_lipschitz (F : R -> R) (x0 K : R) (hK : 0 ≤ K)
  (h : forall x, Rabs (x - x0) ≤ 1 -> Rabs (F x - F x0) ≤ K * Rabs (x - x0))
  : continuity_pt F x0.
Proof.
  apply continuity_pt_of_full. intros eps he.
  assert (K1 : 0 < K + 1) by linarith.
  pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ K1)) as ep.
  apply tr. exists (Rmin 1 (eps / (K + 1))). refine (Rmin_pos _ _ Rlt_0_1 ep, _).
  intros x hx. unfold Rdist in *.
  pose proof (Rlt_le_trans _ _ _ hx (Rmin_l _ _)) as h1.
  pose proof (Rlt_le_trans _ _ _ hx (Rmin_r _ _)) as h2.
  pose proof (h x (Rlt_le_incl _ _ h1)) as b.
  pose proof (Rabs_pos (x - x0)) as a0.
  pose proof (Rmult_le_compat_r _ K (K + 1) a0 ltac:(linarith)) as b2.
  pose proof (Rmult_lt_compat_l _ _ _ K1 h2) as b3.
  assert (q : (K + 1) * (eps / (K + 1)) = eps) by (field_paths; exact (Rlt_Req_neq' _ K1)).
  rewrite q in b3. linarith.
Qed.

(** * 3. The tilted mean and its continuity *)

(** [m(λ) = E[g e^{λg}] / M(λ)]. *)
Definition tilted_mean `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (g : X -> R) (lam : R) : R
  := expectation P (fun x => g x * exp (lam * g x)) / mgf P g lam.

Section Tilted.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** Untilted, the tilted mean is the mean. *)
  Example tilted_mean_zero (g : X -> R) : tilted_mean P g 0 = expectation P g.
  Proof.
    unfold tilted_mean. rewrite mgf_zero; [| exact _].
    transitivity (expectation P g / 1).
    - apply (ap (fun t => t / 1)). apply ap. apply path_forall. intros x.
      assert (q : 0 * g x = 0) by ring_paths. rewrite q, exp_0. ring_paths.
    - field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  Qed.

  Context (g : X -> R) `{!IsMeasurableMap g}
    (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))).

  (** [|y| e^{λy} ≤ e^{(λ+1)y} + e^{(λ-1)y}]. *)
  Lemma integrable_mul_exp (lam : R)
    : IsIntegrable (pmeasure P) (fun x => g x * exp (lam * g x)).
  Proof.
    pose proof (hexp (lam + 1)). pose proof (hexp (lam - 1)).
    assert (i : IsIntegrable (pmeasure P) (fun x => exp ((lam + 1) * g x) + exp ((lam - 1) * g x)))
      by exact (integrable_plus _ _ _).
    refine (integrable_dominated _ _ (fun x => exp ((lam + 1) * g x) + exp ((lam - 1) * g x)) _).
    intros x. set (y := g x).
    pose proof (exp_tangent 0 y) as t1. pose proof (exp_tangent 0 (- y)) as t2.
    rewrite exp_0 in t1, t2.
    pose proof (exp_pos y). pose proof (exp_pos (- y)). pose proof (exp_pos (lam * y)) as l0.
    assert (a : Rabs y ≤ exp y + exp (- y)) by (apply Rabs_le; linarith).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ l0) a) as w.
    assert (q : (exp y + exp (- y)) * exp (lam * y) = exp ((lam + 1) * y) + exp ((lam - 1) * y)).
    { assert (r1 : (lam + 1) * y = y + lam * y) by ring_paths.
      assert (r2 : (lam - 1) * y = - y + lam * y) by ring_paths.
      rewrite r1, r2, !exp_plus. ring_paths. }
    rewrite q in w. pose proof (exp_pos ((lam + 1) * y)). pose proof (exp_pos ((lam - 1) * y)).
    rewrite Rabs_mult, (Rabs_pos_eq (exp (lam * y)) (Rlt_le_incl _ _ l0)).
    rewrite (Rabs_pos_eq (exp ((lam + 1) * y) + exp ((lam - 1) * y))); [exact w | linarith].
  Qed.

  Lemma mgf_near (mu lam : R) (h : Rabs (lam - mu) ≤ 1)
    : Rabs (mgf P g lam - mgf P g mu)
      ≤ (mgf P g (mu + 2) + mgf P g (mu - 2)) * Rabs (lam - mu).
  Proof.
    pose (B := fun x => exp ((mu + 2) * g x) + exp ((mu - 2) * g x)).
    pose proof (hexp (mu + 2)). pose proof (hexp (mu - 2)).
    assert (iB : IsIntegrable (pmeasure P) B) by exact (integrable_plus _ _ _).
    pose proof (integrable_scal (pmeasure P) (Rabs (lam - mu)) B) as iD.
    pose proof (hexp lam). pose proof (hexp mu).
    assert (pw : forall x, Rabs (exp (lam * g x) - exp (mu * g x)) ≤ Rabs (lam - mu) * B x).
    { intros x. assert (r : lam = mu + (lam - mu)) by ring_paths.
      pose proof (exp_shift_bound mu (lam - mu) (g x) h) as w. rewrite <- r in w. exact w. }
    pose proof (expectation_dist_le P _ _ _ pw) as e.
    rewrite (expectation_scal P _ B) in e. unfold B in e.
    rewrite (expectation_plus P (fun x => exp ((mu + 2) * g x)) (fun x => exp ((mu - 2) * g x))) in e.
    unfold mgf. rewrite Rmult_comm. exact e.
  Qed.

  Lemma mul_exp_near (mu lam : R) (h : Rabs (lam - mu) ≤ 1)
    : Rabs (expectation P (fun x => g x * exp (lam * g x))
            - expectation P (fun x => g x * exp (mu * g x)))
      ≤ 8 * (mgf P g (mu + 2) + mgf P g (mu - 2)) * Rabs (lam - mu).
  Proof.
    pose (B := fun x => exp ((mu + 2) * g x) + exp ((mu - 2) * g x)).
    pose proof (hexp (mu + 2)). pose proof (hexp (mu - 2)).
    assert (iB : IsIntegrable (pmeasure P) B) by exact (integrable_plus _ _ _).
    pose proof (integrable_scal (pmeasure P) (8 * Rabs (lam - mu)) B) as iD.
    pose proof (integrable_mul_exp lam). pose proof (integrable_mul_exp mu).
    assert (pw : forall x, Rabs (g x * exp (lam * g x) - g x * exp (mu * g x))
                           ≤ 8 * Rabs (lam - mu) * B x).
    { intros x. assert (r : lam = mu + (lam - mu)) by ring_paths.
      pose proof (mul_exp_shift_bound mu (lam - mu) (g x) h) as w. rewrite <- r in w. exact w. }
    pose proof (expectation_dist_le P _ _ _ pw) as e.
    rewrite (expectation_scal P _ B) in e. unfold B in e.
    rewrite (expectation_plus P (fun x => exp ((mu + 2) * g x)) (fun x => exp ((mu - 2) * g x))) in e.
    unfold mgf. assert (q : forall u v : R, 8 * u * v = 8 * v * u) by (intros; ring_paths).
    rewrite q. exact e.
  Qed.

  Lemma mgf_continuous (mu : R) : continuity_pt (mgf P g) mu.
  Proof.
    pose proof (mgf_pos P g hexp (mu + 2)). pose proof (mgf_pos P g hexp (mu - 2)).
    assert (K0 : 0 ≤ mgf P g (mu + 2) + mgf P g (mu - 2)) by linarith.
    exact (continuity_pt_of_near_lipschitz _ mu _ K0 (fun l h => mgf_near mu l h)).
  Qed.

  Lemma tilted_mean_continuous (mu : R) : continuity_pt (tilted_mean P g) mu.
  Proof.
    pose proof (mgf_pos P g hexp (mu + 2)). pose proof (mgf_pos P g hexp (mu - 2)).
    assert (K8 : 0 ≤ 8 * (mgf P g (mu + 2) + mgf P g (mu - 2))) by linarith.
    assert (cN : continuity_pt (fun l => expectation P (fun x => g x * exp (l * g x))) mu)
      by exact (continuity_pt_of_near_lipschitz _ mu _ K8 (fun l h => mul_exp_near mu l h)).
    exact (continuity_pt_mult _ _ mu cN
             (continuity_pt_inv _ mu (Rlt_neq _ (mgf_pos P g hexp mu)) (mgf_continuous mu))).
  Qed.

  (** * 4. Reaching a value *)

  Lemma tilted_moment_eq (lam b : R)
    : expectation P (fun x => exp (lam * g x) * (g x - b))
      = (tilted_mean P g lam - b) * mgf P g lam.
  Proof.
    pose proof (integrable_mul_exp lam). pose proof (hexp lam).
    pose proof (integrable_scal (pmeasure P) (- b) (fun x => exp (lam * g x))).
    transitivity (expectation P (fun x => g x * exp (lam * g x) + (- b) * exp (lam * g x))).
    { apply ap. apply path_forall. intros x. ring_paths. }
    rewrite (expectation_plus P (fun x => g x * exp (lam * g x)) (fun x => (- b) * exp (lam * g x))).
    rewrite (expectation_scal P (- b) (fun x => exp (lam * g x))).
    unfold tilted_mean. change (expectation P (fun x => exp (lam * g x))) with (mgf P g lam).
    field_paths. exact (Rlt_Req_neq' _ (mgf_pos P g hexp lam)).
  Qed.

  (** At its own tilted mean, the tilted moment vanishes. *)
  Lemma tilted_moment_zero (lam : R)
    : expectation P (fun x => exp (lam * g x) * (g x - tilted_mean P g lam)) = 0.
  Proof.
    rewrite tilted_moment_eq. ring_paths.
  Qed.

  Lemma tilted_mean_above (b c : R) (hbc : b < c) (hp : 0 < P (ge_event g c))
    : {lam : R & ((0 ≤ lam) * (b < tilted_mean P g lam))%type}.
  Proof.
    pose (d := c - b). assert (dp : 0 < d) by (unfold d; linarith).
    pose (E := ge_event g c). assert (mE : is_measurable E) by exact (measurable_ge_event g c).
    pose (A := d * d * P E).
    assert (Ap : 0 < A) by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ dp dp) hp).
    pose (lam := 1 + / A). pose proof (Rinv_pos _ Ap) as iA.
    assert (l1 : 1 ≤ lam) by (unfold lam; linarith).
    assert (lp : 0 < lam) by linarith.
    pose proof (Rinv_pos _ lp) as il.
    exists lam. refine (Rlt_le_incl _ _ lp, _).
    (* [λA = A + 1 > 1] and [λ ≥ 1], so [λA > 1/λ]. *)
    assert (lA : lam * A = A + 1) by (unfold lam; field_paths; exact (Rlt_Req_neq' _ Ap)).
    assert (gap : / lam < lam * A).
    { assert (w : 1 < lam * (lam * A)).
      { rewrite lA. pose proof (Rmult_le_compat_r (A + 1) 1 lam ltac:(linarith) l1). linarith. }
      pose proof (Rmult_lt_compat_l _ _ _ il w) as w2.
      assert (q : / lam * (lam * (lam * A)) = lam * A) by (field_paths; exact (Rlt_Req_neq' _ lp)).
      rewrite q in w2. assert (q2 : / lam * 1 = / lam) by ring_paths. rewrite q2 in w2. exact w2. }
    (* Pointwise, [e^{λg}(g - b) ≥ e^{λb}(λd² 1_E - 1/λ)]. *)
    pose (L := fun x => exp (lam * b) * (lam * (d * d)) * rind E x + exp (lam * b) * (- / lam)).
    assert (pw : forall x, L x ≤ exp (lam * g x) * (g x - b)).
    { intros x. unfold L. pose proof (exp_pos (lam * b)) as eb.
      assert (q : exp (lam * g x) * (g x - b)
                  = exp (lam * b) * ((g x - b) * exp (lam * (g x - b)))).
      { assert (r : lam * g x = lam * b + lam * (g x - b)) by ring_paths.
        rewrite r, exp_plus. ring_paths. }
      rewrite q.
      assert (k : lam * (d * d) * rind E x + (- / lam) ≤ (g x - b) * exp (lam * (g x - b))).
      { destruct (Rle_lt_dec c (g x)) as [inE | outE].
        - rewrite (rind_in E x inE).
          pose proof (mul_exp_ge_tail lam d (g x - b) (Rlt_le_incl _ _ lp) dp
                        ltac:(unfold d; linarith)).
          linarith.
        - rewrite (rind_out E x (fun k => Rlt_not_le _ _ outE k)).
          pose proof (mul_exp_ge_neg_inv lam (g x - b) lp). linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ eb) k) as k2.
      assert (q2 : exp (lam * b) * (lam * (d * d)) * rind E x + exp (lam * b) * - / lam
                   = exp (lam * b) * (lam * (d * d) * rind E x - / lam)) by ring_paths.
      rewrite q2. exact k2. }
    pose proof (integrable_prind P E mE).
    pose proof (integrable_scal (pmeasure P) (exp (lam * b) * (lam * (d * d))) (rind E)).
    pose proof (integrable_const P (exp (lam * b) * (- / lam))).
    assert (iL : IsIntegrable (pmeasure P) L) by exact (integrable_plus _ _ _).
    assert (iR : IsIntegrable (pmeasure P) (fun x => exp (lam * g x) * (g x - b))).
    { pose proof (integrable_mul_exp lam). pose proof (hexp lam).
      pose proof (integrable_scal (pmeasure P) (- b) (fun x => exp (lam * g x))).
      assert (q : (fun x => exp (lam * g x) * (g x - b))
                  = (fun x => g x * exp (lam * g x) + (- b) * exp (lam * g x)))
        by (apply path_forall; intros x; ring_paths).
      rewrite q. exact (integrable_plus _ _ _). }
    pose proof (expectation_mono P _ _ pw) as m. unfold L in m.
    rewrite (expectation_plus P (fun x => exp (lam * b) * (lam * (d * d)) * rind E x)
               (fun _ => exp (lam * b) * - / lam)) in m.
    rewrite (expectation_scal P _ (rind E)), (expectation_rind P E mE), (expectation_const P) in m.
    rewrite tilted_moment_eq in m.
    pose proof (exp_pos (lam * b)) as eb. pose proof (mgf_pos P g hexp lam) as m0.
    assert (pos : 0 < exp (lam * b) * (lam * (d * d)) * P E + exp (lam * b) * - / lam).
    { assert (q : exp (lam * b) * (lam * (d * d)) * P E + exp (lam * b) * - / lam
                  = exp (lam * b) * (lam * A - / lam)) by (unfold A; ring_paths).
      rewrite q. apply Rmult_lt_0_compat; [exact eb | linarith]. }
    destruct (Rle_lt_dec (tilted_mean P g lam) b) as [no | yes]; [| exact yes].
    assert (z : (tilted_mean P g lam - b) * mgf P g lam ≤ 0).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ m0) no) as w.
      assert (q : (tilted_mean P g lam - b) * mgf P g lam
                  = tilted_mean P g lam * mgf P g lam - b * mgf P g lam) by ring_paths.
      rewrite q. linarith. }
    destruct (Rlt_not_le _ _ (Rlt_le_trans _ _ _ pos m) z).
  Qed.

  Lemma tilted_mean_ivt (lam0 b : R) (hl : 0 ≤ lam0) (h0 : expectation P g ≤ b)
    (h1 : b ≤ tilted_mean P g lam0)
    : {lam : R & ((0 ≤ lam) * (lam ≤ lam0) * (tilted_mean P g lam = b))%type}.
  Proof.
    refine (ivt_value (tilted_mean P g) 0 lam0 b hl (fun x _ _ => tilted_mean_continuous x) _ h1).
    rewrite tilted_mean_zero. exact h0.
  Qed.

  Theorem tilted_mean_reaches (b c : R) (hb : expectation P g ≤ b) (hbc : b < c)
    (hp : 0 < P (ge_event g c))
    : {lam : R & ((0 ≤ lam) * (tilted_mean P g lam = b))%type}.
  Proof.
    destruct (tilted_mean_above b c hbc hp) as [lam0 [l0 gt]].
    destruct (tilted_mean_ivt lam0 b l0 hb (Rlt_le_incl _ _ gt)) as [lam [[a1 _] a3]].
    exact (lam; (a1, a3)).
  Qed.

End Tilted.
