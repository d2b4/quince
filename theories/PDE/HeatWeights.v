(** The weights of the heat equation's Fourier series. The term of frequency [ν] in the
    solution of [u_t = u_xx] carries the factor [exp (−ν² t)], and its [j]-th derivative
    in [t] (or [2j]-th in [x]) the factor [ν^{2j}]. For [t ≥ t₀ > 0] and [n ≥ 1], with
    [ν = trig_freq n],
    [(ν²)^j exp (−ν² t) ≤ 16 ((j + 1)/t₀)^{j+1} / (n + 1)²],
    from [(y/(j + 1))^{j+1} ≤ exp y] at [y = ν² t₀] and [4ν ≥ n + 1]; so the weights at
    [t₀] are summable, and every termwise derivative of the series has coefficients
    dominated by a multiple of [1/(n + 1)²].

    Original, for the heat equation on the circle of J. K. Hunter and B. Nachtergaele,
    Applied Analysis (2001), section 7.3, (7.15), p. 161, and (7.20), p. 162. A bound
    [|c_n| ≤ C/|n|^α] with [α > 1] gives absolute and uniform convergence, and with
    [α > 2] a continuously differentiable sum: J. Lebl, Basic Analysis II (version 6.3,
    2026), Propositions 11.8.4 and 11.8.5, p. 196. The weight bound with its constant
    is this file's own.

    Contents:
    1. Polynomial times exponential decay
    2. The weights

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.Analysis Require Import Exp.
From Quince.Analysis Require Import ExpPolyDecay.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import InverseSquares.
From Quince.Fourier Require Import TrigDerivative.

Local Open Scope hierarchy_scope.

(** * 1. Polynomial times exponential decay *)

(** [s^{j+1} exp (−s t) ≤ ((j + 1)/t₀)^{j+1}] for [s ≥ 0] and [t ≥ t₀ > 0]. *)
Lemma heat_decay_pow `{lem : ExcludedMiddle} `{ua : Univalence}
    (s t0 t : R) (j : nat) (hs : 0 ≤ s) (h0 : 0 < t0) (ht : t0 ≤ t)
  : pow s j.+1 * exp (- (s * t)) ≤ pow (INR j.+1 / t0) j.+1.
Proof.
  assert (hj : 0 < INR j.+1) by exact (INR_S_pos j).
  assert (hy : 0 ≤ s * t0) by positivity.
  pose proof (exp_ge_pow (s * t0) j hy) as g.
  assert (e : pow s j.+1 = pow (INR j.+1 / t0) j.+1 * pow (s * t0 * / INR j.+1) j.+1).
  { rewrite <- pow_mult_distrib. apply ap10. apply ap. cfield_paths. split; positivity. }
  assert (m : exp (- (s * t)) ≤ exp (- (s * t0))).
  { apply exp_le. assert (0 ≤ s * (t - t0)) by positivity. linarith. }
  assert (one : exp (s * t0) * exp (- (s * t0)) = 1).
  { rewrite <- exp_plus. assert (z : s * t0 + - (s * t0) = 0) by cring_paths.
    rewrite z. exact exp_0. }
  rewrite e.
  assert (pe : pow (s * t0 / INR j.+1) j.+1 * exp (- (s * t)) ≤ 1).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos _)) g) _).
    rewrite <- one. apply Rmult_le_compat_l; [positivity | exact m]. }
  assert (hc : 0 ≤ pow (INR j.+1 / t0) j.+1) by positivity.
  pose proof (Rmult_le_compat_l _ _ _ hc pe) as f. linarith.
Qed.

(** * 2. The weights *)

(** [(ν²)^j exp (−ν² t) ≤ 16 ((j + 1)/t₀)^{j+1} / (n + 1)²] for [ν = trig_freq n],
    [n ≥ 1] and [t ≥ t₀ > 0]. *)
Theorem heat_weight_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (t0 t : R) (j n : nat) (h0 : 0 < t0) (ht : t0 ≤ t) (hn : (0 < n)%nat)
  : pow (pow (INR (trig_freq n)) 2) j * exp (- (pow (INR (trig_freq n)) 2 * t))
    ≤ 16 * pow (INR j.+1 / t0) j.+1 * / (INR n.+1 * INR n.+1).
Proof.
  set (s := pow (INR (trig_freq n)) 2). set (X := pow s j * exp (- (s * t))).
  set (m := INR n.+1 * INR n.+1).
  assert (hm : 0 < m) by (pose proof (INR_S_pos n); unfold m; positivity).
  assert (ms : m ≤ 16 * s).
  { assert (q : INR n.+1 * INR n.+1 ≤ (4 * INR (trig_freq n)) * (4 * INR (trig_freq n))).
    { pose proof (pow_incr _ _ 2 (Rlt_le_incl _ _ (INR_S_pos n)) (trig_freq_lower n hn)) as q.
      rewrite !pow_two in q. linarith. }
    unfold m, s. rewrite pow_two. linarith. }
  assert (hs : 0 ≤ s) by (unfold s; positivity).
  assert (hX : 0 ≤ X) by (unfold X; positivity).
  assert (sx : s * X ≤ pow (INR j.+1 / t0) j.+1).
  { refine (transport (fun y => y ≤ _) _ (heat_decay_pow s t0 t j hs h0 ht)).
    unfold X. rewrite pow_S. cring_paths. }
  pose proof (Rmult_le_compat_r _ _ _ hX ms) as mx.
  assert (e : X = / m * (m * X)) by (cfield_paths; positivity).
  rewrite e. refine (Rle_trans _ (/ m * (16 * pow (INR j.+1 / t0) j.+1)) _ _ _).
  - apply Rmult_le_compat_l; [positivity | linarith].
  - linarith.
Qed.

(** The weights at [t₀ > 0] are summable: the term at [n = 0] is at most [1], and the
    others are dominated by [1/(n + 1)²]. *)
Theorem heat_weight_summable `{lem : ExcludedMiddle} `{ua : Univalence}
    (t0 : R) (h0 : 0 < t0) (j : nat)
  : {l : R & infinite_sum (fun n => pow (pow (INR (trig_freq n)) 2) j
                                     * exp (- (pow (INR (trig_freq n)) 2 * t0))) l}.
Proof.
  set (C := pow (INR j.+1 / t0) j.+1). assert (hC : 0 ≤ C) by (unfold C; positivity).
  destruct inverse_squares_summable as [l hl].
  refine (sum_cv_compare _ (fun n => (16 * C + 1) * / (INR n.+1 * INR n.+1)) _ _
            (infinite_sum_scal _ _ _ hl)).
  intros n. rewrite Rabs_pos_eq by positivity. destruct n as [| n].
  - assert (z : pow (INR (trig_freq 0)) 2 = 0) by (cbn; cring_paths).
    clearbody C.
    assert (i : / (INR 1 * INR 1) = 1).
    { assert (i1 : INR 1 * INR 1 = 1) by (cbn [INR]; cring_paths). rewrite i1. cfield_paths. }
    assert (hz : - (0 * t0) = 0) by cring_paths.
    rewrite z, hz, exp_0, i.
    pose proof (pow_le_one 0 j (Rle_refl _) (Rlt_le_incl _ _ Rlt_0_1)). linarith.
  - pose proof (heat_weight_bound t0 t0 j n.+1 h0 (Rle_refl _) (leq_succ (leq_zero_l n))) as b.
    fold C in b.
    assert (hm : 0 ≤ / (INR n.+2 * INR n.+2)) by (pose proof (INR_S_pos n.+1); positivity).
    linarith.
Qed.
