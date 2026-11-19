(** Three inequalities for two-point bounds whose likelihood ratio is
    not a fixed power. For two laws [P] and [Q] on a finite type, a test
    answering [Q] on [A] and [P] off it errs with probability
    [P (not A) + Q A ≥ B² / 2], [B = Σ_x √(P x Q x)] their affinity: at
    each point the two masses the test keeps and drops have the product
    [P x Q x], so their weighted mean bounds its square root. For
    weights [w] summing to [1], [exp (Σ w a) ≤ Σ w exp a] (Jensen's
    inequality, from the tangent at the mean). And one Bernoulli draw at
    [p] has expected log ratio [p ln (q/p) + (1 - p) ln ((1-q)/(1-p))]
    at least [-χ²(p, q)], [χ²(p, q) = (q - p)² / (q (1 - q))], since
    [ln x ≥ 1 - 1/x].

    Original; nothing copied. The general form of the two-point bound
    of Probability/TwoPointBound, for lemma 16 of Azar, Munos and Kappen
    (2013), "Minimax PAC bounds on the sample complexity of
    reinforcement learning with a generative model", authors'
    manuscript hal-00831875v1, pp. 21-23, at a random number of draws.

    Contents:
    1. The two-point bound for two finite laws
    2. Jensen's inequality for the exponential
    3. The log ratio of one draw
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Probability Require Import BernoulliHistory TwoPointBound.
Local Open Scope hierarchy_scope.

(** * 1. The two-point bound for two finite laws *)

Section MassTwoPoint.

  (** A test answering [Q] on [A] and [P] off it errs with probability
      at least half the square of the affinity [Σ_x √(P x Q x)]. *)
  Theorem mass_two_point `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (P Q : X -> R) (hP0 : forall x, 0 ≤ P x) (hQ0 : forall x, 0 ≤ Q x)
      (hP : fsum P = 1) (hQ : fsum Q = 1) (A : X -> Bool)
    : fsum (fun x => sqrt (P x * Q x)) * fsum (fun x => sqrt (P x * Q x))
      ≤ 2 * fsum (fun x => if A x then Q x else P x).
  Proof.
    set (B := fsum (fun x => sqrt (P x * Q x))).
    pose (s := fun x => if A x then Q x else P x).
    pose (s' := fun x => if A x then P x else Q x).
    change (B * B ≤ 2 * fsum s).
    assert (hS' : fsum s + fsum s' = 2).
    { refine ((fsum_plus _ _)^ @ _).
      assert (e : fsum (fun x => s x + s' x) = fsum (fun x => P x + Q x)).
      { apply fsum_ext; intro x. unfold s, s'. destruct (A x); cring_paths. }
      rewrite e, fsum_plus, hP, hQ. cring_paths. }
    assert (hB0 : 0 ≤ B).
    { apply fsum_nonneg; intro x. apply sqrt_pos. }
    assert (hs : forall x, 0 ≤ s x) by (intro x; unfold s; destruct (A x); trivial).
    assert (hs' : forall x, 0 ≤ s' x) by (intro x; unfold s'; destruct (A x); trivial).
    assert (hsum : 2 * 2 * B * B ≤ 2 * 2 * fsum s + B * B * fsum s').
    { unfold B at 2. rewrite (fsum_mult_l (2 * 2 * B) _), (fsum_mult_l (2 * 2) s),
        (fsum_mult_l (B * B) s'), <- fsum_plus.
      apply fsum_le; intro x.
      assert (e : sqrt (P x * Q x) * sqrt (P x * Q x) = s x * s' x).
      { rewrite (sqrt_sqrt _ (Rmult_le_pos _ _ (hP0 x) (hQ0 x))).
        unfold s, s'; destruct (A x); cring_paths. }
      exact (mean_sqrt_le _ _ _ 2 B (hs x) (hs' x) e). }
    assert (hS0 : 0 ≤ fsum s) by exact (fsum_nonneg _ hs).
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr B) hS0).
    assert (e2 : B * B * fsum s' = B * B * 2 - B * B * fsum s).
    { rewrite <- hS'. cring_paths. }
    rewrite e2 in hsum. linarith.
  Qed.

End MassTwoPoint.

(** * 2. Jensen's inequality for the exponential *)

(** For weights [w] summing to [1], [exp (Σ w a) ≤ Σ w exp a]: each
    [exp (a x)] lies above the tangent at the mean. *)
Lemma exp_mean_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} (w a : X -> R) (h0 : forall x, 0 ≤ w x)
  (h1 : fsum w = 1)
  : exp (fsum (fun x => w x * a x)) ≤ fsum (fun x => w x * exp (a x)).
Proof.
  set (m := fsum (fun x => w x * a x)).
  assert (e : fsum (fun x => w x * (exp m * (1 + (a x - m))))
              = fsum (fun x => exp m * (1 - m) * w x + exp m * (w x * a x))).
  { apply fsum_ext; intro x. cring_paths. }
  rewrite fsum_plus, <- fsum_mult_l, <- fsum_mult_l, h1 in e. fold m in e.
  assert (e' : exp m * (1 - m) * 1 + exp m * m = exp m) by cring_paths.
  rewrite e' in e. rewrite <- e.
  apply fsum_le; intro x. exact (Rmult_le_compat_l _ _ _ (h0 x) (exp_tangent m (a x))).
Qed.

(** * 3. The log ratio of one draw *)

(** The chi-square divergence of the draw at [p] from the draw at [q]. *)
Definition chi2 `{lem : ExcludedMiddle} `{ua : Univalence}
    (p q : R) : R := (q - p) * (q - p) / (q * (1 - q)).

Lemma chi2_same `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) : chi2 p p = 0.
Proof. unfold chi2. cring_paths. Qed.

Lemma ln_ge_one_minus_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : 1 - / x ≤ ln x.
Proof.
  pose proof (ln_le_sub1 (/ x) (Rinv_pos _ hx)) as k. rewrite (ln_Rinv x hx) in k. linarith.
Qed.

(** One draw at [p] lowers the expected log ratio by at most the
    chi-square divergence. *)
Lemma draw_log_ratio `{lem : ExcludedMiddle} `{ua : Univalence}
    (p q : R) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
  : - chi2 p q ≤ p * ln (q / p) + (1 - p) * ln ((1 - q) / (1 - p)).
Proof.
  assert (hp' : 0 < 1 - p) by linarith. assert (hq' : 0 < 1 - q) by linarith.
  pose proof (ln_ge_one_minus_inv (q / p) (Rmult_lt_0_compat _ _ hq (Rinv_pos _ hp))) as k1.
  pose proof (ln_ge_one_minus_inv ((1 - q) / (1 - p)) (Rmult_lt_0_compat _ _ hq' (Rinv_pos _ hp')))
    as k2.
  assert (e1 : / (q / p) = p / q).
  { cfield_paths. repeat split; apply Rlt_neq; assumption. }
  assert (e2 : / ((1 - q) / (1 - p)) = (1 - p) / (1 - q)).
  { cfield_paths. repeat split; apply Rlt_neq; assumption. }
  rewrite e1 in k1. rewrite e2 in k2.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hp) k1) as m1.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hp') k2) as m2.
  assert (e : - chi2 p q = p * (1 - p / q) + (1 - p) * (1 - (1 - p) / (1 - q))).
  { unfold chi2. cfield_paths. repeat split; apply Rlt_neq; assumption. }
  rewrite e. linarith.
Qed.

(** * 4. Examples *)

Example chi2_value `{lem : ExcludedMiddle} `{ua : Univalence}
    (p q : R) : chi2 p q = (q - p) * (q - p) / (q * (1 - q)) := idpath.

(** Equal draws diverge by nothing. *)
Example chi2_half `{lem : ExcludedMiddle} `{ua : Univalence}
    : chi2 (/ 2) (/ 2) = 0 := chi2_same (/ 2).
