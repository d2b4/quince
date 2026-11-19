(** The central limit theorem under Lindeberg's condition. Let
    [F m 0, ..., F m (len m - 1)] be the [m]th row of a triangular array:
    independent, with [E (F m k) = 0] and variances summing to [1], and
    let [Wₘ] be the row's sum. Lindeberg's condition says
    [Σₖ E [(F m k)² 1[|F m k| > ε]] → 0] for every [ε > 0]. Then
    [E h (Wₘ) → c] for every bounded [h] with a bounded derivative, [c]
    its expectation under the standard normal density
    ([lindeberg_clt]). Only second moments are assumed. Each row is
    given as a whole sequence [F m], independent with means [0], of
    which the first [len m] terms are summed.

    Given [δ > 0], take [ε] with [B₂ 3 ε / 2 < δ / 2], then [m] large
    enough that [L (ε) (B₂ / ε + 2 B₁) < δ / 2] in LindebergBound's
    [row_bound].

    Original. The condition is (3.34) of Ross, Fundamentals of Stein's
    method, Probability Surveys 8 (2011), arXiv 1109.1880v1, section
    3.5.2 (page 30), stated there for triangular arrays with
    [Var Wₙ = 1] and [n] terms in row [n]; the means [0] are implicit
    there, in the zero-bias distributions of his Theorem 3.22. Ross
    concludes convergence in law and proves it by zero-biasing
    (Theorems 3.22 and 3.23, page 31), which is not followed here. The
    conclusion here is weaker, for bounded [h] with a bounded derivative
    only; LindebergLevy reads it in law.

    Contents:
    1. The limit

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable.
From Quince.Analysis Require Import Derivatives Sequences.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  Density NormalDensity SteinRow LindebergBound.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The limit *)

Section Lindeberg.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> nat -> X -> R) (len : nat -> nat)
    (hm : forall m k, IsMeasurableMap (F m k)) (hi : forall m, IndependentRVSeq P (F m))
    (hint1 : forall m k, IsIntegrable (pmeasure P) (F m k))
    (hint2 : forall m k, IsIntegrable (pmeasure P) (fun x => F m k x * F m k x))
    (hmean : forall m k, expectation P (F m k) = 0)
    (hvar : forall m, sum_range (fun k => expectation P (fun x => F m k x * F m k x)) (len m) = 1)
    (hL : forall eps, 0 < eps -> Un_cv (fun m => lindeberg_sum P (F m) (len m) eps) 0).

  Theorem lindeberg_clt (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
    : Un_cv (fun m => expectation P (fun x => h (row_sum (F m) (len m) x))) c.
  Proof.
    intros d hdp.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hb 0)) as Hbp.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hb1 0)) as Hdp.
    pose proof (Rabs_pos c) as cp.
    set (B1 := 3 * (Hb + Rabs c)). set (B2 := 3 * (2 * (Hb + Rabs c) + Hd)).
    assert (B1p : 0 ≤ B1) by (unfold B1; linarith).
    assert (B2p : 0 ≤ B2) by (unfold B2; linarith).
    assert (K1p : 0 < B2 + 1) by linarith.
    (* [ε = δ / (3 (B₂ + 1))], so [B₂ 3 ε / 2 < δ / 2]. *)
    set (eps := d / (3 * (B2 + 1))).
    assert (t3 : 0 < 3 * (B2 + 1)) by (apply Rmult_lt_0_compat; [linarith | exact K1p]).
    assert (ep : 0 < eps) by exact (Rmult_lt_0_compat _ _ hdp (Rinv_pos _ t3)).
    assert (e1 : d / 2 - B2 * (3 * eps / 2) = d / 2 * / (B2 + 1)).
    { unfold eps. cfield_paths.
      repeat split; apply Rlt_neq;
        first [exact K1p | exact Rlt_0_2 | change (0 < (3 : R)); linarith]. }
    assert (q1 : 0 < d / 2 * / (B2 + 1))
      by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hdp (Rinv_pos _ Rlt_0_2))
                  (Rinv_pos _ K1p)).
    (* [L (ε) < η = δ / (2 (K + 1))], so [K L (ε) < δ / 2]. *)
    set (K := B2 * / eps + 2 * B1).
    assert (Kp : 0 ≤ K)
      by (unfold K; pose proof (Rmult_le_pos _ _ B2p (Rlt_le_incl _ _ (Rinv_pos _ ep))); linarith).
    assert (K2p : 0 < K + 1) by linarith.
    set (eta := d / 2 * / (K + 1)).
    assert (etap : 0 < eta)
      by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hdp (Rinv_pos _ Rlt_0_2))
                  (Rinv_pos _ K2p)).
    assert (e2 : d / 2 - K * eta = eta).
    { unfold eta. cfield_paths. constructor; apply Rlt_neq; first [exact K2p | exact Rlt_0_2]. }
    refine (Trunc_functor (-1) _ (hL eps ep eta etap)). intros [N hN']. exists N.
    intros m lm. pose proof (hN' m lm) as q. unfold Rdist in q |- *.
    set (L := lindeberg_sum P (F m) (len m) eps) in *.
    assert (e0 : L - 0 = L) by cring_paths. rewrite e0 in q.
    pose proof (Rle_abs L) as la.
    pose proof (Rmult_le_compat_l _ _ _ Kp (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ la q))) as kl.
    pose proof (row_bound P (F m) (hm m) (hi m) (hint1 m) (hint2 m) (hmean m) (len m) (hvar m)
                  h h' hd Hb Hd hb hb1 c hN eps ep) as rb.
    fold B1 B2 L in rb.
    assert (e3 : B2 * (3 * eps / 2 + / eps * L) + 2 * B1 * L = B2 * (3 * eps / 2) + K * L)
      by (unfold K; cring_paths).
    rewrite e3 in rb.
    (* linarith reads only inequalities. *)
    rewrite <- e1 in q1. rewrite <- e2 in etap. linarith.
  Qed.

End Lindeberg.

End Classical.
