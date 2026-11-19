(** The likelihood ratio of a wrong parameter tends to zero. A model of
    positive densities [p θ] over [μ] is observed through a sample [Y k]
    with law [p θ₀ μ] (Statistics/WaldSample). If [p θ] differs from
    [p θ₀] on a set of positive measure, then off a null event

      [exp (Σ_{k ≤ n} ln (p θ (Y k) / p θ₀ (Y k))) → 0]

    ([lik_ratio_cv]). Affinity's truncated Gibbs inequality gives a
    level [c > 0] at which [max (ln c) (ln (p θ / p θ₀))] has negative
    mean [m] under [p θ₀]; by the strong law its sample sums are
    eventually below [(n + 1) m / 2], and they bound the sums of the log
    ratios, so the ratio is eventually below [e^{(n+1) m / 2}], which
    is below any [ε > 0] once [-(n + 1) m / 2 > 1 / ε].

    The statement is [ae (pmeasure P)] of Measure/AlmostEverywhere, so
    finitely many of them join by [ae_forall_finite].

    Original; the strong-law argument of Wald's consistency proof
    (Statistics/WaldConsistency), without the compactness.

    Contents:
    1. The likelihood ratio

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  FiniteMeasure MeasurableReal Integrable AlmostEverywhere Pushforward ChangeOfVariables
  WithDensity.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation NullEvents.
From Quince.Statistics Require Import Affinity WaldLocal WaldSample.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The likelihood ratio *)

Section LikelihoodRatio.

  (** The sum of the log ratios over the first [n + 1] observations. *)
  Definition llr_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Th : Type} (p : Th -> X -> R) (th0 : Th) {Om : Type} (Y : nat -> Om -> X)
      (th : Th) (n : nat) (w : Om) : R
    := sum_range (fun k => llr p th0 th (Y k w)) (S n).

  Example llr_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Th : Type} (p : Th -> X -> R) (th0 : Th) {Om : Type} (Y : nat -> Om -> X)
      (th : Th) (w : Om)
    : llr_sum p th0 Y th 0 w = 0 + llr p th0 th (Y O w) := idpath.

  Theorem lik_ratio_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} {Th : Type} (p : Th -> X -> R)
      (th0 : Th) (hpos : forall th x, 0 < p th x) `{hint : forall th, IsIntegrable mu (p th)}
      (htot : forall th, integral mu (p th) = 1) {Om : Type} `{H0 : Measurable Om}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Om} (P : (Om -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Y : nat -> Om -> X)
      `{hY : forall k, IsMeasurableMap (Y k)} (hind : PairwiseIndependentObs P Y)
      (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
      (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0))
      (th : Th) (hne : ~ ae mu (fun x => p th x = p th0 x))
    : ae (pmeasure P) (fun w => Un_cv (fun n => exp (llr_sum p th0 Y th n w)) 0).
  Proof.
    destruct (truncated_gibbs_gap mu (p th) (p th0) (hpos th) (hpos th0) (htot th) (htot th0) hne)
      as [c [hc neg]].
    pose (g := fun x => Rmax (ln c) (llr p th0 th x)).
    pose proof (integrable_measurable mu (f := p th)) as mth.
    pose proof (integrable_measurable mu (f := p th0)) as m0.
    pose proof (measurable_ln_pos (p th) (hpos th)) as l1.
    pose proof (measurable_ln_pos (p th0) (hpos th0)) as l0.
    (* Explicit arguments: instance search for this map runs out of memory. *)
    pose proof (@measurable_real_max X H IsSigmaAlgebra0 _ _ (fun _ => ln c)
                  (fun x => ln (p th x) - ln (p th0 x))
                  (@measurable_real_const X H IsSigmaAlgebra0 _ _ (ln c))
                  (@measurable_real_plus X H IsSigmaAlgebra0 _ _ _ _ l1
                     (@measurable_real_opp X H IsSigmaAlgebra0 _ _ _ l0))) as mg.
    change (IsMeasurableMap g) in mg.
    pose proof (integrable_truncated mu (p th) (p th0) (hpos th) (hpos th0) c hc) as ig.
    change (IsIntegrable mu (fun x => g x * p th0 x)) in ig.
    refine (ae_mono _ _ _ _ (sample_average_cv mu (p th0) (fun x => Rlt_le_incl _ _ (hpos th0 x))
                              P Y hind hident hlaw g)).
    intros w cv eps pe.
    set (m := integral mu (fun x => g x * p th0 x)) in *.
    assert (hm : m < 0) by exact neg.
    set (h := - m / 2). assert (hh : 0 < h) by (apply Rhalf_pos; linarith).
    assert (hn0 : h <> 0) by (intro e; rewrite e in hh; exact (Rlt_irrefl _ hh)).
    pose proof (cv _ hh) as a. pose proof (archimedes (/ eps / h)) as b.
    strip_truncations. destruct a as [M1 h1], b as [M2 h2].
    apply tr. exists (M1 + M2)%nat. intros n hn.
    (* The sample mean of [g] is below [m / 2 = -h]. *)
    pose proof (Rdist_lt_bounds _ _ _ (h1 n (leq_trans (leq_add_r M1 M2) hn))) as [_ u].
    set (s := sum_range (fun k => g (Y k w)) (S n)) in u.
    pose proof (INR_S_pos n) as ip.
    assert (inz : INR (S n) <> 0) by (intro e; rewrite e in ip; exact (Rlt_irrefl _ ip)).
    assert (es : s / INR (S n) * INR (S n) = s).
    { transitivity (s * (INR (S n) * / INR (S n))); [cring_paths |].
      rewrite (Rinv_l _ inz). cring_paths. }
    pose proof (Rmult_lt_compat_r _ _ _ ip u) as u2. rewrite es in u2.
    assert (mh : m + h = - h) by (pose proof (Rhalf_sum (- m)); unfold h; linarith).
    assert (e4 : (m + h) * INR (S n) = - (h * INR (S n))) by (rewrite mh; cring_paths).
    rewrite e4 in u2.
    assert (ls : llr_sum p th0 Y th n w ≤ s).
    { unfold llr_sum, s. apply sum_range_le. intros i _. exact (Rmax_r _ _). }
    (* And [h (n + 1) ≥ h M2 > 1 / ε]. *)
    pose proof (INR_le _ _ (leq_trans (leq_add_l M2 M1) (leq_succ_r hn))) as iM.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hh) iM) as k1.
    pose proof (Rmult_lt_compat_l _ _ _ hh h2) as k2.
    assert (e3 : h * (/ eps / h) = / eps).
    { transitivity ((h * / h) * / eps); [cring_paths |]. rewrite (Rinv_l _ hn0). cring_paths. }
    rewrite e3 in k2.
    assert (key : / eps < - (llr_sum p th0 Y) th n w) by linarith.
    pose proof (exp_opp_small _ _ pe key) as k. rewrite Ropp_involutive in k.
    unfold Rdist. pose proof (exp_pos (llr_sum p th0 Y th n w)).
    rewrite (Rabs_pos_eq (exp (llr_sum p th0 Y th n w) - 0)) by linarith. linarith.
  Qed.

End LikelihoodRatio.
