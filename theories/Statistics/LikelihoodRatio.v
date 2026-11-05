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

    The null events of finitely many such statements, indexed by a
    finite type, merely join into one ([holds_as_finite]).

    Original; the strong-law argument of Wald's consistency proof
    (Statistics/WaldConsistency), without the compactness.

    Contents:
    1. Null events over a finite index
    2. The likelihood ratio

    Layer: Statistics.
    Dependencies: Statistics Affinity, WaldLocal, WaldSample;
    Probability ProbabilityMeasure, LebesgueExpectation, NullEvents;
    Combinatorics FiniteType; Measure FiniteMeasure, MeasurableReal,
    Integrable, AlmostEverywhere, Pushforward, ChangeOfVariables,
    WithDensity, Measure, ExtendedReal, Borel, MeasurableMap,
    SigmaAlgebra; Analysis Exp, Ln, Sequences, ProductDivergent;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, Dist, MinMax, Archimedean; Hierarchy Operations, Notations,
    Subsets, RangeSum, FinSets, Projective; HoTT Basics, Types,
    Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum FinSets Projective.
From Quince.Combinatorics Require Import FiniteType.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax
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

(** * 1. Null events over a finite index *)

Section HoldsAS.

  Context `{Univalence} `{ExcludedMiddle} {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** Off a null event, [Q] holds. *)
  Definition HoldsAS (Q : Om -> Type) : Type
    := {N : Om -> HProp & prod (prod (is_measurable N) (P N = 0)) (forall w, ~ N w -> Q w)}.

  Example holds_as_at (Q : Om -> Type) (N : Om -> HProp) (mN : is_measurable N) (pN : P N = 0)
    (h : forall w, ~ N w -> Q w)
    : HoldsAS Q
    := (N; ((mN, pN), h)).

  Lemma holds_as_fin (m : nat) (Q : Fin m -> Om -> Type) (hQ : forall i, HoldsAS (Q i))
    : HoldsAS (fun w => forall i, Q i w).
  Proof.
    induction m as [| m IH].
    - exists ⊥. refine ((measurable_bot, measure_bot), _). intros w _ i. destruct i.
    - destruct (IH (fun i => Q (inl i)) (fun i => hQ (inl i))) as [N1 [[m1 p1] h1]].
      destruct (hQ (inr tt)) as [N2 [[m2 p2] h2]].
      exists (join N1 N2).
      refine ((measurable_join N1 N2 m1 m2, null_join P N1 N2 m1 m2 p1 p2), _).
      intros w nw [i | []].
      + exact (h1 w (fun u => nw (tr (inl u))) i).
      + exact (h2 w (fun u => nw (tr (inr u)))).
  Qed.

  Lemma holds_as_finite {I : Type} `{Finite I} (Q : I -> Om -> Type)
    (hQ : forall i, HoldsAS (Q i))
    : merely (HoldsAS (fun w => forall i, Q i w)).
  Proof.
    pose proof (merely_equiv_fin I) as e. strip_truncations. apply tr.
    destruct (holds_as_fin _ (fun k => Q (e^-1 k)) (fun k => hQ _)) as [N [mp h]].
    exists N. refine (mp, _). intros w nw i.
    exact (transport (fun j => Q j w) (eissect e i) (h w nw (e i))).
  Qed.

End HoldsAS.

(** * 2. The likelihood ratio *)

Section LikelihoodRatio.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    {Th : Type} (p : Th -> X -> R) (th0 : Th) (hpos : forall th x, 0 < p th x)
    `{hint : forall th, IsIntegrable mu (p th)} (htot : forall th, integral mu (p th) = 1)
    {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Y : nat -> Om -> X) `{hY : forall k, IsMeasurableMap (Y k)}
    (hind : PairwiseIndependentObs P Y)
    (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
    (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0)).

  (** The sum of the log ratios over the first [n + 1] observations. *)
  Definition llr_sum (th : Th) (n : nat) (w : Om) : R
    := sum_range (fun k => llr p th0 th (Y k w)) (S n).

  Example llr_sum_zero (th : Th) (w : Om)
    : llr_sum th 0 w = 0 + llr p th0 th (Y O w) := idpath.

  Theorem lik_ratio_cv (th : Th) (hne : ~ ae mu (fun x => p th x = p th0 x))
    : HoldsAS P (fun w => Un_cv (fun n => exp (llr_sum th n w)) 0).
  Proof.
    destruct (truncated_gibbs_gap mu (p th) (p th0) (hpos th) (hpos th0) (htot th) (htot th0) hne)
      as [c [hc neg]].
    pose (g := fun x => Rmax (ln c) (llr p th0 th x)).
    pose proof (integrable_measurable mu (f := p th)) as mth.
    pose proof (integrable_measurable mu (f := p th0)) as m0.
    pose proof (measurable_ln_pos (p th) (hpos th)) as l1.
    pose proof (measurable_ln_pos (p th0) (hpos th0)) as l0.
    (* Explicit arguments: instance search for this map runs out of memory. *)
    pose proof (@measurable_real_max H H0 X H1 IsSigmaAlgebra0 (fun _ => ln c)
                  (fun x => ln (p th x) - ln (p th0 x))
                  (@measurable_real_const H H0 X H1 IsSigmaAlgebra0 (ln c))
                  (@measurable_real_plus H H0 X H1 IsSigmaAlgebra0 _ _ l1
                     (@measurable_real_opp H H0 X H1 IsSigmaAlgebra0 _ l0))) as mg.
    change (IsMeasurableMap g) in mg.
    pose proof (integrable_truncated mu (p th) (p th0) (hpos th) (hpos th0) c hc) as ig.
    change (IsIntegrable mu (fun x => g x * p th0 x)) in ig.
    destruct (sample_average_cv mu (p th0) (fun x => Rlt_le_incl _ _ (hpos th0 x)) P Y hind
                hident hlaw g) as [N [[mN pN] cv]].
    exists N. refine ((mN, pN), _). intros w nw eps pe.
    set (m := integral mu (fun x => g x * p th0 x)) in *.
    assert (hm : m < 0) by exact neg.
    set (h := - m / 2). assert (hh : 0 < h) by (apply Rhalf_pos; linarith).
    assert (hn0 : h <> 0) by (intro e; rewrite e in hh; exact (Rlt_irrefl _ hh)).
    pose proof (cv w nw _ hh) as a. pose proof (archimedes (/ eps / h)) as b.
    strip_truncations. destruct a as [M1 h1], b as [M2 h2].
    apply tr. exists (M1 + M2)%nat. intros n hn.
    (* The sample mean of [g] is below [m / 2 = -h]. *)
    pose proof (Rdist_lt_bounds _ _ _ (h1 n (leq_trans (leq_add_r M1 M2) hn))) as [_ u].
    set (s := sum_range (fun k => g (Y k w)) (S n)) in u.
    pose proof (INR_S_pos n) as ip.
    assert (inz : INR (S n) <> 0) by (intro e; rewrite e in ip; exact (Rlt_irrefl _ ip)).
    assert (es : s / INR (S n) * INR (S n) = s).
    { transitivity (s * (INR (S n) * / INR (S n))); [ring_paths |].
      rewrite (Rinv_l _ inz). ring_paths. }
    pose proof (Rmult_lt_compat_r _ _ _ ip u) as u2. rewrite es in u2.
    assert (mh : m + h = - h) by (pose proof (Rhalf_sum (- m)); unfold h; linarith).
    assert (e4 : (m + h) * INR (S n) = - (h * INR (S n))) by (rewrite mh; ring_paths).
    rewrite e4 in u2.
    assert (ls : llr_sum th n w ≤ s).
    { unfold llr_sum, s. apply sum_range_le. intros i _. exact (Rmax_r _ _). }
    (* And [h (n + 1) ≥ h M2 > 1 / ε]. *)
    pose proof (INR_le _ _ (leq_trans (leq_add_l M2 M1) (leq_succ_r hn))) as iM.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hh) iM) as k1.
    pose proof (Rmult_lt_compat_l _ _ _ hh h2) as k2.
    assert (e3 : h * (/ eps / h) = / eps).
    { transitivity ((h * / h) * / eps); [ring_paths |]. rewrite (Rinv_l _ hn0). ring_paths. }
    rewrite e3 in k2.
    assert (key : / eps < - llr_sum th n w) by linarith.
    pose proof (exp_opp_small _ _ pe key) as k. rewrite Ropp_involutive in k.
    unfold Rdist. pose proof (exp_pos (llr_sum th n w)).
    rewrite (Rabs_pos_eq (exp (llr_sum th n w) - 0)) by linarith. linarith.
  Qed.

End LikelihoodRatio.
