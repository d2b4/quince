(** Cramér's theorem on the real line, the lower bound at the rate. For
    an independent sequence [f] of real variables with one law, every
    exponential moment finite, [E f 0 ≤ a], and [P (f 0 ≥ c) > 0] for
    some [c > a], and for every [ε > 0],
    [e^{-n (I(a) + ε)} ≤ P (Sₙ ≥ n a)] for all large [n]
    ([cramer_lower_rate]), where [I(a)] is the least upper bound of the
    rate set [{a λ - ln M(λ)}]. With [CramerUpper.cramer_upper_rate] this
    is Cramér's theorem for such [a], [(1/n) ln P (Sₙ ≥ n a) → -I(a)],
    stated without the logarithm of a probability.

    The proof takes [λ₀] with tilted mean above [a]
    ([TiltedMean.tilted_mean_above]), a [b] in [(a, m(λ₀)]] with
    [2 λ₀ (b - a) ≤ ε/2], and, by the intermediate value theorem, a
    [λ ≤ λ₀] with tilted mean [b]. At that tilt
    [CramerLower.cramer_lower_tilted] bounds the tail below by
    [e^{-n (λ(2b - a) - ln M(λ))} (1 - V/(n (b - a)²))], and
    [λ(2b - a) - ln M(λ) = (a λ - ln M(λ)) + 2 λ (b - a) ≤ I(a) + ε/2],
    so no continuity of [I] is needed. For large [n] the factor
    [1 - V/(n (b - a)²)] is at least [1/2], and [e^{-n ε/2} ≤ 1/2].

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, dated December 19,
    2025), Theorem 1.1 and the lower bound of
    its proof (pp. 3-4), read and rendered; the notes use the central
    limit theorem under the tilted law, and Chebyshev on a window is the
    hint's route. Poisat's theorem assumes only [a > E X] and lets [I(a)]
    be infinite; here [a] lies strictly below the top of the support, as
    the notes' hint for the lower bound warns may be needed, and [I(a)]
    is real. The rest is map row Large deviations (b3).

    Contents:
    1. The lower bound at the rate

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Completeness
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  Independence MarkovIntegral.
From Quince.Statistics Require Import CramerUpper CramerTilt CramerLower TiltedMean.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The lower bound at the rate *)

Section Cramer.

  Context {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f) (hlaw : forall k, law P (f k) = law P (f 0%nat))
    (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x))).

  Theorem cramer_lower_rate (a I : R) (hI : is_lub (rate_set P (f 0%nat) a) I)
    (ha : expectation P (f 0%nat) ≤ a) (c : R) (hac : a < c)
    (hp : 0 < P (ge_event (f 0%nat) c)) (eps : R) (he : 0 < eps)
    : merely {N : nat & forall n, (N <= n)%nat
        -> exp (- (INR n * (I + eps)))
           ≤ P (ge_event (fun x => sum_range (fun k => f k x) n) (INR n * a))}.
  Proof.
    assert (cancel : forall K u : R, 0 < K -> K * (u / K) = u)
      by (intros K u hK; cfield_paths; exact (Rlt_neq _ hK)).
    pose (g := f 0%nat). pose proof (hm 0%nat) as mg.
    (* A tilt [λ₀] with tilted mean above [a], and [b ∈ (a, m(λ₀)]] with [2 λ₀ (b - a) ≤ ε/2]. *)
    destruct (tilted_mean_above P g hexp a c hac hp) as [lam0 [l0 gt]].
    pose (e2 := eps / 2).
    assert (e2p : 0 < e2) by (unfold e2; exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ Rlt_0_2))).
    assert (eq2 : eps = 2 * e2) by (unfold e2; cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    assert (L1 : 0 < 2 * (lam0 + 1)) by (apply Rmult_lt_0_compat; [exact Rlt_0_2 | linarith]).
    pose (d := Rmin (tilted_mean P g lam0 - a) (e2 / (2 * (lam0 + 1)))).
    assert (dp : 0 < d).
    { apply Rmin_pos; [linarith | exact (Rmult_lt_0_compat _ _ e2p (Rinv_pos _ L1))]. }
    pose (b := a + d).
    assert (hb1 : b ≤ tilted_mean P g lam0).
    { pose proof (Rmin_l (tilted_mean P g lam0 - a) (e2 / (2 * (lam0 + 1)))).
      unfold b, d in *. linarith. }
    assert (ab : a < b) by (unfold b; linarith).
    (* The tilt [λ ≤ λ₀] with tilted mean [b]. *)
    destruct (tilted_mean_ivt P g hexp lam0 b l0 (Rle_trans _ _ _ ha (Rlt_le_incl _ _ ab)) hb1)
      as [lam [[lb0 lb1] mb]].
    assert (hb : expectation P (fun x => exp (lam * f 0%nat x) * (f 0%nat x - b)) = 0).
    { rewrite <- mb. exact (tilted_moment_zero P g hexp lam). }
    assert (rI : a * lam - ln (mgf P (f 0%nat) lam) ≤ I) by exact (fst hI _ (tr (lam; idpath))).
    assert (ld : 2 * lam * d ≤ e2).
    { assert (r : d ≤ e2 / (2 * (lam0 + 1))) by exact (Rmin_r _ _).
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ dp) lb1) as w1.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ L1) r) as w2.
      rewrite (cancel _ _ L1) in w2. linarith. }
    assert (rate : lam * (2 * b - a) - ln (mgf P (f 0%nat) lam) ≤ I + e2).
    { assert (q : lam * (2 * b - a) - ln (mgf P (f 0%nat) lam)
                  = (a * lam - ln (mgf P (f 0%nat) lam)) + 2 * lam * d) by (unfold b; cring_paths).
      rewrite q. linarith. }
    (* Large [n]: [n (b - a)² > 2 |V|] and [n ε/2 > 1]. *)
    pose (V := tilted_spread P (f 0%nat) lam b).
    assert (ddp : 0 < d * d) by exact (Rmult_lt_0_compat _ _ dp dp).
    pose proof (Rinv_pos _ e2p) as ie.
    assert (xv : 0 ≤ 2 * Rabs V / (d * d)).
    { apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ ddp))].
      pose proof (Rabs_pos V). linarith. }
    refine (Trunc_functor _ _ (archimedes (2 * Rabs V / (d * d) + / e2))). intros [n0 hn0].
    exists (S n0). intros n hn.
    assert (hn' : (0 < n)%nat) by exact (leq_trans (leq_succ (leq_zero_l n0)) hn).
    pose proof (INR_lt n0 n hn) as w. pose proof (INR_pos n hn') as np.
    assert (ne : 1 < INR n * e2).
    { pose proof (Rmult_lt_compat_r e2 (/ e2) (INR n) e2p ltac:(linarith)) as k.
      assert (q : / e2 * e2 = 1) by (cfield_paths; exact (Rlt_neq _ e2p)).
      rewrite q in k. exact k. }
    assert (nV : 2 * V < INR n * (d * d)).
    { pose proof (Rmult_lt_compat_r (d * d) (2 * Rabs V / (d * d)) (INR n) ddp ltac:(linarith)) as k.
      assert (q : 2 * Rabs V / (d * d) * (d * d) = 2 * Rabs V)
        by (cfield_paths; exact (Rlt_neq _ dp)).
      rewrite q in k. pose proof (Rle_abs V). linarith. }
    assert (bd : b - a = d) by (unfold b; cring_paths).
    pose (F := 1 - V / (INR n * ((b - a) * (b - a)))).
    assert (F2 : 1 ≤ 2 * F).
    { unfold F. rewrite bd.
      assert (kp : 0 < INR n * (d * d)) by exact (Rmult_lt_0_compat _ _ np ddp).
      pose proof (Rmult_lt_compat_l _ _ _ (Rinv_pos _ kp) nV) as k.
      assert (q : / (INR n * (d * d)) * (INR n * (d * d)) = 1)
        by (cfield_paths; split; apply Rlt_neq; [exact np | exact dp]).
      rewrite q in k.
      assert (q2 : V / (INR n * (d * d)) * 2 = / (INR n * (d * d)) * (2 * V)) by cring_paths.
      linarith. }
    assert (B2 : exp (- (INR n * e2)) * 2 ≤ 1).
    { pose proof (exp_tangent 0 (INR n * e2)) as t. rewrite exp_0 in t.
      pose proof (Rmult_le_compat_l _ 2 (exp (INR n * e2)) (Rlt_le_incl _ _ (exp_pos (- (INR n * e2))))
                    ltac:(linarith)) as k.
      rewrite <- exp_plus in k.
      assert (z : - (INR n * e2) + INR n * e2 = 0) by cring_paths. rewrite z, exp_0 in k. exact k. }
    pose proof (exp_pos (- (INR n * e2))) as B0.
    assert (BF : exp (- (INR n * e2)) ≤ F) by linarith.
    pose proof (cramer_lower_tilted P f hm hi hlaw hexp a b lam ab lb0 hb n hn') as lower.
    fold V in lower. fold F in lower.
    assert (AC : exp (- (INR n * (I + e2)))
                 ≤ exp (- (INR n * (lam * (2 * b - a) - ln (mgf P (f 0%nat) lam))))).
    { apply exp_le. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ np) rate). linarith. }
    assert (split : exp (- (INR n * (I + eps))) = exp (- (INR n * (I + e2))) * exp (- (INR n * e2))).
    { rewrite <- exp_plus. apply ap. rewrite eq2. cring_paths. }
    rewrite split. refine (Rle_trans _ _ _ _ lower).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ B0) AC) _).
    exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) BF).
  Qed.

End Cramer.

End Classical.
