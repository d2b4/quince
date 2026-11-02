(** Tightness from convergent characteristic functions: if
    [Re φₙ(t) → Re φ(t)] for every [t], where [φ] is the characteristic
    function of a probability measure, then the sequence [Qₙ] is tight
    ([tight_of_char_fn]): for every [ε > 0] one [M] has
    [Qₙ (|x| > M) < ε] for all [n] ([tight]).

    Given [ε], the continuity of [Re φ] at [0], where it is [1], gives
    [u > 0] with [1 - Re φ < ε/4] on [[-u, u]], so
    [∫_{-u}^{u} (1 - Re φ) ≤ u ε / 2]. The integrals of [1 - Re φₙ]
    converge to it (Measure/RiemannBoundedConvergence), so for [n ≥ K]
    they are below [3 u ε / 4], and the truncation bound
    (Statistics/TruncationBound) gives [Qₙ (|x| > 2/u) < ε]. Each of the
    finitely many [Qₙ] with [n < K] has its own bound
    ([tail_small_finite]), and the largest of them all serves.

    Original. Avigad, Hölzl and Serafin, "A formally verified proof of
    the central limit theorem", arXiv 1405.7012v3, section 4.4, p. 31,
    use this step in Lévy's continuity theorem; Mathlib's
    [isTightMeasureSet_of_tendsto_charFun] (Mathlib commit 56a00585,
    [Mathlib/MeasureTheory/Measure/LevyConvergence.lean]) states it for
    a limit continuous at [0], for the statement only.

    Contents:
    1. Tightness
    2. Finitely many measures
    3. Tightness from characteristic functions
    4. Examples

    Layer: Statistics.
    Dependencies: Statistics TruncationBound, CharFnContinuity,
    CharacteristicFunction; Probability Slutsky, LebesgueExpectation,
    ProbabilityMeasure; Measure RiemannBoundedConvergence,
    MeasureMonotone, Integrable, MeasurableReal, Borel, MeasurableMap,
    SigmaAlgebra; Analysis IntegralContinuous, Integral, DarbouxSums,
    ComplexModulus, Complex, Continuity, LimitAlgebra, Sequences; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle,
    MinMax, Dist; Hierarchy Operations, Notations, Projective; HoTT
    Basics, Types, Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax
  Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Complex ComplexModulus
  DarbouxSums Integral IntegralContinuous.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone RiemannBoundedConvergence.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Slutsky.
From Quince.Statistics Require Import CharacteristicFunction CharFnContinuity TruncationBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Tightness *)

(** One [M] puts less than [ε] beyond [M] under every [Q n]. *)
Definition tight (Q : nat -> (R -> HProp) -> R) : Type
  := forall eps, 0 < eps -> merely {M : R & forall n, Q n (level_gt (fun x => Rabs x) M) < eps}.

Section Tight.

  Context `{Univalence} `{ExcludedMiddle} (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)}.

  (** A larger [M] leaves less beyond it. *)
  Lemma tail_mono (n : nat) (M M' : R) (hM : M ≤ M')
    : Q n (level_gt (fun x => Rabs x) M') ≤ Q n (level_gt (fun x => Rabs x) M).
  Proof.
    refine (measure_mono (Q n) _ _ (measurable_abs_gt idmap _ M') (measurable_abs_gt idmap _ M) _).
    intros x hx. exact (Rle_lt_trans _ _ _ hM hx).
  Qed.

  (** * 2. Finitely many measures *)

  Lemma tail_small_finite (eps : R) (he : 0 < eps)
    : forall K : nat,
      merely {M : R & forall k, (k.+1 <= K)%nat -> Q k (level_gt (fun x => Rabs x) M) < eps}.
  Proof.
    intro K. induction K as [| K IH].
    - exact (tr (0; fun k hk => Empty_rec (not_lt_zero_r k hk))).
    - pose proof (tail_small (Q K) eps he) as t. strip_truncations.
      destruct IH as [M1 h1], t as [M2 [_ h2]].
      refine (tr (Rmax M1 M2; _)). intros k hk.
      destruct (leq_succ_dichotomy hk) as [p | p].
      + assert (q : k = K) by exact (path_nat_succ _ _ p). destruct q^.
        exact (Rle_lt_trans _ _ _ (tail_mono _ _ _ (Rmax_r M1 M2)) h2).
      + exact (Rle_lt_trans _ _ _ (tail_mono k _ _ (Rmax_l M1 M2)) (h1 k p)).
  Qed.

  (** * 3. Tightness from characteristic functions *)

  Lemma one_minus_re_char_fn_bound (P : (R -> HProp) -> R) `{!IsProbabilityMeasure P} (t : R)
    : Rabs (1 - Re (char_fn P t)) ≤ 2.
  Proof.
    pose proof (Rle_trans _ _ _ (Rabs_Re_le _) (char_fn_bound P t)) as k.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_Ropp, Rabs_R1.
    assert (two : (1 : R) + 1 = 2) by ring_paths. linarith.
  Qed.

  Lemma continuity_one_minus_re (P : (R -> HProp) -> R) `{!IsProbabilityMeasure P} (t : R)
    : continuity_pt (fun s => 1 - Re (char_fn P s)) t.
  Proof.
    exact (continuity_pt_minus (fun _ => 1) _ t (continuity_pt_const 1 t)
             (char_fn_re_continuous P t)).
  Qed.

  Theorem tight_of_char_fn `{HasTrChoice 0 nat} (Q0 : (R -> HProp) -> R)
    `{!IsProbabilityMeasure Q0}
    (hc : forall t, Un_cv (fun n => Re (char_fn (Q n) t)) (Re (char_fn Q0 t)))
    : tight Q.
  Proof.
    intros eps he.
    assert (f4 : (0 : R) < 2 * 2) by exact (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2).
    assert (e4 : 0 < eps / 4)
      by (assert (f4' : (0 : R) < 4) by (pose proof Rlt_0_1; linarith); exact (Rdiv_pos _ _ he f4')).
    (* [u] with [1 - Re φ₀ ≤ ε/4] on [[-u, u]]. *)
    refine (Trunc_rec _ (char_fn_re_continuous Q0 0 _ e4)). intros [d [d0 hd]].
    set (u := d / 2).
    assert (u0 : 0 < u) by exact (Rdiv_pos _ _ d0 Rlt_0_2).
    assert (ud : u < d)
      by (unfold u; assert (dd : d = d / 2 + d / 2)
            by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)); linarith).
    assert (huu : - u ≤ u) by linarith.
    assert (r0 : Re (char_fn Q0 0) = 1) by exact (ap Re (char_fn_0 Q0)).
    set (g := fun s => 1 - Re (char_fn Q0 s)).
    assert (hg : forall y, - u ≤ y -> y ≤ u -> g y ≤ eps / 4).
    { intros y h1 h2. unfold g. destruct (LEM (y = 0) _) as [p | p].
      - rewrite p, r0. assert (z : (1 : R) - 1 = 0) by ring_paths. rewrite z.
        exact (Rlt_le_incl _ _ e4).
      - assert (yd : Rdist y 0 < d).
        { unfold Rdist. assert (y0 : y - 0 = y) by ring_paths. rewrite y0.
          refine (Rle_lt_trans _ _ _ _ ud). apply Rabs_le; linarith. }
        pose proof (hd y p yd) as k. rewrite r0 in k. unfold Rdist in k.
        pose proof (Rle_abs (- (Re (char_fn Q0 y) - 1))) as a. rewrite Rabs_Ropp in a.
        apply Rlt_le_incl. linarith. }
    (* The integrals of [1 - Re φₙ] converge to that of [1 - Re φ₀], at most [u ε / 2]. *)
    set (f := fun n s => 1 - Re (char_fn (Q n) s)).
    pose (pg := continuity_implies_RiemannInt g (- u) u huu
                  (fun s _ _ => continuity_one_minus_re Q0 s)).
    pose (pf := fun n => continuity_implies_RiemannInt (f n) (- u) u huu
                           (fun s _ _ => continuity_one_minus_re (Q n) s)).
    pose proof (snd (RiemannInt_is_integral g _ _ pg) _ (upper_sum_one g _ _ _ huu hg)) as I0.
    assert (hl : forall s, Un_cv (fun n => f n s) (g s))
      by (intro s; exact (CV_minus (fun _ => 1) _ _ _ (Un_cv_const 1) (hc s))).
    pose proof (riemann_bounded_convergence f g (fun n s => continuity_one_minus_re (Q n) s)
                  (fun s => continuity_one_minus_re Q0 s) 2
                  (fun n s => one_minus_re_char_fn_bound (Q n) s) hl (- u) u huu pf pg) as cv.
    assert (ue : 0 < u * (eps / 4)) by exact (Rmult_lt_0_compat _ _ u0 e4).
    refine (Trunc_rec _ (cv _ ue)). intros [K hK].
    refine (Trunc_rec _ (tail_small_finite eps he K)). intros [M1 h1].
    apply tr. exists (Rmax M1 (2 / u)). intro n.
    destruct (leq_dichotomy K n) as [kn | nk].
    2: exact (Rle_lt_trans _ _ _ (tail_mono n _ _ (Rmax_l M1 (2 / u))) (h1 n nk)).
    (* For [n ≥ K], the truncation bound. *)
    pose proof (hK n kn) as hn. unfold Rdist in hn.
    pose proof (Rle_abs (RiemannInt (f n) (- u) u (pf n) - RiemannInt g (- u) u pg)).
    pose proof (truncation_bound (Q n) u _ u0 (RiemannInt_is_integral (f n) _ _ (pf n))) as tb.
    refine (Rle_lt_trans _ _ _ (tail_mono n _ _ (Rmax_r M1 (2 / u)))
              (Rle_lt_trans _ _ _ tb _)).
    set (J := RiemannInt (f n) (- u) u (pf n)) in *.
    set (J0 := RiemannInt g (- u) u pg) in *.
    assert (q1 : eps / 4 * (u - - u) = 2 * (u * (eps / 4))) by ring_paths. rewrite q1 in I0.
    assert (Jb : J < 3 * (u * (eps / 4))) by linarith.
    pose proof (Rmult_lt_compat_l _ _ _ (Rinv_pos _ u0) Jb) as m.
    assert (q2 : / u * (3 * (u * (eps / 4))) = 3 * (eps / 4))
      by (field_paths; split; [exact (Rlt_Req_neq' _ f4) | exact (Rlt_Req_neq' _ u0)]).
    rewrite q2 in m.
    assert (q3 : eps = 4 * (eps / 4)) by (field_paths; exact (Rlt_Req_neq' _ f4)).
    linarith.
  Qed.

End Tight.

(** * 4. Examples *)

(** A single probability measure, repeated, is tight. *)
Example tight_const `{Univalence} `{ExcludedMiddle} (P : (R -> HProp) -> R)
  `{!IsProbabilityMeasure P}
  : tight (fun _ => P).
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (tail_small P eps he)).
  intros [M [_ hM]]. exact (M; fun _ => hM).
Qed.
