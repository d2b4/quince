(** Lindeberg's condition for independent, identically distributed
    summands. Real variables [f k] with one law ([IdenticalLaws]) and
    [E (f 0)² < ∞] satisfy Lindeberg's condition after division by
    [√(n + 1)] ([lindeberg_iid]): each of the [n + 1] terms of the
    Lindeberg sum is [E [(f 0)² 1[|f 0 / √(n + 1)| > ε]] / (n + 1)], by
    IndependentSample's [expectation_identical], so the sum is that
    expectation, which tends to [0] by dominated convergence under
    [(f 0)²]. A function of [f k] is integrable when that of [f 0] is
    ([integrable_identical]).

    Original. Lindeberg's condition is (3.34) of Ross, Fundamentals of
    Stein's method, Probability Surveys 8 (2011), arXiv 1109.1880v1,
    section 3.5.2 (page 30); that i.i.d. summands with a finite variance
    satisfy it is the dominated convergence argument above, written
    here without a source. Step 1 of the route in the repository's hints
    for section 22, "Maximum likelihood (b)".

    Contents:
    1. Identically distributed variables
    2. Lindeberg's condition for i.i.d. summands
    3. Examples

    Layer: Probability.
    Dependencies: ProbabilityMeasure, LebesgueExpectation,
    IndependentSample, TailSplit, LindebergBound; Measure SigmaAlgebra,
    MeasurableMap, Borel, MeasurableReal, Integrable, IntegrableSets,
    IndicatorReal, ChangeOfVariables, MeasureAgree,
    DominatedConvergence; Analysis
    Sequences, Sqrt; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, AbsTriangle, Dist, Archimedean; Hierarchy Operations,
    Notations, Orders, RangeSum, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  Archimedean.
From Quince.Analysis Require Import Sequences Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IntegrableSets IndicatorReal ChangeOfVariables MeasureAgree DominatedConvergence.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation IndependentSample
  TailSplit LindebergBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Identically distributed variables *)

Section Identical.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hl : IdenticalLaws P f).

  (** A function of [f k] is integrable when that of [f 0] is. *)
  Lemma integrable_identical (g : R -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable (pmeasure P) (fun x => g (f 0%nat x))} (k : nat)
    : IsIntegrable (pmeasure P) (fun x => g (f k x)).
  Proof.
    pose proof (hm k). pose proof (hm 0%nat).
    pose proof (integrable_pushforward (f 0%nat) (pmeasure P) g) as i0.
    refine (integrable_of_pushforward (f k) (pmeasure P) g
              (IsIntegrable0 := integrable_agree _ _ _ g (IsIntegrable0 := i0))).
    intros V mV. exact (ap _ (hl k V mV))^.
  Qed.

End Identical.

(** * 2. Lindeberg's condition for i.i.d. summands *)

(** [(y / c)² 1[|y / c| > ε]], the Lindeberg integrand at [y / c]. *)
Definition scaled_tail `{ExcludedMiddle} (c eps y : R) : R
  := y / c * (y / c) * rind (abs_exceeds idmap eps) (y / c).

Section Iid.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hl : IdenticalLaws P f)
    `{!IsIntegrable (pmeasure P) (fun x => f 0%nat x * f 0%nat x)}.

  #[local] Instance measurable_scaled_tail (c eps : R) : IsMeasurableMap (scaled_tail c eps).
  Proof.
    unfold scaled_tail.
    pose proof (measurable_rind (abs_exceeds idmap eps) (measurable_real_gt (fun y => Rabs y) eps)).
    exact _.
  Qed.

  (** The Lindeberg sum of [f k / √(n + 1)], [k ≤ n], tends to [0]. *)
  Theorem lindeberg_iid (eps : R) (he : 0 < eps)
    : Un_cv (fun n => lindeberg_sum P (fun k x => f k x / sqrt (INR (S n))) (S n) eps) 0.
  Proof.
    (* The [n + 1] terms are equal, each [E (scaled_tail (f 0))]. *)
    assert (e : forall n, lindeberg_sum P (fun k x => f k x / sqrt (INR (S n))) (S n) eps
                = expectation P (fun x => INR (S n) * scaled_tail (sqrt (INR (S n))) eps (f 0%nat x))).
    { intro n. unfold lindeberg_sum.
      transitivity (sum_range (fun _ => expectation P
                                         (fun x => scaled_tail (sqrt (INR (S n))) eps (f 0%nat x)))
                      (S n)).
      { apply (ap (fun g => sum_range g (S n))). apply path_forall. intro k.
        exact (expectation_identical P f hm hl (scaled_tail (sqrt (INR (S n))) eps) _ k). }
      pose proof (hm 0%nat).
      rewrite sum_range_const, <- INR_of_nat, expectation_scal. 1: reflexivity. all: exact _. }
    (* [(n + 1) (y / √(n + 1))² = y²]. *)
    assert (ep : forall n y, INR (S n) * scaled_tail (sqrt (INR (S n))) eps y
                 = y * y * rind (abs_exceeds idmap eps) (y / sqrt (INR (S n)))).
    { intros n y. unfold scaled_tail.
      pose proof (INR_S_pos n) as mp.
      pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ mp)) as ss. pose proof (sqrt_lt_pos _ mp) as sp.
      set (s := sqrt (INR (S n))) in *. set (m := INR (S n)) in *. rewrite <- ss.
      pose proof (Rinv_l s (Rlt_neq _ sp)) as si.
      transitivity (y * y * (s * / s) * (s * / s) * rind (abs_exceeds idmap eps) (y / s)).
      1: ring_paths. rewrite si. ring_paths. }
    assert (q : (fun n => lindeberg_sum P (fun k x => f k x / sqrt (INR (S n))) (S n) eps)
                = fun n => integral (pmeasure P) (fun x => f 0%nat x * f 0%nat x
                             * rind (abs_exceeds idmap eps) (f 0%nat x / sqrt (INR (S n))))).
    { apply path_forall. intro n. rewrite e. unfold expectation.
      apply ap. apply path_forall. intro x. exact (ep n _). }
    rewrite q. clear q e ep.
    (* Dominated convergence under [(f 0)²]. *)
    refine (transport (Un_cv _) (expectation_const P 0) _).
    pose proof (hm 0%nat).
    refine (dominated_convergence (pmeasure P) _ _ (fun _ => 0) _ (fun x => f 0%nat x * f 0%nat x) _).
    1: { intro n.
         pose proof (measurable_rind (abs_exceeds idmap eps)
                       (measurable_real_gt (fun y => Rabs y) eps)).
         exact _. }
    2: { intros n x. refine (Rle_trans _ _ _ (abs_mult_rind_le _ _ _) _).
         rewrite (Rabs_pos_eq _ (Rle_0_sqr _)). exact (Rle_refl _). }
    (* The indicator vanishes once [y² ≤ ε² (n + 1)]. *)
    intros x d hd. set (y := f 0%nat x).
    pose proof (archimedes (y * y * / (eps * eps))) as w. strip_truncations. destruct w as [N hN].
    apply tr. exists N. intros n hn.
    pose proof (INR_S_pos n) as mp. pose proof (sqrt_lt_pos _ mp) as sp.
    set (m := INR (S n)) in *. set (s := sqrt m) in *.
    assert (ee : 0 < eps * eps) by exact (Rmult_lt_0_compat _ _ he he).
    assert (h1 : y * y ≤ eps * eps * m).
    { pose proof (INR_le N (S n) (leq_trans hn (leq_succ_r (leq_refl n)))) as hNm.
      pose proof (Rmult_lt_compat_l (eps * eps) _ _ ee (Rlt_le_trans _ _ _ hN hNm)) as c.
      assert (r : eps * eps * (y * y * / (eps * eps)) = y * y * ((eps * eps) * / (eps * eps)))
        by ring_paths.
      rewrite r, (Rinv_l _ (Rlt_neq _ ee)) in c. apply Rlt_le_incl.
      rewrite <- (Rmult_1_r (y * y)). exact c. }
    assert (h2 : Rabs y ≤ eps * s).
    { refine (Rle_trans _ _ _ (abs_le_sqrt y _ h1) _).
      rewrite (sqrt_mult_nonneg _ _ (Rlt_le_incl _ _ ee) (Rlt_le_incl _ _ mp)),
        (sqrt_square _ (Rlt_le_incl _ _ he)).
      exact (Rle_refl _). }
    assert (h3 : Rabs (y / s) ≤ eps).
    { rewrite Rabs_mult, (Rabs_pos_eq (/ s) (Rlt_le_incl _ _ (Rinv_pos _ sp))).
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ sp)) h2) _).
      assert (r : eps * s * / s = eps * (s * / s)) by ring_paths.
      rewrite r, (Rinv_l _ (Rlt_neq _ sp)), Rmult_1_r. exact (Rle_refl _). }
    assert (na : ~ abs_exceeds idmap eps (y / s)) by (intro a; exact (Rlt_not_le _ _ a h3)).
    rewrite (rind_out (abs_exceeds idmap eps) (y / s) na).
    unfold Rdist. assert (z : y * y * 0 - 0 = 0) by ring_paths. rewrite z, Rabs_R0. exact hd.
  Qed.

End Iid.

(** * 3. Examples *)

(** The Lindeberg integrand vanishes at [0]. *)
Example scaled_tail_zero `{ExcludedMiddle} (c eps : R) : scaled_tail c eps 0 = 0.
Proof. unfold scaled_tail. ring_paths. Qed.

(** It is [(y / c)²] on the tail [|y / c| > ε]. *)
Example scaled_tail_in `{ExcludedMiddle} (c eps y : R) (h : eps < Rabs (y / c))
  : scaled_tail c eps y = y / c * (y / c).
Proof. unfold scaled_tail. rewrite (rind_in (abs_exceeds idmap eps) (y / c) h). ring_paths. Qed.
