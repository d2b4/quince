(** The Lindeberg–Lévy central limit theorem. Lindeberg's theorem,
    Lindeberg's [lindeberg_clt], read in law through CentralLimitWeak's
    [weak_conv_of_smooth]: the row sums of a triangular array under
    Lindeberg's condition converge weakly to the standard normal law
    ([lindeberg_clt_weak]). For independent, identically distributed
    [f k] with mean [0] and [E (f 0)² = σ² > 0], the array
    [f k / σ / √(n + 1)] satisfies the condition by LindebergIid's
    [lindeberg_iid], so [Σ_{k ≤ n} f k / (σ √(n + 1))] converges in law
    to the standard normal ([lindeberg_levy]). Unlike CentralLimitWeak's
    [central_limit_weak], no third moment is assumed.

    [lindeberg_clt] accepts the measurability of the array only at the
    universes of its hypotheses: a proof built by [measurable_real_mult]
    from the ambient σ-algebra is refused, one composed with the given
    [hm k] by [measurable_compose] is accepted.

    Original over Lindeberg and CentralLimitWeak; step 1 of the route in
    the repository's hints for section 22, "Maximum likelihood (b)".

    Contents:
    1. The central limit theorem in law

    Layer: Probability.
    Dependencies: ProbabilityMeasure, RandomVariable,
    LebesgueExpectation, WeakConvergence, Independence,
    IndependentSample, MarkovIntegral, Density, NormalDensity,
    DensityMeasure, SteinSolution, SteinRow, LindebergBound, Lindeberg,
    CentralLimitWeak, LindebergIid; Measure SigmaAlgebra,
    MeasurableMap, Borel, MeasurableReal, Integrable; Analysis
    Sequences, Continuity, Derivatives, Sqrt; Reals Axioms, Derived,
    Ring, Order, Inequalities; Hierarchy Operations,
    Notations, Orders, RangeSum, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Sequences Continuity Derivatives Sqrt.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  WeakConvergence Independence IndependentSample MarkovIntegral Density NormalDensity
  DensityMeasure SteinSolution SteinRow LindebergBound Lindeberg CentralLimitWeak LindebergIid.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The central limit theorem in law *)

Section InLaw.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  #[local] Existing Instance measurable_std_normal_density.

  (** Lindeberg's theorem in law: the row sums of a triangular array
      under Lindeberg's condition converge weakly to the standard
      normal law. *)
  Theorem lindeberg_clt_weak (F : nat -> nat -> X -> R) (len : nat -> nat)
    (hm : forall m k, IsMeasurableMap (F m k))
    (hr : forall m, IsMeasurableMap (row_sum (F m) (len m)))
    (hi : forall m, IndependentRVSeq P (F m))
    (hint1 : forall m k, IsIntegrable (pmeasure P) (F m k))
    (hint2 : forall m k, IsIntegrable (pmeasure P) (fun x => F m k x * F m k x))
    (hmean : forall m k, expectation P (F m k) = 0)
    (hvar : forall m, sum_range (fun k => expectation P (fun x => F m k x * F m k x)) (len m) = 1)
    (hL : forall eps, 0 < eps -> Un_cv (fun m => lindeberg_sum P (F m) (len m) eps) 0)
    : weak_conv (fun m => law P (row_sum (F m) (len m))) (dprob (normal_density 0 1 Rlt_0_1)).
  Proof.
    refine (weak_conv_of_smooth _ _ _). intros h h' hd Hb Hd hb hb1.
    pose proof (fun x => derivable_continuous_pt _ x _ (hd x)) as hc.
    destruct (normal_expectation_exists h hc Hb hb) as [c hN].
    pose proof (measurable_continuous_R h hc).
    rewrite (expectation_density _ h (gi := integrable_bounded _ h Hb hb) c hN).
    assert (e : (fun m => expectation (law P (row_sum (F m) (len m))) h)
                = (fun m => expectation P (fun x => h (row_sum (F m) (len m) x)))).
    { apply path_forall. intro m. exact (expectation_law P _ h). }
    rewrite e.
    exact (lindeberg_clt P F len hm hi hint1 hint2 hmean hvar hL h h' hd Hb Hd hb hb1 c hN).
  Qed.

End InLaw.

(** [x ↦ g x / a / b] is measurable. *)
Lemma measurable_div_div `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (g : X -> R) `{!IsMeasurableMap g} (a b : R)
  : IsMeasurableMap (fun x => g x / a / b).
Proof.
  pose proof (measurable_real_mult g (fun _ => / a)).
  exact (measurable_real_mult (fun x => g x / a) (fun _ => / b)).
Qed.

Section Levy.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** The Lindeberg–Lévy theorem: for i.i.d. [f k] with mean [0] and
      variance [σ² > 0], [Σ_{k ≤ n} f k / (σ √(n + 1))] converges in law
      to the standard normal. *)
  Theorem lindeberg_levy (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f) (hl : IdenticalLaws P f)
    `{!IsIntegrable (pmeasure P) (fun x => f 0%nat x * f 0%nat x)}
    (sigma : R) (hs : 0 < sigma) (hmean : expectation P (f 0%nat) = 0)
    (hvar : expectation P (fun x => f 0%nat x * f 0%nat x) = sigma * sigma)
    : weak_conv (fun n => law P (fun x => sum_range (fun k => f k x) (S n) / (sigma * sqrt (INR (S n)))))
        (dprob (normal_density 0 1 Rlt_0_1)).
  Proof.
    pose proof (hm 0%nat). pose proof (integrable_of_square P (f 0%nat)) as i1.
    (* The array [F n k = f k / σ / √(n + 1) = c n f k]. *)
    pose (F := fun n k x => f k x / sigma / sqrt (INR (S n))).
    pose (c := fun n => / sigma * / sqrt (INR (S n))).
    assert (eF : forall n k, F n k = fun x => c n * f k x)
      by (intros n k; apply path_forall; intro x; unfold F, c; ring_paths).
    assert (er : (fun n => law P (fun x => sum_range (fun k => f k x) (S n)
                                            / (sigma * sqrt (INR (S n)))))
                 = fun n => law P (row_sum (F n) (S n))).
    { apply path_forall. intro n. apply ap. apply path_forall. intro x. unfold row_sum.
      (* [/ (σ s) = / σ / s]. *)
      pose proof (sqrt_lt_pos _ (INR_S_pos n)) as sp. set (r := sqrt (INR (S n))) in *.
      assert (iv : / (sigma * r) = / sigma * / r).
      { transitivity (/ (sigma * r) * ((sigma * / sigma) * (r * / r))).
        - rewrite (Rinv_l _ (Rlt_neq _ hs)), (Rinv_l _ (Rlt_neq _ sp)). ring_paths.
        - transitivity ((sigma * r) * / (sigma * r) * / sigma * / r). 1: ring_paths.
          rewrite (Rinv_l _ (Rlt_neq _ (Rmult_lt_0_compat _ _ hs sp))). ring_paths. }
      rewrite iv.
      rewrite sum_range_mult_r. apply (ap (fun g => sum_range g (S n))). apply path_forall.
      intro k. unfold F, r. cbv beta. ring_paths. }
    rewrite er. clear er.
    (* Measurability through [f k], whose instance [lindeberg_clt] accepts. *)
    assert (mg : forall n, IsMeasurableMap (fun y : R => y / sigma / sqrt (INR (S n))))
      by (intro n; exact (measurable_div_div (fun y => y) sigma (sqrt (INR (S n))))).
    refine (lindeberg_clt_weak P F (fun n => S n) _ _ _ _ _ _ _ _).
    1, 2: exact _.
    - intros n k. exact (measurable_compose (f k) (fun y => y / sigma / sqrt (INR (S n)))
                           (IsMeasurableMap0 := hm k) (IsMeasurableMap1 := mg n)).
    - intro n. exact (measurable_sum_range (F n)
                        (fun k => measurable_compose (f k) (fun y => y / sigma / sqrt (INR (S n)))
                                    (IsMeasurableMap0 := hm k) (IsMeasurableMap1 := mg n)) (S n)).
    - intro n.
      exact (independent_seq_compose P f hi (fun k y => y / sigma / sqrt (INR (S n))) (fun k => mg n)).
    - intros n k. pose proof (integrable_identical P f hm hl idmap k).
      rewrite eF. exact (integrable_scal (pmeasure P) (c n) (f k)).
    - intros n k. pose proof (integrable_identical P f hm hl (fun y => y * y) k).
      assert (e : (fun x => F n k x * F n k x) = fun x => c n * c n * (f k x * f k x))
        by (apply path_forall; intro x; rewrite eF; ring_paths).
      rewrite e. exact (integrable_scal (pmeasure P) (c n * c n) _).
    - intros n k. rewrite eF, (expectation_scal P (c n) (f k) (IsMeasurableMap0 := hm k)).
      rewrite (expectation_identical P f hm hl idmap _ k), hmean. ring_paths.
    - intro n.
      assert (e : forall k, expectation P (fun x => F n k x * F n k x)
                            = c n * c n * (sigma * sigma)).
      { intro k. pose proof (hm k).
        assert (e : (fun x => F n k x * F n k x) = fun x => c n * c n * (f k x * f k x))
          by (apply path_forall; intro x; rewrite eF; ring_paths).
        rewrite e, (expectation_scal P (c n * c n) (fun x => f k x * f k x)), (expectation_identical P f hm hl (fun y => y * y) _ k), hvar.
        reflexivity. }
      rewrite (ap (fun g => sum_range g (S n)) (path_forall _ _ e)), sum_range_const,
        <- INR_of_nat.
      unfold c. pose proof (INR_S_pos n) as mp.
      pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ mp)) as ss. pose proof (sqrt_lt_pos _ mp) as sp.
      set (s := sqrt (INR (S n))) in *. rewrite <- ss.
      transitivity ((sigma * / sigma) * (sigma * / sigma) * (s * / s) * (s * / s)).
      1: ring_paths.
      rewrite (Rinv_l _ (Rlt_neq _ hs)), (Rinv_l _ (Rlt_neq _ sp)). ring_paths.
    - (* [f k / σ] is i.i.d. with a finite second moment. *)
      intros eps he.
      pose proof (measurable_real_mult (fun y : R => y) (fun _ => / sigma)) as ms.
      assert (hlg : IdenticalLaws P (fun k x => f k x / sigma))
        by (intros k V mV; exact (hl k _ (ms V mV))).
      assert (e : (fun x => f 0%nat x / sigma * (f 0%nat x / sigma))
                  = fun x => / sigma * / sigma * (f 0%nat x * f 0%nat x))
        by (apply path_forall; intro x; ring_paths).
      pose proof (integrable_scal (pmeasure P) (/ sigma * / sigma) (fun x => f 0%nat x * f 0%nat x))
        as ig.
      rewrite <- e in ig.
      exact (lindeberg_iid P (fun k x => f k x / sigma)
               (fun k => measurable_compose (f k) (fun y => y / sigma)
                           (IsMeasurableMap0 := hm k) (IsMeasurableMap1 := ms)) hlg eps he).
  Qed.

End Levy.
