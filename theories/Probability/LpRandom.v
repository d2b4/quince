(** [Lᵖ] random variables. On a probability space the [Lᵖ] spaces are
    nested: a random variable in [Lᵖ] is in [Lʳ] for every [0 < r ≤ p],
    since [|f|ʳ ≤ 1 + |f|ᵖ], and its norms increase with the exponent,
    [‖f‖ᵣ ≤ ‖f‖ₚ], by Hölder's inequality for [|f|ʳ] and the constant [1]
    at the exponents [p / r] and [p / (p - r)]. So for [1 ≤ p] an [Lᵖ]
    random variable is integrable, with [E |f| ≤ ‖f‖ₚ]. A constant [c]
    has norm [|c|] for every positive exponent.

    The inclusion is re-proved from FormalML ProbTheory/RandomVariableLpR
    ([IsLp_down_le], [IsLp_Finite]; the module names no author; IBM's
    FormalML project).
    Changes: the bound [1 + |f|ᵖ] in place of upstream's maximum; the
    smaller exponent [r] positive, where [IsLp_down_le] allows [0]; over
    Quince's probability measures and section 13's integral in place of
    FormalML's expectation. The monotonicity of the norms is original,
    from Hölder's inequality (Measure/Holder); FormalML does not state
    it.

    Contents:
    1. The inclusion
    2. The norms increase with the exponent

    Layer: Probability.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LpIntegrable Holder.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Lemma power_le_one_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    (y r p : R) (hr : 0 ≤ r) (hrp : r ≤ p)
  : power (Rabs y) r ≤ 1 + power (Rabs y) p.
Proof.
  pose proof (power_nonneg (Rabs y) p). pose proof (power_nonneg (Rabs y) r).
  destruct (Rle_lt_dec (Rabs y) 1) as [l | l].
  - pose proof (power_le_one _ r hr l). linarith.
  - pose proof (power_le_exp (Rabs y) r p (Rlt_le_incl _ _ l) hrp). linarith.
Qed.

Section LpRandom.

  (** * 1. The inclusion *)

  Theorem islp_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (r p : R) (hr : 0 < r) (hrp : r ≤ p) (f : X -> R)
    `{!IsLp (pmeasure P) p f}
    : IsLp (pmeasure P) r f.
  Proof.
    split; [exact _ |].
    pose proof (measurable_power r hr f).
    refine (integrable_dominated (pmeasure P) _ (fun x => 1 + power (Rabs (f x)) p) _).
    intros x. pose proof (power_nonneg (Rabs (f x)) p). pose proof Rlt_0_1.
    rewrite (Rabs_pos_eq (power _ r) (power_nonneg _ _)), (Rabs_pos_eq (1 + _)) by linarith.
    exact (power_le_one_plus (f x) r p (Rlt_le_incl _ _ hr) hrp).
  Qed.

  Corollary integrable_of_islp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (p : R) (hp : 1 ≤ p) (f : X -> R) `{!IsLp (pmeasure P) p f}
    : IsIntegrable (pmeasure P) f.
  Proof.
    pose proof (islp_le P 1 p Rlt_0_1 hp f). exact (integrable_of_islp_one (pmeasure P) f).
  Qed.

  (** * 2. The norms increase with the exponent *)

  Lemma lp_norm_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (p : R) (hp : 0 < p) (c : R) : lp_norm (pmeasure P) p (fun _ => c) = Rabs c.
  Proof.
    unfold lp_norm, lp_integral.
    change (integral (pmeasure P) (fun _ => power (Rabs c) p))
      with (expectation P (fun _ : X => power (Rabs c) p)).
    rewrite (expectation_const P). exact (power_inv_cancel _ p (Rabs_pos c) hp).
  Qed.

  Example lp_norm_one_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (c : R) : lp_norm (pmeasure P) 1 (fun _ => c) = Rabs c.
  Proof. exact (lp_norm_const P 1 Rlt_0_1 c). Qed.

  Theorem lp_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (r p : R) (hr : 0 < r) (hrp : r ≤ p) (f : X -> R)
    `{!IsLp (pmeasure P) p f}
    : lp_norm (pmeasure P) r f ≤ lp_norm (pmeasure P) p f.
  Proof.
    assert (hp : 0 < p) by linarith.
    destruct (Rle_lt_dec p r) as [l | l].
    { assert (e : r = p) by exact (Rle_antisym _ _ hrp l). destruct e. exact (Rle_refl _). }
    assert (hpr0 : 0 < p - r) by linarith.
    pose (F := fun x => power (Rabs (f x)) r).
    pose proof (Rdiv_pos p r hp hr) as hpr.
    pose proof (Rdiv_pos p (p - r) hp hpr0) as hq.
    assert (hpq : / (p / r) + / (p / (p - r)) = 1) by cfield_lra.
    assert (eF : forall x, power (Rabs (f x)) p = power (Rabs (F x)) (p / r)).
    { intros x. unfold F. rewrite (Rabs_pos_eq _ (power_nonneg _ _)), power_mult.
      refine (ap (power (Rabs (f x))) _). cfield_lra. }
    assert (hF : IsLp (pmeasure P) (p / r) F).
    { split; [exact (measurable_power r hr f) |].
      exact (integrable_ext (pmeasure P) (fun x => power (Rabs (f x)) p) _ eF). }
    assert (hG : IsLp (pmeasure P) (p / (p - r)) (fun _ : X => 1)).
    { split; [exact _ |]. refine (integrable_ext (pmeasure P) (fun _ => 1) _ _). intros x.
      rewrite Rabs_R1. exact (power_base_one _)^. }
    pose proof (holder (pmeasure P) (p / r) (p / (p - r)) hpr hq hpq F (fun _ => 1)) as Hh.
    assert (e1 : integral (pmeasure P) (fun x => Rabs (F x * 1)) = lp_integral (pmeasure P) r f).
    { unfold lp_integral. refine (ap (integral (pmeasure P)) (path_forall _ _ _)). intros x.
      assert (q : F x * 1 = F x) by cring_paths. rewrite q.
      exact (Rabs_pos_eq _ (power_nonneg _ _)). }
    assert (e2 : lp_norm (pmeasure P) (p / (p - r)) (fun _ : X => 1) = 1).
    { rewrite (lp_norm_const P _ hq 1). exact Rabs_R1. }
    assert (e3 : lp_norm (pmeasure P) (p / r) F
                 = power (lp_integral (pmeasure P) p f) (/ (p / r))).
    { unfold lp_norm, lp_integral.
      refine (ap (fun I => power I (/ (p / r))) (ap (integral (pmeasure P)) _)).
      exact (path_forall _ _ eF)^. }
    rewrite e1, e2, e3 in Hh.
    assert (q : power (lp_integral (pmeasure P) p f) (/ (p / r)) * 1
                = power (lp_integral (pmeasure P) p f) (/ (p / r))) by cring_paths.
    rewrite q in Hh.
    pose proof (Rinv_pos r hr) as hr'.
    pose proof (power_le_base _ _ (/ r) (Rlt_le_incl _ _ hr') Hh) as K.
    rewrite power_mult in K.
    assert (q' : / (p / r) * / r = / p) by cfield_lra.
    rewrite q' in K. exact K.
  Qed.

  Corollary expectation_abs_le_lp_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (p : R) (hp : 1 ≤ p) (f : X -> R)
    `{!IsLp (pmeasure P) p f}
    : expectation P (fun x => Rabs (f x)) ≤ lp_norm (pmeasure P) p f.
  Proof.
    refine (Rle_rewrite_l (lp_norm_one (pmeasure P) f) _).
    exact (lp_norm_le P 1 p Rlt_0_1 hp f).
  Qed.

End LpRandom.
