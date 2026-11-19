(** The mean of the noncentral χ² law: for [Z] an independent sequence
    of standard normals, [E Σ_{j<r} (Zⱼ + mⱼ)² = r + |m|²]
    ([nc_chi2_mean_sum]), and every random variable on the same space
    with the law [χ²_r(|m|²)] has that mean ([nc_chi2_mean]).

    Under the standard normal law [E Z = 0] and [E Z² = 1], from
    NormalDensity's mean and variance and DensityMeasure's
    [expectation_density]; so [E (Zⱼ + c)² = 1 + c²], and the means add
    over [j] ([expectation_sum_fin]). Two random variables with one law
    on Borel sets have one expectation, and the second is integrable
    when the first is ([expectation_same_law]), by MeasureAgree's
    [integral_agree] on the laws.

    Original, following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Table A.3, p. 841, for the mean [ν + λ] of the
    noncentral χ² law. This is the first step of (d3e3) in the route of
    docs/hints/22-statistics.md.

    Contents:
    1. Moments of the standard normal law
    2. Sums of expectations, and one law, one mean
    3. The mean

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Monoid Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableConst Integrable
  IntegralLinear MeasureAgree ExtendedReal ExtendedSeries.
From Quince.Probability Require Import NormalTrig ProbabilityMeasure RandomVariable Independence
  Density NormalDensity DensityMeasure LebesgueExpectation WeakConvergence FiniteLebesgue.
From Quince.Statistics Require Import CharFnNormal NoncentralChiSquared.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** The sum of [r] ones is [r]. *)
Lemma sum_fin_one `{ua : Univalence} (r : nat) : sum_fin r (fun _ => 1) = INR r.
Proof.
  induction r as [| r IH].
  - rewrite INR_of_nat. reflexivity.
  - cbn [sum_fin]. rewrite IH, !INR_of_nat. cbn. cring_paths.
Qed.

Example sum_fin_one_two `{ua : Univalence} : sum_fin 2 (fun _ => 1) = INR 2 := sum_fin_one 2.

(** * 1. Moments of the standard normal law *)

Section Moments.

  Context `{HasTrChoice 0 nat}.

  #[local] Instance measurable_std_normal_density_mean `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (dens (normal_density 0 1 Rlt_0_1))
    := measurable_continuous_R _ (continuity_normal 0 1 Rlt_0_1).

  Local Notation N := (dprob (normal_density 0 1 Rlt_0_1)).

  Lemma integrable_normal_id `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable (pmeasure N) (fun x => x).
  Proof.
    pose proof (integrable_normal_mult (fun _ => 1)
                  (fun _ => transport (fun r => r ≤ 1) Rabs_R1^ (Rle_refl 1))) as h.
    assert (e : (fun x : R => x * 1) = idmap) by (apply path_forall; intro x; cring_paths).
    rewrite e in h. exact h.
  Qed.

  Lemma normal_expectation_id `{lem : ExcludedMiddle} `{ua : Univalence}
      : expectation N (fun x => x) = 0.
  Proof.
    exact (expectation_density _ idmap (gi := integrable_normal_id) 0 (normal_mean 0 1 Rlt_0_1)).
  Qed.

  Lemma normal_expectation_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      : expectation N (fun x => x * x) = 1.
  Proof.
    pose proof (snd (normal_variance 0 1 Rlt_0_1)) as v.
    assert (e : (fun x : R => (x + - 0) * (x + - 0)) = (fun x => x * x)).
    { apply path_forall. intro x. cring_paths. }
    rewrite e in v.
    refine (expectation_density _ (fun x => x * x) (gi := integrable_normal_sq) _ v @ _).
    cring_paths.
  Qed.

  Lemma integrable_normal_shift_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) : IsIntegrable (pmeasure N) (fun x => (x + c) * (x + c)).
  Proof.
    assert (e : (fun x : R => (x + c) * (x + c)) = (fun x => x * x + ((c + c) * x + c * c))).
    { apply path_forall. intro x. cring_paths. }
    rewrite e. pose proof integrable_normal_sq. pose proof integrable_normal_id.
    pose proof (integrable_bounded N (fun _ => c * c) (Rabs (c * c)) (fun _ => Rle_refl _)).
    exact (integrable_plus _ (fun x => x * x) (fun x => (c + c) * x + c * c)
             (IsIntegrable1 := integrable_plus _ (fun x => (c + c) * idmap x) _
                                 (IsIntegrable0 := integrable_scal _ (c + c) idmap))).
  Qed.

  Lemma normal_expectation_shift_sq `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
    : expectation N (fun x => (x + c) * (x + c)) = 1 + c * c.
  Proof.
    assert (e : (fun x : R => (x + c) * (x + c)) = (fun x => x * x + ((c + c) * idmap x + c * c))).
    { apply path_forall. intro x. cring_paths. }
    rewrite e. pose proof integrable_normal_sq. pose proof integrable_normal_id.
    pose proof (integrable_bounded N (fun _ => c * c) (Rabs (c * c)) (fun _ => Rle_refl _)).
    pose proof (integrable_scal (pmeasure N) (c + c) idmap).
    rewrite (expectation_plus N (fun x => x * x) (fun x => (c + c) * idmap x + c * c)).
    rewrite (expectation_plus N (fun x => (c + c) * idmap x) (fun _ => c * c)).
    rewrite (expectation_scal N (c + c) idmap), expectation_const, normal_expectation_id,
      normal_expectation_sq.
    - cring_paths.
    - exact _.
  Qed.

End Moments.

(** * 2. Sums of expectations, and one law, one mean *)

Section Sums.

  Lemma expectation_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (n : nat) (h : Fin n -> X -> R)
    (hi : forall j, IsIntegrable (pmeasure P) (h j))
    : expectation P (fun x => sum_fin n (fun j => h j x))
      = sum_fin n (fun j => expectation P (h j)).
  Proof.
    induction n as [| n IH].
    - exact (expectation_const P 0).
    - cbn [sum_fin].
      pose proof (integrable_sum_fin (pmeasure P) n (fun j => h (inl j)) (fun j => hi (inl j))).
      pose proof (hi (inr tt)).
      rewrite (expectation_plus P (fun x => sum_fin n (fun j => h (inl j) x))
                 (fun x => h (inr tt) x)).
      rewrite (IH (fun j => h (inl j)) (fun j => hi (inl j))). reflexivity.
  Qed.

  (** Two random variables with one law on Borel sets have one mean. *)

  Lemma expectation_same_law `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    (e : forall E, is_measurable E -> pmeasure P (preimage f E) = pmeasure P (preimage g E))
    : ((IsIntegrable (pmeasure P) g -> IsIntegrable (pmeasure P) f)
       * (expectation P f = expectation P g))%type.
  Proof.
    assert (agree : forall U, is_measurable U -> pmeasure (law P g) U = pmeasure (law P f) U).
    { intros U mU. exact (e U mU)^. }
    split.
    - intros ig.
      pose proof (integrable_law P g idmap (IsIntegrable0 := ig)) as l.
      pose proof (integrable_agree _ _ agree idmap (IsIntegrable0 := l)) as l'.
      exact (integrable_of_law P f idmap (IsIntegrable0 := l')).
    - rewrite (expectation_by_law P f), (expectation_by_law P g). unfold expectation.
      exact (integral_agree _ _ agree idmap)^.
  Qed.

End Sums.

(** * 3. The mean *)

Section Mean.

  Lemma integrable_shift_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k))
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1)) (k : nat) (c : R)
    : IsIntegrable (pmeasure P) (fun x => (Z k x + c) * (Z k x + c)).
  Proof.
    pose proof (hm k).
    pose proof (integrable_normal_shift_sq c) as l. rewrite <- (hZ k) in l.
    exact (integrable_of_law P (Z k) (fun y => (y + c) * (y + c)) (IsIntegrable0 := l)).
  Qed.

  Lemma expectation_shift_sq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k))
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1)) (k : nat) (c : R)
    : expectation P (fun x => (Z k x + c) * (Z k x + c)) = 1 + c * c.
  Proof.
    pose proof (hm k).
    assert (mg : IsMeasurableMap (fun y : R => (y + c) * (y + c))).
    { pose proof (measurable_const_map (X := R) c).
      pose proof (measurable_real_plus idmap (fun _ => c)).
      exact (measurable_real_mult (fun y => idmap y + c) (fun y => idmap y + c)). }
    refine ((expectation_law P (Z k) (fun y => (y + c) * (y + c)))^ @ _).
    rewrite (hZ k). exact (normal_expectation_shift_sq c).
  Qed.

  Theorem nc_chi2_mean_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k))
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1)) (r : nat) (m : Fin r -> R)
    : expectation P (fun x => sum_fin r (fun j => (Z (fin_to_nat j) x + m j)
                                                 * (Z (fin_to_nat j) x + m j)))
      = INR r + dot m m.
  Proof.
    rewrite (expectation_sum_fin P r
               (fun j x => (Z (fin_to_nat j) x + m j) * (Z (fin_to_nat j) x + m j))
               (fun j => (integrable_shift_sq P Z hm hZ) _ _)).
    rewrite (sum_fin_ext r _ _ (fun j => (expectation_shift_sq P Z hm hZ) (fin_to_nat j) (m j))).
    rewrite sum_fin_plus, sum_fin_one. reflexivity.
  Qed.

  (** The mean of [χ²_r(λ)] is [r + λ] (Gentle, Table A.3). *)
  Theorem nc_chi2_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      (r : nat) (m : Fin r -> R) (W : X -> R) `{!IsMeasurableMap W}
    (hW : forall E, is_measurable E -> pmeasure P (preimage W E) = nc_chi2 r m E)
    : prod (IsIntegrable (pmeasure P) W) (expectation P W = INR r + dot m m).
  Proof.
    set (S := fun x => sum_fin r (fun j => (Z (fin_to_nat j) x + m j) * (Z (fin_to_nat j) x + m j))).
    assert (mS : IsMeasurableMap S).
    { apply measurable_sum_fin_real. intros j.
      pose proof (hm (fin_to_nat j)). pose proof (measurable_const_map (X := X) (m j)).
      pose proof (measurable_real_plus (Z (fin_to_nat j)) (fun _ => m j)).
      exact (measurable_real_mult (fun x => Z (fin_to_nat j) x + m j)
               (fun x => Z (fin_to_nat j) x + m j)). }
    destruct (expectation_same_law P W S
                (fun E mE => hW E mE @ (nc_chi2_law P Z hm hi hZ r m E mE)^)) as [iW eW].
    split.
    - exact (iW (integrable_sum_fin (pmeasure P) r _ (fun j => (integrable_shift_sq P Z hm hZ) _ _))).
    - exact (eW @ (nc_chi2_mean_sum P Z hm hZ) r m).
  Qed.

End Mean.
