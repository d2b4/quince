(** Tsitsiklis's theorems 1 and 3 together. Iterates over [Fin n] with
    [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + wₜ(i))], almost surely
    [0 ≤ β ≤ α ≤ 1] and [Σ αₜ(i)] divergent, [Σ βₜ(i)²] bounded almost
    surely, noise of conditional expectation zero and conditional second
    moment at most [A + B Mₜ²] with [Mₜ] the running maximum of the norms,
    and a drift [|Fₜ(i)| ≤ ρ ‖xₜ‖] with [0 ≤ ρ < 1], converge to 0 almost
    surely: theorem 1 ([MDP/TsitsiklisBeta]) bounds them, and with that
    bound the moment bound is adapted and bounded
    ([MDP/TsitsiklisMomentBound]), so theorem 3 for any factor
    ([MDP/TsitsiklisTheorem3Any]) applies. So also
    [x_{t+1} = xₜ + αₜ (Fₜ - xₜ + wₜ)] with [|Fₜ(i) - x*(i)| ≤ ρ ‖xₜ - x*‖]
    tends to [x*], the drift then below [ρ ‖xₜ‖ + (1 + ρ) ‖x*‖].

    Re-proved from FormalML QLearn/Tsitsiklis ([Tsitsiklis_1_3_max_abs],
    [Tsitsiklis_1_3_max_abs_Jaakkola_alpha_beta], [Tsitsiklis_1_3],
    [Tsitsiklis_1_3_Jaakkola_alpha_beta], [Tsitsiklis_1_3_orig]; lines
    8263-8535, 8765-8827 and 9150-9205 read; the module names no author;
    IBM's FormalML project).
    Changes: coordinates [Fin n]; the drift any sequence measurable over
    the next step rather than a map of [xₜ], so upstream's [_orig] is an
    instance; [0 ≤ A, B] in place of [0 < A, B]; the square of the running
    maximum of the norms rather than the maximum of their squares.
    Against Theorem 3 of the paper (Tsitsiklis, Machine Learning 16,
    1994, p. 189; Assumptions 2, 3 and 5, pp. 188-189),
    whose proof bounds the iterates by Theorem 1 as here: no outdated
    components, [τʲᵢ(t) = t]; the unit weights, the maximum norm, for
    the vector [v]; a step [βₜ(i) ≤ αₜ(i)] on drift and noise, [βₜ = αₜ]
    being its recursion; the noise square integrable.

    Contents:
    1. The form with fixed point 0
    2. The form with a fixed point

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis
    (`Tsitsiklis_1_3_max_abs`, `Tsitsiklis_1_3_max_abs_Jaakkola_alpha_beta`,
    `Tsitsiklis_1_3`, `Tsitsiklis_1_3_Jaakkola_alpha_beta`,
    `Tsitsiklis_1_3_orig`, lines 8263-8535, 8765-8827 and 9150-9205 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries AlmostEverywhere LpIntegrable L2Hilbert
  CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm TsitsiklisScale
  TsitsiklisBeta TsitsiklisMomentBound TsitsiklisTheorem3Any.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The form with fixed point 0 *)

Section Combined.

  (** Theorem 1 bounds the iterates. *)
  Lemma combined_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho A B C : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
      (hA : 0 ≤ A) (hB : 0 ≤ B) `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    refine (tsitsiklis_theorem1_beta P F x alpha beta w Fd rho 0 A B hr0 hr1 (Rle_refl 0) hA hB hrec mx0 ma mb mF
              mw ha01 hb0 hba ha hce hv _ C hC).
    refine (ae_mono _ _ _ _ hF). intros z hz t i. pose proof (hz t i). linarith.
  Qed.

  (** Theorems 1 and 3: the iterates tend to 0 almost surely. *)
  Theorem tsitsiklis_1_3 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho A B C : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
      (hA : 0 ≤ A) (hB : 0 ≤ B) `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    exact (tsitsiklis_theorem3_le P F x alpha beta w Fd
             (fun t i z => A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                    * runmax (fun s => vmax_abs n (fun j => x s j z)) t)) C
             ma mb mw (fun i => moment_bound_adapted F x alpha beta w Fd A B hrec mx0 ma mb mF mw)
             ha01 hb0 hba ha hC hce hv (fun i => moment_bound_bounded P x A B hA hB (combined_bounded P F x alpha beta w Fd rho A B C hr0 hr1 hA hB mx0 ma mb mF mw ha01 hb0 hba ha hC hce hv hF hrec))
             (combined_bounded P F x alpha beta w Fd rho A B C hr0 hr1 hA hB mx0 ma mb mF mw ha01 hb0 hba ha hC hce hv hF hrec) hrec rho hr0 hr1 hF).
  Qed.

  Theorem tsitsiklis_1_3_max_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho A B C : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
      (hA : 0 ≤ A) (hB : 0 ≤ B) `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      : ae (pmeasure P) (fun z => Un_cv (fun t => vmax_abs n (fun i => x t i z)) 0).
  Proof.
    refine (ae_mono _ _ _ _ (tsitsiklis_1_3 P F x alpha beta w Fd rho A B C hr0 hr1 hA hB mx0 ma mb mF mw ha01 hb0 hba ha hC hce hv hF hrec)). intros z hz. exact (vmax_abs_cv n (fun t i => x t i z) hz).
  Qed.
End Combined.

(** * 2. The form with a fixed point *)

Section Fixed.

  Local Lemma hrec_ab `{ua : Univalence}
      {X : Type} {n : nat} (x alpha w Fd : nat -> Fin n -> X -> R)
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
      (t : nat) (i : Fin n) (z : X)
    : x (S t) i z = (1 - alpha t i z) * x t i z + alpha t i z * (Fd t i z + w t i z).
  Proof. rewrite hrec. cring_paths. Qed.

  (** The drift is below [ρ ‖xₜ‖ + (1 + ρ) ‖x*‖], so theorem 1 bounds the iterates. *)
  Lemma fixed_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (xs : Fin n -> R) (rho A B C : R) (hr0 : 0 ≤ rho)
      (hr1 : rho < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
      : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    assert (hD : 0 ≤ (1 + rho) * vmax_abs n xs)
      by exact (Rmult_le_pos (1 + rho) _ (ltac:(linarith)) (vmax_abs_nonneg n xs)).
    assert (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
      by exact (ae_mono _ _ _ (fun z h t i => fst (h t i)) ha01).
    assert (hba : ae (pmeasure P) (fun z => forall t i, alpha t i z ≤ alpha t i z))
      by exact (ae_of_all _ _ (fun z t i => Rle_refl _)).
    assert (hF' : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z)
                                    ≤ rho * vmax_abs n (fun j => x t j z) + (1 + rho) * vmax_abs n xs)).
    { refine (ae_mono _ _ _ _ hF). intros z hz t i.
      pose proof (hz t i) as h1.
      pose proof (Rabs_triang (Fd t i z - xs i) (xs i)) as tr.
      assert (e : Fd t i z - xs i + xs i = Fd t i z) by cring_paths. rewrite e in tr.
      pose proof (vmax_abs_ge n xs i).
      pose proof (Rmult_le_compat_l _ _ _ hr0 (vmax_abs_sub_le n (fun j => x t j z) xs)) as h2. cbn beta in h2.
      assert (e2 : rho * (vmax_abs n (fun j => x t j z) + vmax_abs n xs)
                   = rho * vmax_abs n (fun j => x t j z) + rho * vmax_abs n xs) by cring_paths.
      rewrite e2 in h2.
      assert (e3 : (1 + rho) * vmax_abs n xs = vmax_abs n xs + rho * vmax_abs n xs) by cring_paths. rewrite e3.
      linarith. }
    exact (tsitsiklis_theorem1_beta P F x alpha alpha w Fd rho ((1 + rho) * vmax_abs n xs) A B hr0 hr1 hD
              hA hB (hrec_ab x alpha w Fd hrec) mx0 ma ma mF mw ha01 hb0 hba ha hce hv hF' C hC).
  Qed.

  (** Theorems 1 and 3: the iterates tend to [x*] almost surely. *)
  Theorem tsitsiklis_1_3_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (xs : Fin n -> R) (rho A B C : R) (hr0 : 0 ≤ rho)
      (hr1 : rho < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
      : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) (xs i)).
  Proof.
    exact (tsitsiklis_theorem3_fixed_le P F x alpha w Fd C ma mw ha01 ha hC hce (fixed_bounded P F x alpha w Fd xs rho A B C hr0 hr1 hA hB mx0 ma mF mw ha01 ha hC hce hv hF hrec) xs
             (fun t i z => A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                    * runmax (fun s => vmax_abs n (fun j => x s j z)) t))
             (fun i => moment_bound_adapted F x alpha alpha w Fd A B (hrec_ab x alpha w Fd hrec) mx0 ma ma mF mw)
             hv (fun i => moment_bound_bounded P x A B hA hB (fixed_bounded P F x alpha w Fd xs rho A B C hr0 hr1 hA hB mx0 ma mF mw ha01 ha hC hce hv hF hrec)) hrec rho hr0 hr1 hF).
  Qed.

  Theorem tsitsiklis_1_3_fixed_max_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (xs : Fin n -> R) (rho A B C : R) (hr0 : 0 ≤ rho)
      (hr1 : rho < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
    : ae (pmeasure P) (fun z => Un_cv (fun t => vmax_abs n (fun i => x t i z - xs i)) 0).
  Proof.
    exact (tsitsiklis_theorem3_fixed_max_abs P F x alpha w Fd C ma mw ha01 ha hC hce (fixed_bounded P F x alpha w Fd xs rho A B C hr0 hr1 hA hB mx0 ma mF mw ha01 ha hC hce hv hF hrec) xs
             (fun t i z => A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                    * runmax (fun s => vmax_abs n (fun j => x s j z)) t))
             (fun i => moment_bound_adapted F x alpha alpha w Fd A B (hrec_ab x alpha w Fd hrec) mx0 ma ma mF mw)
             hv (fun i => moment_bound_bounded P x A B hA hB (fixed_bounded P F x alpha w Fd xs rho A B C hr0 hr1 hA hB mx0 ma mF mw ha01 ha hC hce hv hF hrec)) hrec rho hr0 hr1 hF).
  Qed.
End Fixed.
