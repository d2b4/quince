(** Tsitsiklis's theorem 3 for any factor [0 ≤ ρ < 1], and in the
    maximum norm. Over [Fin n], coordinatewise convergence to 0 and
    convergence of the maximum norm to 0 agree, the common index for the
    coordinates found by finite choice. A drift below [ρ ‖xₜ‖] is below
    [(1 + ρ)/2 ‖xₜ‖], a factor in [(0, 1)], so [MDP/TsitsiklisTheorem3]
    applies for any [ρ < 1]; [ρ = 0], a drift that vanishes (or equals the
    fixed point), is an instance.

    Re-proved from FormalML QLearn/Tsitsiklis ([Tsitsiklis3_beta_0],
    [Tsitsiklis3_beta_0_Jaakkola_alpha_beta], [Tsitsiklis3_max_abs],
    [Tsitsiklis3_max_abs_Jaakkola_alpha_beta], [Tsitsiklis3],
    [Tsitsiklis3_Jaakkola_alpha_beta]; lines 7464-8262 read; the module
    names no author; IBM's FormalML project).
    Changes: [ρ = 0] by enlarging the factor, not by lemma 1 applied to
    the iterates; coordinates [Fin n]; the hypotheses those of
    [MDP/TsitsiklisTheorem3].
    Against Theorem 3 of the paper (Tsitsiklis, Machine Learning 16,
    1994, p. 189; Assumption 5): no outdated components, [τʲᵢ(t) = t]; the
    unit weights, the maximum norm, for the vector [v]; and the iterates
    bounded as a hypothesis, which the paper derives from its Theorem 1
    (p. 195).

    Contents:
    1. Coordinates and the maximum norm
    2. Any factor below 1
    3. The forms with a fixed point

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (`Tsitsiklis3_beta_0`,
    `Tsitsiklis3_beta_0_Jaakkola_alpha_beta`, `Tsitsiklis3_max_abs`,
    `Tsitsiklis3_max_abs_Jaakkola_alpha_beta`, `Tsitsiklis3`,
    `Tsitsiklis3_Jaakkola_alpha_beta`, lines 7464-8262 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes Counting.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries AlmostEverywhere LpIntegrable L2Hilbert
  CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm TsitsiklisTheorem3.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Coordinates and the maximum norm *)

Lemma vmax_abs_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (v : nat -> Fin n -> R) (h : forall i, Un_cv (fun t => v t i) 0)
  : Un_cv (fun t => vmax_abs n (v t)) 0.
Proof.
  intros eps he.
  assert (he2 : 0 < eps / 2) by exact (ltac:(linarith)).
  pose proof (finite_choice (fun i => {N : nat & forall t, (N <= t)%nat -> Rdist (v t i) 0 < eps / 2})
                (fun i => tt) (fun i => h i (eps / 2) he2)) as g.
  strip_truncations. refine (Trunc_functor (-1) _ (finite_nat_bound (fun i => (g i).1))).
  intros [N hN]. exists N. intros t ht. rewrite Rdist_0_r.
  assert (hm : vmax_abs n (v t) ≤ eps / 2).
  { refine (vmax_abs_le n _ _ (Rlt_le_incl _ _ he2) _). intros i.
    pose proof ((g i).2 t (leq_trans (hN i) ht)) as d. rewrite Rdist_0_r in d. exact (Rlt_le_incl _ _ d). }
  rewrite (Rabs_pos_eq _ (vmax_abs_nonneg n (v t))). exact (ltac:(linarith)).
Qed.

Lemma vmax_abs_cv_coord `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (v : nat -> Fin n -> R) (h : Un_cv (fun t => vmax_abs n (v t)) 0)
  (i : Fin n) : Un_cv (fun t => v t i) 0.
Proof.
  intros eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [N hN]. exists N. intros t ht.
  pose proof (hN t ht) as d. rewrite Rdist_0_r in *.
  rewrite (Rabs_pos_eq _ (vmax_abs_nonneg n (v t))) in d.
  exact (Rle_lt_trans _ _ _ (vmax_abs_ge n (v t) i) d).
Qed.

(** * 2. Any factor below 1 *)

Section AnyFactor.

  (** Theorem 3 for a factor [0 ≤ ρ < 1]. *)
  Theorem tsitsiklis_theorem3_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd Bd : nat -> Fin n -> X -> R) (C : R)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (mB : forall i, IsAdapted F (fun t => Bd t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
      (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      (rho : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    assert (hq0 : 0 < (1 + rho) / 2) by exact (ltac:(linarith)).
    assert (hq1 : (1 + rho) / 2 < 1) by exact (ltac:(linarith)).
    refine (tsitsiklis_theorem3 P F x alpha beta w Fd Bd ((1 + rho) / 2) C hq0 hq1 ma mb mw mB ha01 hb0 hba
              ha hC hce hv hB _ hbd hrec).
    refine (ae_mono _ _ _ _ hF). intros z hz t i. refine (Rle_trans _ _ _ (hz t i) _).
    refine (Rmult_le_compat_r _ _ _ (vmax_abs_nonneg n _) _). exact (ltac:(linarith)).
  Qed.

  (** The maximum norm of the iterates tends to 0. *)
  Theorem tsitsiklis_theorem3_max_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd Bd : nat -> Fin n -> X -> R) (C : R)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (mB : forall i, IsAdapted F (fun t => Bd t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
      (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      (rho : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
    : ae (pmeasure P) (fun z => Un_cv (fun t => vmax_abs n (fun i => x t i z)) 0).
  Proof.
    refine (ae_mono _ _ _ _ (tsitsiklis_theorem3_le P F x alpha beta w Fd Bd C ma mb mw mB ha01 hb0 hba ha hC hce hv hB hbd hrec rho hr0 hr1 hF)). intros z hz.
    exact (vmax_abs_cv n (fun t i => x t i z) hz).
  Qed.

  (** [ρ = 0]: a drift that vanishes almost surely. *)
  Theorem tsitsiklis_theorem3_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd Bd : nat -> Fin n -> X -> R) (C : R)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (mB : forall i, IsAdapted F (fun t => Bd t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
      (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      (hF : ae (pmeasure P) (fun z => forall t i, Fd t i z = 0))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    refine (tsitsiklis_theorem3_le P F x alpha beta w Fd Bd C ma mb mw mB ha01 hb0 hba ha hC hce hv hB hbd hrec 0 (Rle_refl 0) Rlt_0_1 _).
    refine (ae_mono _ _ _ _ hF). intros z hz t i. rewrite (hz t i), (Rabs_pos_eq 0 (Rle_refl 0)).
    assert (e0 : 0 * vmax_abs n (fun j => x t j z) = 0) by cring_paths. rewrite e0. exact (Rle_refl 0).
  Qed.
End AnyFactor.

(** * 3. The forms with a fixed point *)

Section Instances.

  (** [x_{t+1} = xₜ + αₜ (Fₜ - xₜ + wₜ)] with [|Fₜ(i) - x*(i)| ≤ ρ ‖xₜ - x*‖]
      and [0 ≤ ρ < 1] tends to [x*] almost surely. *)
  Theorem tsitsiklis_theorem3_fixed_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (C : R)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (xs : Fin n -> R) (Bd : nat -> Fin n -> X -> R) (mB : forall i, IsAdapted F (fun t => Bd t i))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
      (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
      (rho : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) (xs i)).
  Proof.
    assert (hq0 : 0 < (1 + rho) / 2) by exact (ltac:(linarith)).
    assert (hq1 : (1 + rho) / 2 < 1) by exact (ltac:(linarith)).
    refine (tsitsiklis_theorem3_fixed P F x alpha w Fd ((1 + rho) / 2) C hq0 hq1 ma mw ha01 ha hC hce hbd
              xs Bd mB hv hB _ hrec).
    refine (ae_mono _ _ _ _ hF). intros z hz t i. refine (Rle_trans _ _ _ (hz t i) _).
    refine (Rmult_le_compat_r _ _ _ (vmax_abs_nonneg n _) _). exact (ltac:(linarith)).
  Qed.

  (** The maximum norm of the error tends to 0. *)
  Theorem tsitsiklis_theorem3_fixed_max_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (C : R)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (xs : Fin n -> R) (Bd : nat -> Fin n -> X -> R) (mB : forall i, IsAdapted F (fun t => Bd t i))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
      (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
      (rho : R) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
    : ae (pmeasure P) (fun z => Un_cv (fun t => vmax_abs n (fun i => x t i z - xs i)) 0).
  Proof.
    refine (ae_mono _ _ _ _ (tsitsiklis_theorem3_fixed_le P F x alpha w Fd C ma mw ha01 ha hC hce hbd xs Bd mB hv hB hrec rho hr0 hr1 hF)). intros z hz.
    refine (vmax_abs_cv n (fun t i => x t i z - xs i) _). intros i r hr.
    refine (Trunc_functor (-1) _ (hz i r hr)). intros [N hN]. exists N. intros t ht.
    pose proof (hN t ht) as d. unfold Rdist in *.
    assert (e : x t i z - xs i - 0 = x t i z - xs i) by cring_paths. rewrite e. exact d.
  Qed.

  (** [ρ = 0]: the drift is the fixed point almost surely. *)
  Theorem tsitsiklis_theorem3_fixed_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (C : R)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (xs : Fin n -> R) (Bd : nat -> Fin n -> X -> R) (mB : forall i, IsAdapted F (fun t => Bd t i))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
      (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
      (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
      (hF : ae (pmeasure P) (fun z => forall t i, Fd t i z = xs i))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) (xs i)).
  Proof.
    refine (tsitsiklis_theorem3_fixed_le P F x alpha w Fd C ma mw ha01 ha hC hce hbd xs Bd mB hv hB hrec 0 (Rle_refl 0) Rlt_0_1 _).
    refine (ae_mono _ _ _ _ hF). intros z hz t i. rewrite (hz t i).
    assert (e : xs i - xs i = 0) by cring_paths. rewrite e, (Rabs_pos_eq 0 (Rle_refl 0)).
    assert (e0 : 0 * vmax_abs n (fun j => x t j z - xs j) = 0) by cring_paths. rewrite e0. exact (Rle_refl 0).
  Qed.
End Instances.
