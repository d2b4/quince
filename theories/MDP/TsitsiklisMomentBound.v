(** Upstream's bound on the conditional second moments in Tsitsiklis's
    theorem 3. For the iterates of [MDP/TsitsiklisTheorem3], adapted when
    [x₀] is ([MDP/TsitsiklisBeta]), the bound [A + B Mₜ²] with [Mₜ] the
    running maximum of the norms is adapted, and bounded almost surely
    when the iterates are; so theorem 3, with the iterates bounded as in
    [MDP/TsitsiklisTheorem3], holds with the conditional second moments
    at most [A + B Mₜ²], upstream's hypothesis and the paper's
    Assumption 2(e) (Tsitsiklis, Machine Learning 16, 1994, p. 188).

    Re-proved from FormalML QLearn/Tsitsiklis (the bound [BB] and its
    bound by [D0'] inside [Tsitsiklis3_beta_pos], lines 6440-6545 read;
    the module names no author; IBM's FormalML project).
    Changes: the square of the running maximum of the norms rather
    than the maximum of their squares, which are equal; [0 ≤ A, B] in
    place of [|A|, |B|]; the bound on the iterates merely existing.

    Contents:
    1. The bound is adapted and bounded
    2. Theorem 3 with the bound

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (the bound `BB` and its
    bound by `D0'` inside `Tsitsiklis3_beta_pos`, lines 6440-6545 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum OrderedSquares
  Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere LpIntegrable
  L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisScale TsitsiklisNorm TsitsiklisBeta TsitsiklisTheorem3.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Moment.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho A B : R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  Local Notation M := (fun t z => runmax (fun s => vmax_abs n (fun j => x s j z)) t).

  (** * 1. The bound is adapted and bounded *)

  (** Upstream's bound [A + B Mₜ²] on the conditional second moments, [Mₜ] the running maximum
      of the norms, is adapted and bounded almost surely, so theorem 3 applies with it. *)
  Lemma moment_bound_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      : IsAdapted F (fun t z => A + B * (M t z * M t z)).
  Proof.
    pose proof (runmax_adapted F (fun t z => vmax_abs n (fun j => x t j z))
                  (fun t => measurable_vmax_abs (H := F t) n (fun j z => x t j z)
                              (fun j => x_adapted_beta F x alpha beta w Fd hrec mx0 ma mb mF mw j t))) as mM.
    intros t. pose proof (mM t).
    exact (measurable_real_plus (H := F t) _ _ (IsMeasurableMap0 := measurable_real_const (H := F t) A)
             (IsMeasurableMap1 := measurable_real_scal (H := F t) B _
                (IsMeasurableMap0 := measurable_real_mult (H := F t) _ _))).
  Qed.

  Lemma moment_bound_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
    : ae (pmeasure P) (fun z => merely {b : R & forall t, A + B * (M t z * M t z) ≤ b}).
  Proof.
    refine (ae_mono _ _ _ _ hbd). intros z hz. refine (Trunc_functor (-1) _ hz). intros [c hc].
    set (c' := Rmax c 0). exists (A + B * (c' * c')). intros t.
    assert (hm : forall s, vmax_abs n (fun j => x s j z) ≤ c')
      by (intros s; exact (vmax_abs_le n _ c' (Rmax_r _ _) (fun j => Rle_trans _ _ _ (hc s j) (Rmax_l _ _)))).
    assert (hM : M t z ≤ c').
    { induction t as [| t IH]; [exact (hm 0%nat) | exact (runmax_step_le _ t c' IH (hm (S t)))]. }
    assert (hM0 : 0 ≤ M t z)
      by exact (Rle_trans _ _ _ (vmax_abs_nonneg n _) (runmax_ge (fun s => vmax_abs n (fun j => x s j z)) t)).
    pose proof (Rmult_le_compat_l _ _ _ hB (mult_le_both _ _ _ _ hM0 hM0 hM hM)). linarith.
  Qed.

  (** * 2. Theorem 3 with the bound *)

  (** Theorem 3 with the conditional second moments at most [A + B Mₜ²]. *)
  Theorem tsitsiklis_theorem3_moment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (C : R) (hr0 : 0 < rho) (hr1 : rho < 1)
    `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
    (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
    (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
    (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
    (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
    (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (A + B * (M t z * M t z))))})
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    exact (tsitsiklis_theorem3 P F x alpha beta w Fd (fun t i z => A + B * (M t z * M t z)) rho C hr0 hr1
             ma mb mw (fun i => (moment_bound_adapted mx0 ma mb mF mw)) ha01 hb0 hba ha hC hce hv
             (fun i => (moment_bound_bounded hbd)) hF hbd hrec).
  Qed.
End Moment.
