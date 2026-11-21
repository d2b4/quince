(** Tsitsiklis's theorem 1 with step sizes [α] and [β]. Iterates over
    [Fin n] with [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + wₜ(i))],
    where almost surely [0 ≤ βₜ(i) ≤ αₜ(i) ≤ 1], [Σ αₜ(i)] diverges and
    [|Fₜ(i)| ≤ ρ ‖xₜ‖ + D] with [0 ≤ ρ < 1], and the noise is as in
    theorem 1 ([MDP/TsitsiklisTheorem1]), are bounded almost surely when
    [Σ βₜ(i)²] is bounded almost surely, and when its tails from some [N]
    on are. Off one null set every hypothesis holds at once, and there
    the iterates are the process of lemma 3 ([MDP/TsitsiklisLemma3]) with
    the noise [wₜ/Gₜ], whose runs converge ([MDP/TsitsiklisRuns]).

    Re-proved from FormalML QLearn/Tsitsiklis
    ([Tsitsiklis1_Jaakkola_beta], [Tsitsiklis1_Jaakkola_beta_uniform];
    lines 4218-6254 read; the module names no author; IBM's FormalML
    project).
    Changes: coordinates [Fin n] in place of vectors; the drift any
    sequence measurable over [F_{t+1}], as upstream, below [ρ ‖xₜ‖ + D]
    almost surely; upstream's hypotheses that [Σ βₜ] diverges and that
    [Σ αₜ²] converges dropped, as lemma 1 does not use them; the tails
    of [Σ βₜ²] bounded from one [N] on rather than eventually below a
    level; the bound merely existing at each point rather than a random
    variable chosen over the sample space.
    Against Theorem 1 of the paper (Tsitsiklis, Machine Learning 16,
    1994, p. 189; Assumptions 1, 2, 3 and 6, pp. 188-189): no outdated
    components, [τʲᵢ(t) = t], so Assumption 1 is not used; the unit
    weights, the maximum norm, for the vector [v] of Assumption 6; a
    step [βₜ(i)] on drift and noise, [βₜ = αₜ] being its recursion;
    [Σ βₜ²] bounded in place of Assumption 3(b)'s [Σ αₜ²].

    Contents:
    1. The iterates adapted
    2. Bounded from converging runs
    3. Theorem 1 with step sizes [α] and [β]

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis
    (`Tsitsiklis1_Jaakkola_beta`, `Tsitsiklis1_Jaakkola_beta_uniform`, lines
    4218-6254 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs MinMax.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere LpIntegrable
  L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisScale TsitsiklisConstants TsitsiklisLemma3
  TsitsiklisNorm TsitsiklisRuns TsitsiklisTheorem1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Beta.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho D A B : R) (hr0 : 0 ≤ rho)
    (hr1 : rho < 1) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  Local Notation m := (fun t z => vmax_abs n (fun j => x t j z)).
  Local Notation M := (fun t z => runmax (fun s => m s z) t).
  Local Notation G := (fun t z => scale (fun s => m s z) (ts_G0 rho D) (ts_eps rho) t).
  Local Notation eps := (ts_eps rho).

  Local Notation heps := (ts_eps_nonneg rho D hr0 hr1 hD).
  Local Notation hG0 := (ts_G0_nonneg rho D hr0 hr1 hD).
  Local Notation hG1 := (ts_scale_ge_one x rho D hr0 hr1 hD).
  Local Notation K := (ts_K rho D A B hr0 hr1 hD hA hB).
  Local Notation hK := (ts_moment_K x rho D A B hr0 hr1 hD hA hB).

  (** * 1. The iterates adapted *)

  (** The iterates are adapted. *)
  Lemma x_adapted_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (i : Fin n) : IsAdapted F (fun t => x t i).
  Proof.
    intros t. revert i. induction t as [| t IH]; intros i; [exact (mx0 i) |].
    refine (transport (@IsMeasurableMap X R (F (S t)) _) (path_forall _ _ (fun z => (hrec t i z)^)) _).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (IH i)).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (ma i t)).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (mb i t)).
    pose proof (mF t i). pose proof (mw t i).
    exact (measurable_real_plus (H := F (S t)) _ _
             (IsMeasurableMap0 := measurable_real_mult (H := F (S t)) _ _
                (IsMeasurableMap0 := measurable_real_plus (H := F (S t)) _ _
                   (IsMeasurableMap0 := measurable_real_const (H := F (S t)) 1)
                   (IsMeasurableMap1 := measurable_real_opp (H := F (S t)) _)))
             (IsMeasurableMap1 := measurable_real_mult (H := F (S t)) _ _
                (IsMeasurableMap1 := measurable_real_plus (H := F (S t)) _ _))).
  Qed.

  Local Notation G_adapted_beta mx0 ma mb mF mw := (ts_scale_adapted F x rho D hr0 hr1 hD (x_adapted_beta mx0 ma mb mF mw)).

  (** * 2. Bounded from converging runs *)

  Theorem bounded_of_runs_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z) + D))
    (hc : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => ts_runs alpha beta w G i t 0 z) 0))
    : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    refine (ae_mono _ _ _ _ (ae_and _ _ _ (ae_and _ _ _ (ae_and _ _ _ (ae_and _ _ _ hc ha01) hb0) hba) hF)).
    intros z [[[[hcz haz] hbz] hbaz] hFz].
    assert (nd : cv_infty (fun t => M t z) -> Empty).
    { refine (running_max_not_diverge (fun t i => x t i z) (fun t i => alpha t i z)
                (fun t i => beta t i z) (fun t i => ts_ww w G t i z) (fun t i => Fd t i z)
                (fun t => M t z) (fun t => G t z) (fun i t t0 => ts_runs alpha beta w G i t t0 z) eps
                (ts_eps_pos rho D hr0 hr1 hD) _ _ hbz hbaz (fun t i => fst (haz t i)) (fun t i => snd (haz t i))
                (fun i t0 => idpath) (fun i t0 t => idpath) hcz _ _ _ _ _ _).
      - intros t i. unfold ts_ww. rewrite hrec.
        pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (hG1 t z)) as p.
        cfield_paths. repeat split; positivity.
      - intros t i. refine (Rle_trans _ _ _ (hFz t i) _).
        exact (drift_below_scale rho D hr0 hr1 hD (fun s => m s z) t _ (vmax_abs_nonneg n _)
                 (runmax_ge (fun s => m s z) t)).
      - intros t i. exact (Rle_trans _ _ _ (vmax_abs_ge n (fun j => x t j z) i) (runmax_ge _ t)).
      - intros t. exact (runmax_le_scale _ _ _ hG0 heps t).
      - intros t c hM hx. refine (runmax_step_le _ t c hM _). refine (vmax_abs_le n _ c _ hx).
        exact (Rle_trans _ _ _ (Rle_trans _ _ _ (vmax_abs_nonneg n _) (runmax_ge _ t)) hM).
      - intros t. exact (scale_fix _ _ _ t).
      - intros t. exact (scale_mono _ _ _ hG0 heps t).
      - intros t. exact (scale_jump _ _ _ t). }
    pose proof (bounded_of_not_diverge (fun t => M t z) (fun t => Rmax_l _ _) nd) as hb.
    strip_truncations. destruct hb as [c hc0]. apply tr. exists c. intros t i.
    exact (Rle_trans _ _ _ (vmax_abs_ge n (fun j => x t j z) i)
             (Rle_trans _ _ _ (runmax_ge (fun s => m s z) t) (hc0 t))).
  Qed.

  (** * 3. Theorem 1 with step sizes [α] and [β] *)

  Local Definition ha0' `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => 0 ≤ alpha t i z)
    := ae_mono _ _ _ (fun z h => fst (h t i)) ha01.
  Local Definition ha1' `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => alpha t i z ≤ 1)
    := ae_mono _ _ _ (fun z h => snd (h t i)) ha01.
  Local Definition hb0' `{lem : ExcludedMiddle} `{ua : Univalence}
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => 0 ≤ beta t i z)
    := ae_mono _ _ _ (fun z h => h t i) hb0.
  Local Definition hb1' `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => beta t i z ≤ 1)
    := ae_mono _ _ _ (fun z h => Rle_trans _ _ _ (snd h t i) (snd (fst h t i))) (ae_and _ _ _ ha01 hba).
  Local Definition ha' `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (i : Fin n) : ae (pmeasure P) (fun z => cv_infty (sum_range (fun t => alpha t i z)))
    := ae_mono _ _ _ (fun z h => h i) ha.

  (** With [Σ βₜ(i)²] bounded almost surely. *)
  Theorem tsitsiklis_theorem1_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z) + D))
      (C : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
    : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    exact (bounded_of_runs_cv ha01 hb0 hba hF (ts_runs_cv P F alpha beta w G mw ma mb (G_adapted_beta mx0 ma mb mF mw) hG1 (ha0' ha01) (ha1' ha01) (hb0' hb0) (hb1' ha01 hba)
             hce (fun t z => A + B * (M t z * M t z)) hv K hK (ha' ha) C hC)).
  Qed.

  (** With the tails of [Σ βₜ(i)²] from [N] on bounded almost surely. *)
  Theorem tsitsiklis_theorem1_beta_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z) + D))
      (eps' : R) (N : nat)
    (hT : forall i, ae (pmeasure P) (fun z => forall L, sum_range (fun k => beta (N + k)%nat i z
                                                                         * beta (N + k)%nat i z) L ≤ eps'))
    : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    exact (bounded_of_runs_cv ha01 hb0 hba hF (ts_runs_cv_uniform P F alpha beta w G mw ma mb (G_adapted_beta mx0 ma mb mF mw) hG1 (ha0' ha01) (ha1' ha01)
             (hb0' hb0) (hb1' ha01 hba) hce (fun t z => A + B * (M t z * M t z)) hv K hK (ha' ha) eps' N hT)).
  Qed.
End Beta.
