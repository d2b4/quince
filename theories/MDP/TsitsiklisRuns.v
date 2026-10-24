(** The restarted runs of the noise in Tsitsiklis's theorem 1. The
    noise divided by an adapted scale [Gₜ ≥ 1], [ts_ww], keeps
    conditional expectation zero and has conditional second moment at
    most [K] when [b/Gₜ² ≤ K] for a bound [b] on that of the noise
    ([MDP/TsitsiklisNoise]). So, by lemma 1 ([MDP/TsitsiklisLemma1]),
    its run [ts_runs] from 0,
    [W_{t+1} = (1 - αₜ) Wₜ + βₜ wwₜ], tends to 0 almost surely in every
    coordinate at once, when [Σ βₜ²] is bounded almost surely and when
    its tails from some [N] on are.

    Re-proved from FormalML QLearn/Tsitsiklis (the scaled noise [ww],
    the runs [WW] and their convergence inside [Tsitsiklis1],
    [Tsitsiklis1_Jaakkola_beta] and [Tsitsiklis1_Jaakkola_beta_uniform];
    lines 3560-4000, 4880-5010 and 5894-6030 read; the module names no
    author; IBM's FormalML project).
    Changes: coordinates [Fin n] in place of vectors of length [n + 1];
    one run for the step sizes [α] and [β], upstream's form with
    [β = α] an instance; the scale any adapted map at least 1, the
    bound [b] any map with [b/Gₜ² ≤ K].

    Contents:
    1. The restarted runs of the scaled noise
    2. The restarted runs from 0 converge almost surely

    Layer: MDP.
    Dependencies: TsitsiklisLemma1, TsitsiklisNoise, TsitsiklisNorm,
    DvoretzkyL2; Probability Filtration, LebesgueExpectation,
    ProbabilityMeasure; Measure CondExpVector, CondExpTower,
    CondExpPosFactor, CondExpPos, CondExpL2, L2Hilbert, LpSpace,
    LpIntegrable, MeasurableExtended, AlmostEverywhere, MeasurableReal,
    Measure, ExtendedSeries, ExtendedReal, Borel, MeasurableMap,
    SigmaAlgebra; Analysis Sequences, ProductDivergent; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Archimedean, Abs; Hierarchy Operations, Notations, Orders, RangeSum,
    Projective, FinInduction, FinNat, FinSeq, FinSets; Combinatorics
    FiniteTypes; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Colimits.Quotient, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders RangeSum Projective.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos CondExpPosFactor
  CondExpTower CondExpVector MeasurableExtended.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNoise TsitsiklisLemma1 TsitsiklisNorm.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. The restarted runs of the scaled noise *)

Section Runs.
  Context {X : Type} {n : nat} (alpha beta w : nat -> Fin n -> X -> R) (G : nat -> X -> R).

  (** The noise divided by the scale. *)
  Definition ts_ww (t : nat) (i : Fin n) (z : X) : R := / G t z * w t i z.

  (** The recursion [W_{t+1} = (1 - αₜ) Wₜ + βₜ wwₜ] restarted at [t₀]: [W i t t₀]. *)
  Fixpoint ts_runs (i : Fin n) (t t0 : nat) : X -> R
    := match t with
       | 0%nat => fun _ => 0
       | S t => fun z => (1 - alpha (t + t0)%nat i z) * ts_runs i t t0 z
                         + beta (t + t0)%nat i z * ts_ww (t + t0)%nat i z
       end.
End Runs.

Example ts_runs_one {X : Type} (w : nat -> Fin 1 -> X -> R) (z : X)
  : ts_runs (fun _ _ _ => 1) (fun _ _ _ => 1) w (fun _ _ => 1) (inr tt) 1 0 z = w 0%nat (inr tt) z.
Proof. change ((1 - 1) * 0 + 1 * (/ 1 * w 0%nat (inr tt) z) = w 0%nat (inr tt) z). field_paths.
  exact (Rlt_Req_neq' _ Rlt_0_1).
Qed.

(** * 2. The restarted runs from 0 converge almost surely *)

Section Converge.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (alpha beta w : nat -> Fin n -> X -> R) (G : nat -> X -> R)
    `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
    (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
    (ma : forall i, IsAdapted F (fun t => alpha t i)) (mb : forall i, IsAdapted F (fun t => beta t i))
    (mG : IsAdapted F G) (hG1 : forall t z, 1 ≤ G t z)
    (ha0 : forall t i, ae (pmeasure P) (fun z => 0 ≤ alpha t i z))
    (ha1 : forall t i, ae (pmeasure P) (fun z => alpha t i z ≤ 1))
    (hb0 : forall t i, ae (pmeasure P) (fun z => 0 ≤ beta t i z))
    (hb1 : forall t i, ae (pmeasure P) (fun z => beta t i z ≤ 1))
    (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
    (b : nat -> X -> R)
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (b t z)))})
    (K : nonneg_real) (hK : forall t z, / G t z * / G t z * b t z ≤ K.1)
    (ha : forall i, ae (pmeasure P) (fun z => cv_infty (sum_range (fun t => alpha t i z)))).

  Local Lemma inv_G_measurable (t : nat) : @IsMeasurableMap X R (F t) _ (fun z => / G t z).
  Proof. exact (measurable_inv_ge_one (H1 := F t) (G t) (IsMeasurableMap0 := mG t) (hG1 t)). Qed.

  Local Lemma inv_G_bound (t : nat) (z : X) : Rabs (/ G t z) ≤ 1.
  Proof.
    pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (hG1 t z)) as p.
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ p))).
    refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ Rlt_0_1 (hG1 t z))). field_paths.
    exact (Rlt_Req_neq' _ Rlt_0_1).
  Qed.

  #[local] Instance islp_ww (t : nat) (i : Fin n) : IsLp (pmeasure P) 2 (ts_ww w G t i)
    := islp_factor (pmeasure P) (F t) (filtration_sub t) (fun z => / G t z) (inv_G_measurable t) 1
         (inv_G_bound t) (w t i).

  Local Lemma mww (i : Fin n) (t : nat) : @IsMeasurableMap X R (F (S t)) _ (ts_ww w G t i).
  Proof.
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (inv_G_measurable t)).
    exact (measurable_real_mult (H1 := F (S t)) _ _ (IsMeasurableMap1 := mw t i)).
  Qed.

  Local Lemma hce_ww (i : Fin n) (t : nat)
    : cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
        (l2_class (pmeasure P) (ts_ww w G t i)) = zero_l2 (pmeasure P).
  Proof.
    exact (cond_exp_factor_zero (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
             (fun z => / G t z) (inv_G_measurable t) 1 (inv_G_bound t) (w t i) (hce t i)).
  Qed.

  Local Definition hv_ww (i : Fin n) (t : nat)
    : {g : X -> ennreal
       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (ts_ww w G t i z * ts_ww w G t i z)) g)
           (ae (pmeasure P) (fun z => g z ≤ inl K))}.
  Proof.
    destruct (hv t i) as [g [hg hb]].
    assert (mw' : IsMeasurableMap (w t i)) by exact (fun V mV => filtration_sub (S t) _ (mw t i V mV)).
    exists (fun z => of_real (/ G t z * / G t z) * g z). split.
    - exact (cond_exp_pos_factor_sq (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
               (fun z => / G t z) (inv_G_measurable t) (w t i) g hg (IsMeasurableMap0 := mw')).
    - exact (cond_exp_pos_factor_sq_le (pmeasure P) (fun z => / G t z) g (b t) hb K (hK t)).
  Defined. (* data: its value is computed with *)

  Local Lemma hrec_runs (i : Fin n) (t : nat) (z : X)
    : ts_runs alpha beta w G i (S t) 0 z
      = (1 - alpha t i z) * ts_runs alpha beta w G i t 0 z + ts_ww w G t i z * beta t i z.
  Proof.
    change ((1 - alpha (t + 0)%nat i z) * ts_runs alpha beta w G i t 0 z
            + beta (t + 0)%nat i z * ts_ww w G (t + 0)%nat i z
            = (1 - alpha t i z) * ts_runs alpha beta w G i t 0 z + ts_ww w G t i z * beta t i z).
    rewrite nat_add_zero_r. ring_paths.
  Qed.

  (** For each [i], the run from 0 tends to 0 when [Σ βₜ²] is bounded, by lemma 1. *)
  Theorem ts_runs_cv (C : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => ts_runs alpha beta w G i t 0 z) 0).
  Proof.
    refine (ae_forall_fin (pmeasure P) n _ _). intros i.
    exact (tsitsiklis_lemma1 P F (fun t => ts_runs alpha beta w G i t 0) (fun t => ts_ww w G t i)
             (fun t => alpha t i) (fun t => beta t i) (measurable_real_const (H1 := F 0%nat) 0) (mww i)
             (ma i) (mb i) (fun t => ha0 t i) (fun t => ha1 t i) (fun t => hb0 t i) (fun t => hb1 t i)
             (hce_ww i) K (hv_ww i) (ha i) (hrec_runs i) C (hC i)).
  Qed.

  (** The same when the tails of [Σ βₜ²] from [N] on are bounded. *)
  Theorem ts_runs_cv_uniform (eps : R) (N : nat)
    (hT : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun k => beta (N + k)%nat i z
                                                                         * beta (N + k)%nat i z) M ≤ eps))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => ts_runs alpha beta w G i t 0 z) 0).
  Proof.
    refine (ae_forall_fin (pmeasure P) n _ _). intros i.
    exact (tsitsiklis_lemma1_uniform P F (fun t => ts_runs alpha beta w G i t 0) (fun t => ts_ww w G t i)
             (fun t => alpha t i) (fun t => beta t i) (measurable_real_const (H1 := F 0%nat) 0) (mww i)
             (ma i) (mb i) (fun t => ha0 t i) (fun t => ha1 t i) (fun t => hb0 t i) (fun t => hb1 t i)
             (hce_ww i) K (hv_ww i) (ha i) (hrec_runs i) eps N (hT i)).
  Qed.
End Converge.
