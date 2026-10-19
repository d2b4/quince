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

    Contents:
    1. The scale and the constants
    2. Bounded from converging runs
    3. Theorem 1 with step sizes [α] and [β]

    Layer: MDP.
    Dependencies: TsitsiklisTheorem1, TsitsiklisRuns, TsitsiklisNorm,
    TsitsiklisLemma3, TsitsiklisConstants, TsitsiklisScale, DvoretzkyL2;
    Probability Filtration, LebesgueExpectation, ProbabilityMeasure;
    Measure CondExpPos, CondExpL2, L2Hilbert, LpSpace, LpIntegrable,
    AlmostEverywhere, MeasurableReal, Measure, ExtendedSeries,
    ExtendedReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    Sequences, ProductDivergent; Numbers Linarith; Reals Axioms, Ring,
    Order, Inequalities, Abs, MinMax; Hierarchy Operations, Notations,
    Orders, OrderedRing, RangeSum; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Projective, Quotient, Spaces.Nat, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective Colimits.Quotient
  Spaces.Nat.Core Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisScale TsitsiklisConstants TsitsiklisLemma3
  TsitsiklisNorm TsitsiklisRuns TsitsiklisTheorem1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Beta.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho D A B : R)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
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
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  Local Notation m := (fun t z => vmax_abs n (fun j => x t j z)).
  Local Notation M := (fun t z => runmax (fun s => m s z) t).
  Local Notation G := (fun t z => scale (fun s => m s z) (ts_G0 rho D) (ts_eps rho) t).
  Local Notation eps := (ts_eps rho).

  (** * 1. The scale and the constants *)

  Local Lemma heps : 0 ≤ eps.
  Proof. exact (Rlt_le_incl _ _ (ts_eps_pos rho D hr0 hr1 hD)). Qed.

  Local Lemma hG0 : 0 ≤ ts_G0 rho D.
  Proof. pose proof (ts_G0_ge_one rho D hr0 hr1 hD). linarith. Qed.

  Local Lemma hG1 (t : nat) (z : X) : 1 ≤ G t z.
  Proof.
    exact (Rle_trans _ _ _ (ts_G0_ge_one rho D hr0 hr1 hD) (scale_ge (fun s => m s z) _ _ hG0 heps t)).
  Qed.

  (** The iterates are adapted. *)
  Lemma x_adapted_beta (i : Fin n) : IsAdapted F (fun t => x t i).
  Proof.
    intros t. revert i. induction t as [| t IH]; intros i; [exact (mx0 i) |].
    refine (transport (@IsMeasurableMap X R (F (S t)) _) (path_forall _ _ (fun z => (hrec t i z)^)) _).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (IH i)).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (ma i t)).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (mb i t)).
    pose proof (mF t i). pose proof (mw t i).
    exact (measurable_real_plus (H1 := F (S t)) _ _
             (IsMeasurableMap0 := measurable_real_mult (H1 := F (S t)) _ _
                (IsMeasurableMap0 := measurable_real_plus (H1 := F (S t)) _ _
                   (IsMeasurableMap0 := measurable_real_const (H1 := F (S t)) 1)
                   (IsMeasurableMap1 := measurable_real_opp (H1 := F (S t)) _)))
             (IsMeasurableMap1 := measurable_real_mult (H1 := F (S t)) _ _
                (IsMeasurableMap1 := measurable_real_plus (H1 := F (S t)) _ _))).
  Qed.

  Lemma G_adapted_beta : IsAdapted F G.
  Proof.
    refine (scale_adapted F m _ _ _ hG0 heps).
    intros t. exact (measurable_vmax_abs (H1 := F t) n (fun j z => x t j z) (fun j => x_adapted_beta j t)).
  Qed.

  Local Lemma K_nonneg : 0 ≤ A + B * ((1 + eps) * (1 + eps)).
  Proof.
    pose proof (Rmult_le_pos _ _ hB (Rmult_le_pos _ _ (ltac:(pose proof heps; linarith) : 0 ≤ 1 + eps)
                                       (ltac:(pose proof heps; linarith) : 0 ≤ 1 + eps))).
    linarith.
  Qed.

  Local Definition K : nonneg_real := (A + B * ((1 + eps) * (1 + eps)); K_nonneg).

  Local Lemma hK (t : nat) (z : X) : / G t z * / G t z * (A + B * (M t z * M t z)) ≤ K.1.
  Proof.
    pose proof (moment_below_scale (fun s => m s z) _ _ (ts_G0_ge_one rho D hr0 hr1 hD) heps
                  (fun s => vmax_abs_nonneg n _) A B hA hB t) as h.
    refine (Rle_rewrite_l _ h). ring_paths.
  Qed.

  (** * 2. Bounded from converging runs *)

  Theorem bounded_of_runs_cv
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
        field_paths. exact (Rlt_Req_neq' _ p).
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

  Local Definition ha0' (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => 0 ≤ alpha t i z)
    := ae_mono _ _ _ (fun z h => fst (h t i)) ha01.
  Local Definition ha1' (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => alpha t i z ≤ 1)
    := ae_mono _ _ _ (fun z h => snd (h t i)) ha01.
  Local Definition hb0' (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => 0 ≤ beta t i z)
    := ae_mono _ _ _ (fun z h => h t i) hb0.
  Local Definition hb1' (t : nat) (i : Fin n) : ae (pmeasure P) (fun z => beta t i z ≤ 1)
    := ae_mono _ _ _ (fun z h => Rle_trans _ _ _ (snd h t i) (snd (fst h t i))) (ae_and _ _ _ ha01 hba).
  Local Definition ha' (i : Fin n) : ae (pmeasure P) (fun z => cv_infty (sum_range (fun t => alpha t i z)))
    := ae_mono _ _ _ (fun z h => h i) ha.

  (** With [Σ βₜ(i)²] bounded almost surely. *)
  Theorem tsitsiklis_theorem1_beta (C : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ C))
    : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    exact (bounded_of_runs_cv (ts_runs_cv P F alpha beta w G mw ma mb G_adapted_beta hG1 ha0' ha1' hb0' hb1'
             hce (fun t z => A + B * (M t z * M t z)) hv K hK ha' C hC)).
  Qed.

  (** With the tails of [Σ βₜ(i)²] from [N] on bounded almost surely. *)
  Theorem tsitsiklis_theorem1_beta_uniform (eps' : R) (N : nat)
    (hT : forall i, ae (pmeasure P) (fun z => forall L, sum_range (fun k => beta (N + k)%nat i z
                                                                         * beta (N + k)%nat i z) L ≤ eps'))
    : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    exact (bounded_of_runs_cv (ts_runs_cv_uniform P F alpha beta w G mw ma mb G_adapted_beta hG1 ha0' ha1'
             hb0' hb1' hce (fun t z => A + B * (M t z * M t z)) hv K hK ha' eps' N hT)).
  Qed.
End Beta.
