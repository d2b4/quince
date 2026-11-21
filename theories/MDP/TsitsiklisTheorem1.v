(** Tsitsiklis's theorem 1. Iterates over [Fin n] with
    [x_{t+1}(i) = xₜ(i) + αₜ(i) (Fₜ(i) - xₜ(i) + wₜ(i))], where
    [|Fₜ(i)| ≤ β ‖xₜ‖ + D] with [0 ≤ β < 1], [0 ≤ α ≤ 1] with
    [Σ αₜ(i)] divergent and [Σ αₜ(i)²] bounded almost surely, and noise
    [wₜ(i)] with conditional expectation zero given [Fₜ] and conditional
    second moment at most [A + B Mₜ²] for the running maximum [Mₜ] of
    the norms, are bounded almost surely. The iterates, measured by the
    scale [Gₜ] of [MDP/TsitsiklisScale], are the process of lemma 3
    ([MDP/TsitsiklisLemma3]) with the noise [wₜ/Gₜ], whose runs converge
    ([MDP/TsitsiklisRuns]); so [M] does not diverge, and being
    nondecreasing it is bounded. The scale's facts and the constant
    [A + B (1 + ε)²] bounding the scaled second moment are stated once
    for any iterates, for this theorem and [MDP/TsitsiklisBeta].

    Re-proved from FormalML QLearn/Tsitsiklis ([Tsitsiklis1]; lines
    3239-4217 read; the module names no author; IBM's FormalML project).
    Changes: coordinates [Fin n] in place of vectors; the drift [Fₜ]
    any adapted sequence below [β ‖xₜ‖ + D] rather than a measurable map
    of [xₜ]; the iterates' adaptedness derived from [x₀]'s; the
    conditional second moment bounded by the square of the running
    maximum rather than the maximum of the squares, which are equal;
    the bound found at each point, [merely] existing, rather than one
    random variable chosen over the sample space.
    Against Theorem 1 of the paper (Tsitsiklis, Machine Learning 16,
    1994, p. 189; Assumptions 1, 2, 3 and 6, pp. 188-189): no outdated
    components, [τʲᵢ(t) = t], so Assumption 1 is not used; the unit
    weights, the maximum norm, for the vector [v] of Assumption 6; the
    noise square integrable, which Assumption 2 does not ask.

    Contents:
    1. A nondecreasing sequence that does not diverge is bounded
    2. The scale and the constants
    3. Theorem 1

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (`Tsitsiklis1`, lines
    3239-4217 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ProductDivergent MonotoneConvergence.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere LpIntegrable
  L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisScale TsitsiklisConstants TsitsiklisLemma3
  TsitsiklisNorm TsitsiklisRuns.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. A nondecreasing sequence that does not diverge is bounded *)

Lemma bounded_of_not_diverge `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> R) (hu : forall t, u t ≤ u (S t))
  (h : cv_infty u -> Empty)
  : merely {c : R & forall t, u t ≤ c}.
Proof.
  destruct (LEM (merely {c : R & forall t, u t ≤ c}) _) as [y | ny]; [exact y |].
  apply Empty_rec, h. intros c.
  destruct (LEM (merely {N : nat & c < u N}) _) as [y | ny2].
  - strip_truncations. destruct y as [N hN]. apply tr. exists N. intros k hk.
    exact (Rlt_le_trans _ _ _ hN (Un_growing_le u hu N k hk)).
  - apply Empty_rec, ny, tr. exists c. intros t.
    destruct (Rle_lt_dec (u t) c) as [l | l]; [exact l |]. exact (Empty_rec (ny2 (tr (t; l)))).
Qed.

Example bounded_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
  : merely {d : R & forall t : nat, (fun _ => c) t ≤ d}.
Proof.
  refine (bounded_of_not_diverge (fun _ => c) (fun _ => Rle_refl c) _).
  intros hd. pose proof (hd c) as hN. strip_truncations. destruct hN as [N hN].
  exact (Rlt_irrefl c (hN N (leq_refl N))).
Qed.

(** * 2. The scale and the constants *)

Section Scale.
  Context {X : Type} `{IsSigmaAlgebra X}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
    {n : nat} (x : nat -> Fin n -> X -> R) (beta D A B : R)
    (hb0 : 0 ≤ beta) (hb1 : beta < 1) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B).

  Local Notation m := (fun t z => vmax_abs n (fun j => x t j z)).
  Local Notation M := (fun t z => runmax (fun s => m s z) t).
  Local Notation G := (fun t z => scale (fun s => m s z) (ts_G0 beta D) (ts_eps beta) t).
  Local Notation eps := (ts_eps beta).
  Local Notation heps := (ts_eps_nonneg beta D hb0 hb1 hD).
  Local Notation hG0 := (ts_G0_nonneg beta D hb0 hb1 hD).

  Lemma ts_scale_ge_one `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) (z : X) : 1 ≤ G t z.
  Proof.
    exact (Rle_trans _ _ _ (ts_G0_ge_one beta D hb0 hb1 hD) (scale_ge (fun s => m s z) _ _ hG0 heps t)).
  Qed.

  (** The scale is adapted when the iterates are. *)
  Lemma ts_scale_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx : forall i, IsAdapted F (fun t => x t i)) : IsAdapted F G.
  Proof.
    refine (scale_adapted F m _ _ hG0 heps _).
    intros t. exact (measurable_vmax_abs (H := F t) n (fun j z => x t j z) (fun j => mx j t)).
  Qed.

  Lemma ts_K_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      : 0 ≤ A + B * ((1 + eps) * (1 + eps)).
  Proof.
    pose proof (Rmult_le_pos _ _ hB (Rmult_le_pos _ _ (ltac:(pose proof heps; linarith) : 0 ≤ 1 + eps)
                                       (ltac:(pose proof heps; linarith) : 0 ≤ 1 + eps))).
    linarith.
  Qed.

  (** The bound on the conditional second moment of the noise divided by the scale. *)
  Definition ts_K `{lem : ExcludedMiddle} `{ua : Univalence}
      : nonneg_real := (A + B * ((1 + eps) * (1 + eps)); ts_K_nonneg).

  Lemma ts_moment_K `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (z : X) : / G t z * / G t z * (A + B * (M t z * M t z)) ≤ ts_K.1.
  Proof.
    pose proof (moment_below_scale (fun s => m s z) _ _ (ts_G0_ge_one beta D hb0 hb1 hD) heps
                  (fun s => vmax_abs_nonneg n _) A B hA hB t) as h.
    refine (Rle_rewrite_l _ h). cring_paths.
  Qed.
End Scale.

(** * 3. Theorem 1 *)

Section Theorem1.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha w Fd : nat -> Fin n -> X -> R) (beta D A B C : R) (hb0 : 0 ≤ beta)
    (hb1 : beta < 1) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha0 : forall t i z, 0 ≤ alpha t i z)
    (ha1 : forall t i z, alpha t i z ≤ 1)
    (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z)).

  Local Notation m := (fun t z => vmax_abs n (fun j => x t j z)).
  Local Notation M := (fun t z => runmax (fun s => m s z) t).
  Local Notation G := (fun t z => scale (fun s => m s z) (ts_G0 beta D) (ts_eps beta) t).
  Local Notation eps := (ts_eps beta).

  Local Notation heps := (ts_eps_nonneg beta D hb0 hb1 hD).
  Local Notation hG0 := (ts_G0_nonneg beta D hb0 hb1 hD).
  Local Notation hG1 := (ts_scale_ge_one x beta D hb0 hb1 hD).
  Local Notation K := (ts_K beta D A B hb0 hb1 hD hA hB).
  Local Notation hK := (ts_moment_K x beta D A B hb0 hb1 hD hA hB).

  (** The iterates are adapted. *)
  Lemma x_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall i, IsAdapted F (fun t => Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (i : Fin n) : IsAdapted F (fun t => x t i).
  Proof.
    intros t. revert i. induction t as [| t IH]; intros i; [exact (mx0 i) |].
    refine (transport (@IsMeasurableMap X R (F (S t)) _) (path_forall _ _ (fun z => (hrec t i z)^)) _).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (IH i)).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (ma i t)).
    pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ (mF i t)).
    pose proof (mw t i).
    exact (measurable_real_plus (H := F (S t)) _ _
             (IsMeasurableMap1 := measurable_real_mult (H := F (S t)) _ _
                (IsMeasurableMap1 := measurable_real_plus (H := F (S t)) _ _
                   (IsMeasurableMap0 := measurable_real_plus (H := F (S t)) _ _
                      (IsMeasurableMap1 := measurable_real_opp (H := F (S t)) _))))).
  Qed.

  (** Tsitsiklis's theorem 1: the iterates are bounded almost surely. *)
  Theorem tsitsiklis_theorem1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall i, IsAdapted F (fun t => Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha : forall i, ae (pmeasure P) (fun z => cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (runmax (fun s => vmax_abs n (fun j => x s j z)) t
                                        * runmax (fun s => vmax_abs n (fun j => x s j z)) t))))})
      (hF : forall t i z, Rabs (Fd t i z) ≤ beta * vmax_abs n (fun j => x t j z) + D)
    : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}).
  Proof.
    pose proof (ts_runs_cv P F alpha alpha w G mw ma ma
                  (ts_scale_adapted F x beta D hb0 hb1 hD (x_adapted mx0 ma mF mw)) hG1
                  (fun t i => ae_of_all _ _ (ha0 t i)) (fun t i => ae_of_all _ _ (ha1 t i))
                  (fun t i => ae_of_all _ _ (ha0 t i)) (fun t i => ae_of_all _ _ (ha1 t i)) hce
                  (fun t z => A + B * (M t z * M t z)) hv K hK ha C hC) as hc.
    pose proof (running_max_not_diverge_ae (pmeasure P) x alpha alpha (ts_ww w G) Fd M G
                  (ts_runs alpha alpha w G) eps (ts_eps_pos beta D hb0 hb1 hD)) as h.
    refine (ae_mono _ _ _ _ (h _ _ ha0 (fun t i z => Rle_refl _) ha0 ha1 (fun i t0 z => idpath)
                               (fun i t0 t z => idpath) _ _ _ _ _ _ hc)).
    - intros z nd. pose proof (bounded_of_not_diverge (fun t => M t z)
                                 (fun t => Rmax_l _ _) nd) as hb.
      strip_truncations. destruct hb as [c hc0]. apply tr. exists c. intros t i.
      exact (Rle_trans _ _ _ (vmax_abs_ge n (fun j => x t j z) i)
               (Rle_trans _ _ _ (runmax_ge (fun s => m s z) t) (hc0 t))).
    - intros t i z. unfold ts_ww. rewrite hrec.
      pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (hG1 t z)) as p.
      cfield_paths. repeat split; positivity.
    - intros t i z. refine (Rle_trans _ _ _ (hF t i z) _).
      exact (drift_below_scale beta D hb0 hb1 hD (fun s => m s z) t _ (vmax_abs_nonneg n _)
               (runmax_ge (fun s => m s z) t)).
    - intros t i z. exact (Rle_trans _ _ _ (vmax_abs_ge n (fun j => x t j z) i) (runmax_ge _ t)).
    - intros t z. exact (runmax_le_scale _ _ _ hG0 heps t).
    - intros t c z hM hx. refine (runmax_step_le _ t c hM _). refine (vmax_abs_le n _ c _ hx).
      exact (Rle_trans _ _ _ (Rle_trans _ _ _ (vmax_abs_nonneg n _) (runmax_ge _ t)) hM).
    - intros t z. exact (scale_fix _ _ _ t).
    - intros t z. exact (scale_mono _ _ _ hG0 heps t).
    - intros t z. exact (scale_jump _ _ _ t).
  Qed.
End Theorem1.
