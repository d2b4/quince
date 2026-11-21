(** Tsitsiklis's theorem 3. Iterates over [Fin n] with
    [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + wₜ(i))], where almost
    surely [0 ≤ β ≤ α ≤ 1], [Σ αₜ(i)] diverges, [|Fₜ(i)| ≤ ρ ‖xₜ‖] with
    [0 < ρ < 1] and the iterates are bounded, converge to 0 almost
    surely when the noise has conditional expectation zero, conditional
    second moments below an adapted bound that is bounded almost surely,
    and [Σ βₜ(i)²] is bounded almost surely. The runs of the noise from 0
    tend to 0 by lemma 1 with random bounds ([MDP/TsitsiklisTruncation]);
    off one null set [MDP/TsitsiklisContract] applies. So also
    [x_{t+1} = xₜ + αₜ (Fₜ - xₜ + wₜ)] tends to a fixed point [x*].

    Re-proved from FormalML QLearn/Tsitsiklis ([Tsitsiklis3_beta_pos],
    [Tsitsiklis3_beta_pos_Jaakkola_alpha_beta]; lines 6255-7463 read; the
    module names no author; IBM's FormalML project).
    Changes: coordinates [Fin n]; the drift any sequence below
    [ρ ‖xₜ‖] almost surely rather than a map of [xₜ]; the moment bound any
    adapted bound, per coordinate, bounded almost surely, upstream's an
    instance ([MDP/TsitsiklisMomentBound]); the iterates' bound merely
    existing at each point.
    Against Theorem 3 of the paper (Tsitsiklis, Machine Learning 16,
    1994, p. 189; Assumption 5): no outdated components,
    [τʲᵢ(t) = t]; the unit weights, the maximum norm, for the vector
    [v]; [ρ > 0]; the iterates bounded as a hypothesis, which the paper
    derives from its Theorem 1 (p. 195); the noise square integrable.

    Contents:
    1. The restarted runs of the noise
    2. Theorem 3
    3. The form with a fixed point

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis
    (`Tsitsiklis3_beta_pos`, `Tsitsiklis3_beta_pos_Jaakkola_alpha_beta`, lines
    6255-7463 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere LpIntegrable
  L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisTruncation TsitsiklisNorm TsitsiklisContract.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The restarted runs of the noise *)

(** [W i t t₀] from [W i 0 t₀ = 0] by [W_{t+1} = (1 - α_{t+t₀}) Wₜ + β_{t+t₀} w_{t+t₀}]. *)
Fixpoint ts_noise_runs {X : Type} {n : nat} (alpha beta w : nat -> Fin n -> X -> R)
  (i : Fin n) (t t0 : nat) : X -> R
  := match t with
     | 0%nat => fun _ => 0
     | S t => fun z => (1 - alpha (t + t0)%nat i z) * ts_noise_runs alpha beta w i t t0 z
                       + beta (t + t0)%nat i z * w (t + t0)%nat i z
     end.

Example ts_noise_runs_one `{ua : Univalence} {X : Type} (w : nat -> Fin 1 -> X -> R) (z : X)
  : ts_noise_runs (fun _ _ _ => 1) (fun _ _ _ => 1) w (inr tt) 1 0 z = w 0%nat (inr tt) z.
Proof. change ((1 - 1) * 0 + 1 * w 0%nat (inr tt) z = w 0%nat (inr tt) z). cring_paths. Qed.

(** * 2. Theorem 3 *)

Section Theorem3.

  Local Lemma hrec_noise `{ua : Univalence}
      {X : Type} {n : nat} (alpha beta w : nat -> Fin n -> X -> R) (i : Fin n) (t : nat) (z : X)
    : ts_noise_runs alpha beta w i (S t) 0 z
      = (1 - alpha t i z) * ts_noise_runs alpha beta w i t 0 z + w t i z * beta t i z.
  Proof.
    change ((1 - alpha (t + 0)%nat i z) * ts_noise_runs alpha beta w i t 0 z
            + beta (t + 0)%nat i z * w (t + 0)%nat i z
            = (1 - alpha t i z) * ts_noise_runs alpha beta w i t 0 z + w t i z * beta t i z).
    rewrite nat_add_zero_r. cring_paths.
  Qed.

  (** The runs from 0 tend to 0, by lemma 1 with random bounds. *)
  Lemma noise_runs_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (alpha beta w Bd : nat -> Fin n -> X -> R) (C : R)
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
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => ts_noise_runs alpha beta w i t 0 z) 0).
  Proof.
    refine (ae_forall_fin (pmeasure P) n _ _). intros i.
    exact (tsitsiklis_lemma1_random P F (fun t => ts_noise_runs alpha beta w i t 0) (fun t => w t i)
             (fun t => alpha t i) (fun t => beta t i) (fun t => Bd t i)
             (measurable_real_const (H := F 0%nat) 0) (fun t => mw t i) (ma i) (mb i) (mB i)
             (fun t => ae_mono _ _ _ (fun z h => fst (h t i)) ha01)
             (fun t => ae_mono _ _ _ (fun z h => snd (h t i)) ha01)
             (fun t => ae_mono _ _ _ (fun z h => h t i) hb0)
             (fun t => ae_mono _ _ _ (fun z h => Rle_trans _ _ _ (snd h t i) (snd (fst h t i)))
                         (ae_and _ _ _ ha01 hba))
             (fun t => hce t i) (fun t => hv t i) (hB i) (ae_mono _ _ _ (fun z h => h i) ha)
             (hrec_noise alpha beta w i) C (hC i)).
  Qed.

  (** Tsitsiklis's theorem 3: bounded iterates tend to 0 almost surely. *)
  Theorem tsitsiklis_theorem3 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha beta w Fd Bd : nat -> Fin n -> X -> R) (rho C : R) (hr0 : 0 < rho) (hr1 : rho < 1)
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
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z))
      : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    refine (ae_mono _ _ _ _ (ae_and _ _ _ (ae_and _ _ _ (ae_and _ _ _ (ae_and _ _ _
              (ae_and _ _ _ (ae_and _ _ _ (noise_runs_cv P F alpha beta w Bd C ma mb mw mB ha01 hb0 hba ha hC hce hv hB) ha01) hb0) hba) ha) hF) hbd)).
    intros z [[[[[[hcz haz] hbz] hbaz] hdz] hFz] hbdz] i.
    exact (contract_cv (fun t i => x t i z) (fun t i => alpha t i z) (fun t i => beta t i z)
             (fun t i => w t i z) (fun t i => Fd t i z) (fun i t t0 => ts_noise_runs alpha beta w i t t0 z)
             (fun t => vmax_abs n (fun j => x t j z)) rho hr0 hr1 (fun t i => fst (haz t i)) (fun t i => snd (haz t i))
             hbz hbaz hdz
             (fun i t0 => idpath) (fun t i => hrec t i z) hFz (fun t c hc0 h => vmax_abs_le n _ c hc0 h) (fun i t0 t => idpath) hcz hbdz i).
  Qed.
End Theorem3.

(** * 3. The form with a fixed point *)

Section Instances.

  (** The form with a fixed point [x*]: [x_{t+1} = xₜ + αₜ (Fₜ - xₜ + wₜ)] with
      [|Fₜ(i) - x*(i)| ≤ ρ ‖xₜ - x*‖] tends to [x*] almost surely. *)
  Theorem tsitsiklis_theorem3_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> (X -> HProp) -> Type) `{IsFiltration0 : !IsFiltration F} {n : nat}
      (x alpha w Fd : nat -> Fin n -> X -> R) (rho C : R) (hr0 : 0 < rho) (hr1 : rho < 1)
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (xs : Fin n -> R) (Bd : nat -> Fin n -> X -> R)
    (mB : forall i, IsAdapted F (fun t => Bd t i))
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (Bd t i z)))})
    (hB : forall i, ae (pmeasure P) (fun z => merely {b : R & forall t, Bd t i z ≤ b}))
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
    (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) (xs i)).
  Proof.
    assert (hy : forall t i z, x (S t) i z - xs i
                               = (1 - alpha t i z) * (x t i z - xs i)
                                 + alpha t i z * ((Fd t i z - xs i) + w t i z)).
    { intros t i z. rewrite hrec. cring_paths. }
    assert (hbd' : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z - xs i) ≤ c})).
    { refine (ae_mono _ _ _ _ hbd). intros z hz. refine (Trunc_functor (-1) _ hz). intros [c hc].
      exists (c + vmax_abs n xs). intros t i.
      pose proof (Rabs_triang (x t i z) (- xs i)) as tr. rewrite Rabs_Ropp in tr.
      pose proof (hc t i). pose proof (vmax_abs_ge n xs i). exact (ltac:(linarith)). }
    pose proof (tsitsiklis_theorem3 P F (fun t i z => x t i z - xs i) alpha alpha w
                  (fun t i z => Fd t i z - xs i) Bd rho C hr0 hr1 ma ma mw mB ha01
                  (ae_mono _ _ _ (fun z h t i => fst (h t i)) ha01)
                  (ae_of_all _ _ (fun z t i => Rle_refl _)) ha hC hce hv hB hF hbd' hy) as h.
    refine (ae_mono _ _ _ _ h). intros z hz i r hr. refine (Trunc_functor (-1) _ (hz i r hr)).
    intros [N hN]. exists N. intros t ht. pose proof (hN t ht) as d. unfold Rdist in *.
    assert (e : x t i z - xs i - 0 = x t i z - xs i) by cring_paths. rewrite e in d. exact d.
  Qed.
End Instances.
