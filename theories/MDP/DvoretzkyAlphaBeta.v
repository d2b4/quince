(** Dvoretzky's theorem with step sizes. For [Wₙ₊₁ = (1 - αₙ) Wₙ + βₙ wₙ]
    with [αₙ] and [βₙ] adapted and in [[0, 1]] almost surely, noise of
    conditional expectation zero whose conditional second moment is at
    most [c], and [Σ αₙ = ∞] almost surely, [Wₙ → 0] almost surely when
    [Σ E βₙ²] converges. The step is [(1 - αₙ) Wₙ], within the scaled
    bound [(1 + 0 - αₙ) |Wₙ|] of [MDP/DvoretzkyExtended]; the noise
    [βₙ wₙ] agrees almost surely with [b wₙ] for [b] the clamp of [βₙ]
    to [[0, 1]], so its conditional expectation is zero by
    [Measure/CondExpTower] and [E (βₙ wₙ)² ≤ c E βₙ²] by
    [Probability/NoiseMoment]. The forms with almost-sure bounds on
    [Σ βₙ²] are in [MDP/DvoretzkyAlphaBetaBounds]. Examples: none; no
    definitions.

    Re-proved from FormalML QLearn/Dvoretzky
    ([Dvoretzky_converge_W_alpha_beta_isf_seq_sum]; lines 3500-3750
    read; Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily
    Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: [wₙ] square integrable as a hypothesis, as the conditional
    expectation on [L²] asks, rather than derived from the bound on its
    conditional second moment; that bound as a conditional expectation
    of [wₙ²] (CondExpPos) below [c] almost surely; the unused
    hypothesis [Σ βₙ = ∞] dropped; the noise's conditional expectation
    through the clamped factor, bounded everywhere.

    Contents:
    1. The noise
    2. Dvoretzky's theorem with step sizes

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Dvoretzky
    (`Dvoretzky_converge_W_alpha_beta_isf_seq_sum`, lines 3500-3750 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4167 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle MinMax Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere IntegralAE
  LpIntegrable LpSpace L2Inner L2Hilbert CondExpL2 CondExpTower CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration NoiseMoment.
From Quince.MDP Require Import DvoretzkyL2 DvoretzkyAS DvoretzkyExtended.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The noise *)

Section AlphaBeta.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (W w alpha beta : nat -> X -> R) (c : nonneg_real)
    (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * beta n x).

  Local Notation Ys := (fun n x => w n x * beta n x).

  Lemma measurable_clamp `{lem : ExcludedMiddle} `{ua : Univalence}
      (mb : IsAdapted F beta) (n : nat)
    : @IsMeasurableMap X R (F n) _ (fun x => clamp 0 1 (beta n x)).
  Proof. exact (measurable_unit_clamp (H := F n) (beta n) (IsMeasurableMap0 := mb n)). Qed.

  Local Instance measurable_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      (mb : IsAdapted F beta) (n : nat) : IsMeasurableMap (beta n)
    := fun V mV => filtration_sub n _ (mb n V mV).

  Lemma clamp_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1)) (n : nat)
    : ae (pmeasure P) (fun x => clamp 0 1 (beta n x) = beta n x).
  Proof.
    exact (ae_mono (pmeasure P) _ _ (fun x w => clamp_id 0 1 _ (fst w) (snd w))
             (ae_and (pmeasure P) _ _ (hb0 n) (hb1 n))).
  Qed.

  Lemma abs_mult_clamp `{lem : ExcludedMiddle} `{ua : Univalence}
      (y u : R) : Rabs (y * clamp 0 1 u) ≤ Rabs y.
  Proof.
    rewrite Rabs_mult.
    exact (Rle_rewrite_r (Rmult_1_r _) (Rmult_le_compat_l _ _ _ (Rabs_pos _) (unit_clamp_abs u))).
  Qed.

  Global Instance islp_noise `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (mb : IsAdapted F beta)
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1)) (n : nat)
    : IsLp (pmeasure P) 2 (Ys n).
  Proof.
    pose proof (measurable_of_sub (F n) (filtration_sub n) _ (measurable_clamp mb n)).
    pose proof (islp_two_dominated (pmeasure P) (fun x => w n x * clamp 0 1 (beta n x)) (w n)
                  (fun x => abs_mult_clamp _ _)).
    pose proof (measurable_beta mb n).
    refine (islp_ae_eq (pmeasure P) 2 ltac:(linarith) (fun x => w n x * clamp 0 1 (beta n x)) _ _).
    exact (ae_mono (pmeasure P) _ _ (fun x e => ap (mult (w n x)) e) (clamp_ae hb0 hb1 n)).
  Qed.

  Lemma noise_cond_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (mb : IsAdapted F beta)
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                         (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P)) (n : nat)
    : cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
        (l2_class (pmeasure P) (Ys n) (IsLp0 := islp_noise mb hb0 hb1 n)) = zero_l2 (pmeasure P).
  Proof.
    pose (phi := fun x => clamp 0 1 (beta n x)).
    pose proof (cond_exp_factor (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n) phi
                  1 (measurable_clamp mb n) (fun x => unit_clamp_abs _) (l2_class (pmeasure P) (w n))) as q.
    assert (e : l2_class (pmeasure P) (Ys n) (IsLp0 := islp_noise mb hb0 hb1 n)
                = l2_factor (pmeasure P) (F n) (filtration_sub n) phi 1 (measurable_clamp mb n)
                    (fun x => unit_clamp_abs _) (l2_class (pmeasure P) (w n))).
    { apply lp_class_eq.
      exact (ae_mono (pmeasure P) _ _ (fun x e => ap (mult (w n x)) e^ @ Rmult_comm _ _) (clamp_ae hb0 hb1 n)). }
    rewrite e, q, (hce n). apply lp_class_eq.
    refine (ae_of_all (pmeasure P) _ (fun x => _)). cbn. unfold phi. cring_paths.
  Qed.

  Lemma noise_moment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (mb : IsAdapted F beta)
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
      (hv : forall n, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                           (ae (pmeasure P) (fun x => g x ≤ inl c))}) (n : nat)
    : l2_inner (pmeasure P) (Ys n) (Ys n) ≤ c.1 * expectation P (fun x => beta n x * beta n x).
  Proof.
    destruct (hv n) as [g [hg hc]].
    pose proof (noise_moment_bound P (F n) (filtration_sigma n) (filtration_sub n) (w n)
                  (fun x => clamp 0 1 (beta n x)) (measurable_clamp mb n) (fun x => unit_clamp_abs _) c g hg hc)
      as q.
    unfold l2_inner, expectation.
    rewrite (integral_ae_eq (pmeasure P) (fun x => w n x * beta n x * (w n x * beta n x))
               (fun x => w n x * clamp 0 1 (beta n x) * (w n x * clamp 0 1 (beta n x)))),
      (integral_ae_eq (pmeasure P) (fun x => beta n x * beta n x)
         (fun x => clamp 0 1 (beta n x) * clamp 0 1 (beta n x))).
    - exact q.
    - exact (ae_mono (pmeasure P) _ _ (fun x e => ap (fun t => t * t) e^) (clamp_ae hb0 hb1 n)).
    - exact (ae_mono (pmeasure P) _ _ (fun x e => ap (fun t => w n x * t * (w n x * t)) e^) (clamp_ae hb0 hb1 n)).
  Qed.

  (** * 2. Dvoretzky's theorem with step sizes *)

  Lemma step_adapted `{lem : ExcludedMiddle} `{ua : Univalence} (mW : IsAdapted F W)
      (ma : IsAdapted F alpha)
    : IsAdapted F (fun n x => (1 - alpha n x) * W n x).
  Proof.
    intros n. pose proof (ma n) as m1. pose proof (mW n) as m2.
    exact (measurable_real_mult (H := F n) _ _
             (IsMeasurableMap0 := measurable_real_plus (H := F n) _ _
                (IsMeasurableMap0 := measurable_real_const (H := F n) 1)
                (IsMeasurableMap1 := measurable_real_opp (H := F n) _))).
  Qed.

  Lemma step_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1)) (n : nat)
    : ae (pmeasure P) (fun x => Rabs ((1 - alpha n x) * W n x)
                                ≤ Rmax 0 ((1 + 0 - alpha n x) * Rabs (W n x))).
  Proof.
    refine (ae_mono (pmeasure P) _ _ (fun x h => _) (ha1 n)). cbn in h.
    assert (h' : 0 ≤ 1 - alpha n x) by linarith.
    rewrite Rabs_mult, (Rabs_pos_eq _ h'). refine (Rle_trans _ _ _ _ (Rmax_r _ _)).
    refine (Rle_rewrite_r _ (Rle_refl ((1 - alpha n x) * Rabs (W n x)))). cring_paths.
  Qed.

  (** With [Σ E βₙ²] convergent. *)
  Theorem dvoretzky_alpha_beta_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (mW : IsAdapted F W)
      (ma : IsAdapted F alpha)
      (mb : IsAdapted F beta)
      (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
      (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                         (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
      (hv : forall n, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                           (ae (pmeasure P) (fun x => g x ≤ inl c))})
      (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
      (lb : R)
    (hsb : infinite_sum (fun n => expectation P (fun x => beta n x * beta n x)) lb)
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    pose proof (sum_cv_compare (fun n => l2_inner (pmeasure P) (Ys n) (Ys n))
                  (fun n => c.1 * expectation P (fun x => beta n x * beta n x))
                  (fun n => Rle_rewrite_l (Rabs_pos_eq _ (l2_inner_self_nonneg (pmeasure P) (Ys n)))^
                              (noise_moment mb hb0 hb1 hv n))
                  (c.1 * lb) (infinite_sum_scal c.1 _ lb hsb)) as [l hs].
    exact (dvoretzky_scaled_ae P F W (fun n x => (1 - alpha n x) * W n x) Ys hrec l (hY := islp_noise mb hb0 hb1)
             mW (step_adapted mW ma) (noise_cond_exp mb hb0 hb1 hce) hs (fun _ _ => 0) (fun _ _ => 0) alpha
             (fun n => ae_of_all (pmeasure P) _ (fun x => Rle_refl 0))
             (fun n => ae_of_all (pmeasure P) _ (fun x => Rle_refl 0)) ha0 (step_bound ha1)
             (ae_of_all (pmeasure P) _ (fun x => Un_cv_const 0))
             (ae_of_all (pmeasure P) _ (fun x => (0; infinite_sum_zero))) ha).
  Qed.
End AlphaBeta.
