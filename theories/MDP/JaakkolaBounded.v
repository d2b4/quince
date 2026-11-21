(** The theorem of Jaakkola, Jordan and Singh for almost surely bounded
    iterates. Over [Fin n] let
    [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + wₜ(i))], almost surely
    [0 ≤ βₜ ≤ αₜ ≤ 1] and [Σₜ αₜ(i)] divergent, the drift
    [|Fₜ(i)| ≤ γ ‖xₜ‖] with [0 < γ < 1], the noise of conditional
    expectation zero and conditional second moment at most
    [A (1 + ‖xₜ‖)²], and the iterates bounded almost surely. If the sums
    [Σₜ βₜ(i)²] are bounded almost surely, or their tails from some [N]
    are, then [xₜ] tends to 0 almost surely.

    The iterates split into a drift run and a noise run
    ([MDP/JaakkolaSplit]). The noise run tends to 0 by Tsitsiklis's
    lemma 1 with the random bound [A (1 + ‖xₜ‖)²]
    ([MDP/TsitsiklisTruncation]); lemma 3's recursion with factor
    [γ (C + 1)/C = (1 + γ)/2], for the margin [C = 2γ/(1 - γ)] of
    [MDP/JaakkolaAbsorb], tends to 0 from every start ([MDP/JaakkolaLemma3Full]); so the drift run
    tends to 0 ([MDP/JaakkolaAbsorb]).

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [Jaakkola_alpha_beta_bounded], lines 2936-3010, 3046-3305, 3412-3680
    and 3945-4137 read, with [almost_is_lim_nth_maxabs] and
    [condexp_condexp_diff_0], lines 2862-2935, off the path; the module
    names no author; IBM's FormalML project).
    Changes: coordinates [Fin n]; the drift and the noise given apart,
    upstream's conditional expectation of [XF] and its residual an
    instance; the noise run's limit and lemma 3's limits from every
    start intersected as countably many almost-sure events, then the
    drift run's limit read off pointwise, in place of events of
    probability at least [1 - ε] and their limit; [Σ βₜ²] bounded as a
    second form beside upstream's uniform tails; upstream's divergent
    [Σ βₜ] and convergent [Σ αₜ²] not needed.
    Against Theorem 1 of the paper (Jaakkola, Jordan and Singh, Neural
    Computation 6(6), 1994; pp. 6 and 15 of the authors' copy), whose
    proof treats bounded iterates first (p. 16): [βₜ ≤ αₜ ≤ 1] at every
    point almost surely in place of [E{βₙ | Pₙ} ≤ E{αₙ | Pₙ}]; [Σ βₜ²]
    below a constant, or its tails from a given [N], in place of
    [Σ βₙ² < ∞] w.p.1; the maximum norm, weights in
    [MDP/JaakkolaWeighted]; the noise square integrable.

    Contents:
    1. The noise run and lemma 3's recursion
    2. The theorem

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`Jaakkola_alpha_beta_bounded`, lines 2936-3010, 3046-3305, 3412-3680 and
    3945-4137 read; `almost_is_lim_nth_maxabs` and `condexp_condexp_diff_0`,
    lines 2862-2935, off the path); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum OrderedSquares
  Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra ProductDivergent
  HarmonicSeries.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal Integrable AlmostEverywhere
  AELimit LpIntegrable L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm TsitsiklisLemma1
  TsitsiklisTruncation TsitsiklisBeta TsitsiklisTheorem3Any JaakkolaLemma3Full
  JaakkolaSplit JaakkolaAbsorb.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The noise run and lemma 3's recursion *)

Section Bounded.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (g A : R) (hg0 : 0 < g) (hg1 : g < 1)
    (hA : 0 ≤ A)
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  Local Notation B := (fun t z => A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z)))).
  Local Notation r := (noise_run n alpha beta w).
  Local Notation d := (drift_run n x alpha beta Fd).
  Local Notation g' := (g * ((jaakkola_margin g + 1) / jaakkola_margin g)).

  Lemma moment_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i)) : IsAdapted F B.
  Proof.
    intros t.
    pose proof (measurable_vmax_abs (H := F t) n (fun j z => x t j z)
                  (fun j => x_adapted_beta F x alpha beta w Fd hrec mx0 ma mb mF mw j t)) as m.
    pose proof (measurable_real_plus (H := F t) _ _ (IsMeasurableMap0 := measurable_real_const (H := F t) 1)
                  (IsMeasurableMap1 := m)) as m1.
    exact (measurable_real_scal (H := F t) A _
             (IsMeasurableMap0 := measurable_real_mult (H := F t) _ _ (IsMeasurableMap0 := m1)
                                    (IsMeasurableMap1 := m1))).
  Qed.

  Lemma moment_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      : ae (pmeasure P) (fun z => merely {b : R & forall t, B t z ≤ b}).
  Proof.
    refine (ae_mono _ _ _ _ hbd). intros z hz. refine (Trunc_functor (-1) _ hz). intros [c hc].
    set (c' := Rmax c 0). exists (A * ((1 + c') * (1 + c'))). intros t.
    assert (hm : vmax_abs n (fun j => x t j z) ≤ c')
      by exact (vmax_abs_le n _ c' (Rmax_r _ _) (fun j => Rle_trans _ _ _ (hc t j) (Rmax_l _ _))).
    pose proof (vmax_abs_nonneg n (fun j => x t j z)).
    pose proof (mult_le_both _ _ _ _ (ltac:(linarith) : 0 ≤ 1 + vmax_abs n (fun j => x t j z))
                  (ltac:(linarith) : 0 ≤ 1 + vmax_abs n (fun j => x t j z))
                  (ltac:(linarith) : 1 + vmax_abs n (fun j => x t j z) ≤ 1 + c')
                  (ltac:(linarith) : 1 + vmax_abs n (fun j => x t j z) ≤ 1 + c')) as k.
    exact (Rmult_le_compat_l _ _ _ hA k).
  Qed.

  Local Lemma ha0_i `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (i : Fin n) (t : nat) : ae (pmeasure P) (fun z => 0 ≤ alpha t i z).
  Proof. exact (ae_mono _ _ _ (fun z h => fst (h t i)) ha01). Qed.

  Local Lemma ha1_i `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (i : Fin n) (t : nat) : ae (pmeasure P) (fun z => alpha t i z ≤ 1).
  Proof. exact (ae_mono _ _ _ (fun z h => snd (h t i)) ha01). Qed.

  Local Lemma hb0_i `{lem : ExcludedMiddle} `{ua : Univalence}
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (i : Fin n) (t : nat) : ae (pmeasure P) (fun z => 0 ≤ beta t i z).
  Proof. exact (ae_mono _ _ _ (fun z h => h t i) hb0). Qed.

  Local Lemma hb1_i `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (i : Fin n) (t : nat) : ae (pmeasure P) (fun z => beta t i z ≤ 1).
  Proof.
    refine (ae_mono _ _ _ _ (ae_and _ _ _ ha01 hba)). intros z [h1 h2].
    exact (Rle_trans _ _ _ (h2 t i) (snd (h1 t i))).
  Qed.

  Local Lemma ha_i `{lem : ExcludedMiddle} `{ua : Univalence}
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (i : Fin n) : ae (pmeasure P) (fun z => cv_infty (sum_range (fun t => alpha t i z))).
  Proof. exact (ae_mono _ _ _ (fun z h => h i) ha). Qed.

  (** The noise run tends to 0 when [Σ βₜ²] is bounded almost surely. *)
  Lemma noise_cv `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c})) (Cb : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ Cb))
    (i : Fin n) : ae (pmeasure P) (fun z => Un_cv (fun t => r t i z) 0).
  Proof.
    exact (tsitsiklis_lemma1_random P F (fun t => r t i) (fun t => w t i) (fun t => alpha t i) (fun t => beta t i)
             B (hw := fun t => hw t i) (measurable_real_const (H := F 0%nat) 0) (fun t => mw t i) (ma i) (mb i)
             (moment_adapted mx0 ma mb mF mw) (ha0_i ha01 i) (ha1_i ha01 i) (hb0_i hb0 i) (hb1_i ha01 hba i) (fun t => hce t i) (fun t => hv t i)
             (moment_bounded hbd) (ha_i ha i) (fun t z => idpath) Cb (hC i)).
  Qed.

  (** The noise run tends to 0 when the tails of [Σ βₜ²] from [N] on are bounded almost surely. *)
  Lemma noise_cv_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (eps : R) (N : nat)
    (hT : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun k => beta (N + k)%nat i z * beta (N + k)%nat i z) M
                                                       ≤ eps))
    (i : Fin n) : ae (pmeasure P) (fun z => Un_cv (fun t => r t i z) 0).
  Proof.
    exact (tsitsiklis_lemma1_random_uniform P F (fun t => r t i) (fun t => w t i) (fun t => alpha t i)
             (fun t => beta t i) B (hw := fun t => hw t i) (measurable_real_const (H := F 0%nat) 0)
             (fun t => mw t i) (ma i) (mb i) (moment_adapted mx0 ma mb mF mw) (ha0_i ha01 i) (ha1_i ha01 i) (hb0_i hb0 i) (hb1_i ha01 hba i)
             (fun t => hce t i) (fun t => hv t i) (moment_bounded hbd) (ha_i ha i) (fun t z => idpath) eps N (hT i)).
  Qed.

  Lemma drift_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (t : nat) (i : Fin n) : IsMeasurableMap (d t i).
  Proof.
    pose proof (recursion_adapted F (fun t => d t i) (fun t => alpha t i) (fun t => beta t i) (fun t => Fd t i)
                  (mx0 i) (ma i) (mb i) (fun t => mF t i)
                  (fun t z => ap _ (Rmult_comm (beta t i z) (Fd t i z)))) as m.
    exact (fun V mV => filtration_sub t _ (m t V mV)).
  Qed.

  (** Lemma 3's recursion from [|d_N|], with step sizes from [N] on, tends to 0 for every [N]. *)
  Lemma lemma3_runs_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
    : ae (pmeasure P) (fun z => forall N, Un_cv (fun t => vmax_abs n
              (lemma3_run n g' (fun s j => alpha (s + N)%nat j z) (fun s j => beta (s + N)%nat j z)
                 (fun j => Rabs (d N j z)) t)) 0).
  Proof.
    pose proof (margin_pos g hg0 hg1) as hC.
    assert (hg'0 : 0 < g') by (rewrite (margin_factor g hg0 hg1); linarith).
    assert (hg'1 : g' < 1) by (rewrite (margin_factor g hg0 hg1); linarith).
    refine (ae_countable (pmeasure P) _ (fun N => _)).
    exact (jaakkola_lemma3 P n g' hg'0 hg'1 (fun s j z => alpha (s + N)%nat j z) (fun s j z => beta (s + N)%nat j z)
             (fun t i z => lemma3_run n g' (fun s j => alpha (s + N)%nat j z) (fun s j => beta (s + N)%nat j z)
                             (fun j => Rabs (d N j z)) t i)
             (fun t i V mV => filtration_sub _ _ (ma i (t + N)%nat V mV))
             (fun t i V mV => filtration_sub _ _ (mb i (t + N)%nat V mV))
             (fun i => measurable_real_abs _ (IsMeasurableMap0 := drift_measurable mx0 ma mb mF N i))
             (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) ha01)
             (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hb0)
             (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hba)
             (ae_mono _ _ _ (fun z h i => cv_infty_shift_r _ N (h i)) ha)
             (fun t i z => idpath)).
  Qed.

  (** * 2. The theorem *)

  (** Once the noise run tends to 0, so do the iterates. *)
  Theorem jaakkola_bounded_of_noise `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
      (hr : forall i, ae (pmeasure P) (fun z => Un_cv (fun t => r t i z) 0))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (margin_pos g hg0 hg1) as hC. pose proof (margin_le g hg0 hg1) as hgC.
    refine (ae_mono _ _ _ _ (ae_and _ _ _ (ae_and _ _ _ ha01 (ae_and _ _ _ hb0 hba))
                               (ae_and _ _ _ hF (ae_and _ _ _ (ae_forall_fin (pmeasure P) n _ hr) (lemma3_runs_cv mx0 ma mb mF ha01 hb0 hba ha))))).
    intros z [[h1 [h2 h3]] [h4 [h5 h6]]].
    pose proof (drift_cv n g (jaakkola_margin g) (Rlt_le_incl _ _ hg0) hC hgC
                  (fun t i => alpha t i z) (fun t i => beta t i z) (fun t i => d t i z) (fun t i => r t i z)
                  (fun t i => snd (h1 t i)) (fun t i => h2 t i) (fun t i => h3 t i)
                  (fun t e he i => drift_step n x alpha beta w Fd hrec g e (Rlt_le_incl _ _ hg0) t z
                                     (fun j => snd (h1 t j)) (fun j => h2 t j) (h4 t) he i)
                  (vmax_abs_cv n (fun t i => r t i z) h5) h6) as hd.
    intros i.
    refine (Un_cv_ext _ _ _ (fun t => (split_run n x alpha beta w Fd hrec t i z)^) _).
    refine (transport (Un_cv _) (Rplus_0_r 0) (CV_plus _ _ _ _ _ (h5 i))).
    exact (vmax_abs_cv_coord n (fun t i => d t i z) hd i).
  Qed.

  (** The iterates tend to 0 when [Σ βₜ²] is bounded almost surely. *)
  Theorem jaakkola_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c})) (Cb : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ Cb))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof. exact (jaakkola_bounded_of_noise mx0 ma mb mF ha01 hb0 hba ha hF (noise_cv mx0 ma mb mF mw ha01 hb0 hba ha hce hv hbd Cb hC)). Qed.

  (** Upstream's form: the tails of [Σ βₜ²] from some [N] on bounded almost surely. *)
  Theorem jaakkola_bounded_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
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
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
      (hbd : ae (pmeasure P) (fun z => merely {c : R & forall t i, Rabs (x t i z) ≤ c}))
      (eps : R) (N : nat)
    (hT : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun k => beta (N + k)%nat i z * beta (N + k)%nat i z) M
                                                       ≤ eps))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof. exact (jaakkola_bounded_of_noise mx0 ma mb mF ha01 hb0 hba ha hF (noise_cv_uniform mx0 ma mb mF mw ha01 hb0 hba ha hce hv hbd eps N hT)). Qed.
End Bounded.
