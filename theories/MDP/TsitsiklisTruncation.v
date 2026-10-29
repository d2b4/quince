(** Tsitsiklis's lemma 1 with random bounds on the conditional second
    moments. When [E[wₙ² | Fₙ] ≤ Bₙ] for an adapted [Bₙ] that is bounded
    almost surely, though by no constant, [Wₙ → 0] almost surely. For a
    level [k], the event [Eₖₜ] that [B₀, ..., Bₜ] stay at most [k] is in
    [Fₜ]; the truncated noise [wₜ 1_{Eₖₜ}] still has conditional
    expectation zero, and its conditional second moment is at most [k],
    so the process [Vᵏ] it drives tends to [0] almost surely by
    [MDP/TsitsiklisLemma1]. Off one null set every [Vᵏ] does so and some
    [k] bounds all the [Bₙ]; for that [k] the truncation never acts and
    [Vᵏ = W]. Examples: the truncated noise, the truncated process at
    [0].

    Re-proved from FormalML QLearn/Tsitsiklis ([lemma1_alpha_beta],
    [lemma1_alpha_beta_uniform], [lemma1_alpha_beta_alt]; lines 162-983
    read; the module names no author; IBM's FormalML project).
    Changes: the truncated noise drives its own process, equal to [W]
    where the truncation never acts, rather than truncating [W]; the
    bound event by recursion on [t] ([Probability/BelowLevel]); the
    conditional second moment below [Bₙ] as a conditional expectation
    of [wₙ²] below [Bₙ]; in the form with one bound [b]
    ([lemma1_alpha_beta_alt]) [Bₙ] is the real part of that conditional
    expectation; [lemma1_alpha_beta_alt_uniform] and
    [lemma1_alpha_alpha] are instances not stated here; [Σ βₙ = ∞]
    dropped; partial sums of [Σ βₙ²] bounded; the bound on [B] merely exists.

    Contents:
    1. The truncated noise
    2. Tsitsiklis's lemma 1 with random bounds
    3. Examples

    Layer: MDP.
    Dependencies: TsitsiklisLemma1, DvoretzkyAS, DvoretzkyL2; Probability
    BelowLevel, Filtration, LebesgueExpectation, ProbabilityMeasure; Measure
    ExtendedArith, CondExpPosExists, CondExpPos, CondExpTower, CondExpL2,
    L2Hilbert, LpSpace, LpSums, LpIntegrable, IntegrableFinite,
    IntegrableSets, IntegralLinear, IntegralScaling, IndicatorReal,
    ExtendedSets, AELimit, AlmostEverywhere, SimpleIntegral,
    MeasurableExtended, MeasurableReal, ExtendedSeries, ExtendedReal,
    Measure, Borel, MeasurableMap, SigmaAlgebra; Analysis ProductDivergent,
    Sequences; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, MinMax; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets, RangeSum, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Colimits.Quotient, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries Measure MeasurableReal MeasurableExtended SimpleIntegral
  AlmostEverywhere AELimit IndicatorReal LpIntegrable LpSpace L2Hilbert CondExpL2
  CondExpTower CondExpPos CondExpPosExists IntegrableSets LpSums ExtendedSets
  IntegrableFinite IntegralScaling IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration BelowLevel.
From Quince.MDP Require Import DvoretzkyL2 DvoretzkyAS TsitsiklisLemma1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. The truncated noise *)

Section Truncation.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (W w alpha beta B : nat -> X -> R) `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
    (m0 : @IsMeasurableMap X R (F 0%nat) _ (W 0%nat))
    (mw : forall n, @IsMeasurableMap X R (F (S n)) _ (w n))
    (ma : IsAdapted F alpha) (mb : IsAdapted F beta) (mB : IsAdapted F B)
    (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
    (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
    (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
    (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
    (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
    (hv : forall n, {g : X -> ennreal
                     & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                         (ae (pmeasure P) (fun x => g x ≤ of_real (B n x)))})
    (hB : ae (pmeasure P) (fun x => merely {b : R & forall n, B n x ≤ b}))
    (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
    (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * beta n x).

  Local Notation E k t := (below B (INR k) t).

  (** The noise where [B₀, ..., Bₜ] stay at most [k]. *)
  Definition trunc_noise (k t : nat) (x : X) : R := w t x * rind (E k t) x.

  (** The process driven by the truncated noise. *)
  Fixpoint trunc_process (k n : nat) : X -> R
    := match n with
       | O => W O
       | S m => fun x => (1 - alpha m x) * trunc_process k m x + trunc_noise k m x * beta m x
       end.

  Lemma measurable_rind_below (k t : nat) : @IsMeasurableMap X R (F t) _ (rind (E k t)).
  Proof. exact (measurable_rind (H1 := F t) _ (below_mem F B mB (INR k) t)). Qed.

  Local Instance measurable_w (n : nat) : IsMeasurableMap (w n) := _.

  Global Instance islp_trunc_noise (k t : nat) : IsLp (pmeasure P) 2 (trunc_noise k t).
  Proof.
    pose proof (measurable_of_sub (F t) (filtration_sub t) _ (measurable_rind_below k t)).
    exact (islp_two_dominated (pmeasure P) _ (w t) (fun x => abs_mult_rind_le _ _ _)).
  Qed.

  Lemma measurable_trunc_noise (k t : nat) : @IsMeasurableMap X R (F (S t)) _ (trunc_noise k t).
  Proof.
    exact (measurable_real_mult (H1 := F (S t)) _ _ (IsMeasurableMap0 := mw t)
             (IsMeasurableMap1 := measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _
                                    (measurable_rind_below k t))).
  Qed.

  Lemma trunc_cond_exp (k t : nat)
    : cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
        (l2_class (pmeasure P) (trunc_noise k t)) = zero_l2 (pmeasure P).
  Proof.
    pose proof (cond_exp_factor (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t) (rind (E k t))
                  (measurable_rind_below k t) 1 (rind_abs _) (l2_class (pmeasure P) (w t))) as q.
    assert (e : l2_class (pmeasure P) (trunc_noise k t)
                = l2_factor (pmeasure P) (F t) (filtration_sub t) (rind (E k t)) (measurable_rind_below k t) 1
                    (rind_abs _) (l2_class (pmeasure P) (w t))).
    { apply lp_class_eq. exact (ae_of_all (pmeasure P) _ (fun x => Rmult_comm _ _)). }
    rewrite e, q, (hce t). apply lp_class_eq.
    refine (ae_of_all (pmeasure P) _ (fun x => _)). cbn. ring_paths.
  Qed.

  Lemma trunc_moment (k t : nat)
    : {g : X -> ennreal
       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun x => of_real (trunc_noise k t x * trunc_noise k t x)) g)
           (ae (pmeasure P) (fun x => g x ≤ inl (INR k; INR_nonneg k)))}.
  Proof.
    destruct (hv t) as [g [[mg pg] hg]].
    pose proof (below_mem F B mB (INR k) t) as mE.
    exists (fun x => g x * indicator (E k t) x). split; [split |].
    - exact (measurable_mult_indicator (H1 := F t) (IsSigmaAlgebra0 := filtration_sigma t) g
               (IsMeasurableMap0 := mg) _ mE).
    - intros A gA.
      assert (e1 : forall x, g x * indicator (E k t) x * indicator A x = g x * indicator (E k t ⊓ A) x).
      { intros x. rewrite <- (indicator_meet (E k t) A x). exact (ennreal_mult_assoc _ _ _)^. }
      assert (e2 : forall x, of_real (trunc_noise k t x * trunc_noise k t x) * indicator A x
                             = of_real (w t x * w t x) * indicator (E k t ⊓ A) x).
      { intros x. rewrite <- (indicator_meet (E k t) A x), ennreal_mult_assoc.
        apply (ap (fun y => y * indicator A x)).
        rewrite (of_real_mult_indicator (w t x * w t x) (E k t) x). apply ap. unfold trunc_noise.
        refine (_ @ ap (fun r => w t x * w t x * r) (rind_square (E k t) x)). ring_paths. }
      rewrite (path_forall _ _ e1), (path_forall _ _ e2).
      exact (pg _ (@measurable_meet X (F t) _ _ _ _ _ mE gA)).
    - refine (ae_mono (pmeasure P) _ _ (fun x h => _) hg).
      destruct (LEM (E k t x) _) as [a | na].
      + rewrite (indicator_in _ x a), ennreal_mult_one_r.
        change (g x ≤ fin (INR k) (INR_nonneg k)). rewrite <- (of_real_fin _ (INR_nonneg k)).
        exact (transitivity h (of_real_le _ _ (below_le B (INR k) t x a))).
      + rewrite (indicator_out _ x na), ennreal_mult_zero_r. exact (zero_le _).
  Qed.

  (** * 2. Tsitsiklis's lemma 1 with random bounds *)

  (** Where every [Bₙ] is at most [k] the truncation never acts. *)
  Lemma trunc_agree (k : nat) (x : X) (h : forall n, B n x ≤ INR k) (n : nat)
    : trunc_process k n x = W n x.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    change ((1 - alpha n x) * trunc_process k n x + trunc_noise k n x * beta n x = W (S n) x).
    rewrite IH, (hrec n x). unfold trunc_noise. rewrite (rind_in _ x (below_all B (INR k) x h n)).
    ring_paths.
  Qed.

  Lemma random_bound_lim (lim : forall k, ae (pmeasure P) (fun x => Un_cv (fun n => trunc_process k n x) 0))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    refine (ae_mono (pmeasure P) _ _ (fun x v => _) (ae_and (pmeasure P) _ _ (ae_countable (pmeasure P) _ lim) hB)).
    cbn in v. destruct v as [l hb]. strip_truncations. destruct hb as [b hb].
    pose proof (archimedes b) as q. strip_truncations. destruct q as [k hk].
    exact (transport (fun u => Un_cv u 0)
             (path_forall _ _ (trunc_agree k x (fun n => Rle_trans _ _ _ (hb n) (Rlt_le_incl _ _ hk))))
             (l k)).
  Qed.

  (** With [Σ βₙ²] bounded almost surely. *)
  Theorem tsitsiklis_lemma1_random (A : R)
    (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => beta n x * beta n x) N ≤ A))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    refine (random_bound_lim (fun k => _)).
    exact (tsitsiklis_lemma1 P F (trunc_process k) (trunc_noise k) alpha beta (hw := islp_trunc_noise k) m0
             (measurable_trunc_noise k) ma mb ha0 ha1 hb0 hb1 (trunc_cond_exp k) (INR k; INR_nonneg k)
             (trunc_moment k) ha (fun n x => idpath) A hA).
  Qed.

  (** With the tails of [Σ βₙ²] from [N] on bounded almost surely. *)
  Theorem tsitsiklis_lemma1_random_uniform (eps : R) (N : nat)
    (hT : ae (pmeasure P) (fun x => forall M, sum_range (fun k => beta (N + k)%nat x * beta (N + k)%nat x) M
                                              ≤ eps))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    refine (random_bound_lim (fun k => _)).
    exact (tsitsiklis_lemma1_uniform P F (trunc_process k) (trunc_noise k) alpha beta
             (hw := islp_trunc_noise k) m0 (measurable_trunc_noise k) ma mb ha0 ha1 hb0 hb1 (trunc_cond_exp k)
             (INR k; INR_nonneg k) (trunc_moment k) ha (fun n x => idpath) eps N hT).
  Qed.

  (** * 3. Examples *)

  Example trunc_noise_at (k t : nat) (x : X) : trunc_noise k t x = w t x * rind (E k t) x := idpath.

  Example trunc_process_zero (k : nat) : trunc_process k O = W O := idpath.
End Truncation.

(** With the conditional second moments below one random variable [b], [Bₙ] the conditional
    second moments themselves. *)
Theorem tsitsiklis_lemma1_alt `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type}
  `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
  (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
  (W w alpha beta : nat -> X -> R) `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
  (m0 : @IsMeasurableMap X R (F 0%nat) _ (W 0%nat)) (mw : forall n, @IsMeasurableMap X R (F (S n)) _ (w n))
  (ma : IsAdapted F alpha) (mb : IsAdapted F beta)
  (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
  (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
  (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
  (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
  (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                     (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
  (b : X -> R)
  (hv : forall n, {g : X -> ennreal
                   & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                       (ae (pmeasure P) (fun x => g x ≤ of_real (b x)))})
  (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
  (A : R) (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => beta n x * beta n x) N ≤ A))
  (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * beta n x)
  : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
Proof.
  pose (B := fun n x => to_real ((hv n).1 x)).
  assert (mB : IsAdapted F B).
  { intros n. exact (measurable_to_real (H1 := F n) (IsSigmaAlgebra0 := filtration_sigma n) _
                       (IsMeasurableMap0 := fst (fst (hv n).2))). }
  refine (tsitsiklis_lemma1_random P F W w alpha beta B m0 mw ma mb mB ha0 ha1 hb0 hb1 hce (fun n => _) _ ha
            hrec A hA).
  - exists (hv n).1. refine (fst (hv n).2, ae_mono (pmeasure P) _ _ (fun x h => _) (snd (hv n).2)).
    unfold B. rewrite (of_real_to_real _ (finite_le _ _ h (of_real_ne_infty _))). exact (reflexivity _).
  - refine (ae_mono (pmeasure P) _ _ (fun x h => tr (Rmax (b x) 0; fun n => _))
              (ae_countable (pmeasure P) _ (fun n => snd (hv n).2))).
    refine (Rle_trans _ _ _ (to_real_mono _ _ (h n) (of_real_ne_infty _)) _).
    rewrite (of_real_max (b x)), (to_real_of_real _ (Rmax_r _ _)). exact (Rle_refl _).
Qed.
