(** Lower semicontinuous integrands under a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]): for
    [F ≥ 0] whose sets [U ⊓ {t < F}] are open,
    [∫ 1_V F∘h ≤ ∫ 1_U F |det Dg|] ([lintegral_lsc_le]). The dyadic steps
    of Measure/DyadicSteps, [Σ_k 2⁻ᵐ 1{F > (k + 1) 2⁻ᵐ}], are finite sums
    of indicators of open sets inside [U]; Differential/DiffeoOpen's
    [lebesgue_vec_open_le] bounds each term ([lsc_step_le]), and monotone
    convergence ([Integral.lintegral_sup_seq]) passes to [F]. Summing the
    terms needs [1_W |det Dg|] measurable for open [W ⊆ U]
    (Differential/DetMeasurable's [measurable_det_on]). Examples:
    [step_set] and [step_weight] unfolded.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7, the proof of Theorem 10.7.2 (pp. 135–136), there for the
    Riemann integral of a continuous function over a compact set.

    Contents:
    1. Indicators of superlevel sets
    2. Lower semicontinuous integrands
    3. Examples

    Layer: Differential.
    Dependencies: C1Diffeo, DiffeoMeasurable, DiffeoOpen, DetMeasurable;
    Measure
    SigmaAlgebra, MeasurableMap, Borel, ExtendedReal, ExtendedSeries, ExtendedArith,
    ExtendedSup, MeasurableExtended, MeasurableReal, IndicatorReal,
    SimpleIntegral, Integral, IntegralScaling, IteratedIntegral,
    WithDensity, VecSigma, VecGrid, LebesgueVec, DyadicSteps; Analysis
    FrechetDerivative, ContinuityVec, ContinuityDet, OpenVec, HalfPow;
    Topology Dyadic; LinearAlgebra DotProduct, Determinant; Algebra FreeModule,
    Matrix; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle, MinMax; Hierarchy Fin, Operations,
    Notations, Orders, OrderedRing, Subsets, HPropLattice, RangeSum,
    Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders OrderedRing Subsets
  HPropLattice RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct Determinant.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec ContinuityDet OpenVec HalfPow.
From Quince.Topology Require Import Dyadic.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries ExtendedArith
  ExtendedSup MeasurableExtended MeasurableReal IndicatorReal SimpleIntegral Integral
  IntegralScaling IteratedIntegral IntegralAdditive SimpleRep WithDensity VecSigma VecGrid LebesgueVec DyadicSteps.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DiffeoOpen DetMeasurable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

Section Lsc.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}
    (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** * 1. Indicators of superlevel sets *)

  (** The points of [U] where [F] exceeds [t]. *)
  Definition step_set (F : fvec (R := R) n -> R) (t : R) : fvec (R := R) n -> HProp
    := U ⊓ level_gt F t.

  Lemma indicator_level {X : Type} (S : X -> HProp) (x : X) (t a : R) (p : S x -> t < a)
    (q : t < a -> S x) : indicator S x = of_real (level_step t a).
  Proof.
    destruct (Rle_lt_dec a t) as [l | l].
    - rewrite (level_step_out _ _ l), of_real_zero. apply indicator_out.
      intros s. pose proof (p s). linarith.
    - rewrite (level_step_in _ _ l), of_real_one. exact (indicator_in S x (q l)).
  Qed.

  Definition step_weight (m : nat) : nonneg_real := (half_pow m; Rlt_le_incl _ _ (half_pow_pos m)).

  (** The [m]-th dyadic step of [F ∘ h] on [V], as a sum of indicators. *)
  Lemma left_step (F : fvec (R := R) n -> R) (m : nat) (y : fvec (R := R) n)
    : sum_range (fun k => inl (step_weight m)
                          * indicator (V ⊓ preimage h (step_set F (dyadic (S k) m))) y)
        (dyadic_count m)
      = indicator V y * of_real (dyadic_step m (F (h y))).
  Proof.
    destruct (LEM (V y) _) as [v | nv].
    - rewrite (indicator_in V y v), ennreal_mult_one_l. unfold dyadic_step, step_sum.
      rewrite <- sum_range_of_real.
      2:{ intros k. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (half_pow_pos m))
                             (level_step_nonneg _ _)). }
      apply (ap (fun u => sum_range u _)). apply path_forall; intros k.
      rewrite (indicator_level (V ⊓ preimage h (step_set F (dyadic (S k) m))) y
                 (dyadic (S k) m) (F (h y)) (fun s => snd (snd s))
                 (fun l => (v, (diffeo_maps_from y v, l)))).
      change (inl (step_weight m)) with (fin (half_pow m) (step_weight m).2).
      rewrite <- of_real_fin. exact (of_real_mult_nonneg _ _ (step_weight m).2).
    - rewrite (indicator_out V y nv), ennreal_mult_zero_l. apply sum_range_zero_e.
      intros k _. rewrite (indicator_out _ y (fun s => nv (fst s))).
      exact (ennreal_mult_zero_r _).
  Qed.

  Lemma measurable_left_step (F : fvec (R := R) n -> R)
    (oF : forall t, IsOpenVec (step_set F t)) (m : nat)
    : IsMeasurableMap (fun y => indicator V y * of_real (dyadic_step m (F (h y)))).
  Proof.
    rewrite <- (path_forall _ _ (left_step F m)).
    refine (measurable_sum_range _ (fun k => measurable_scaled_indicator _ _ _) _).
    exact (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_isopen _ (oF _))).
  Qed.

  (** The [m]-th dyadic step of [F] on [U], weighted by [|det Dg|]. *)
  Lemma right_step (F : fvec (R := R) n -> R) (F0 : forall x, 0 ≤ F x) (m : nat)
    (x : fvec (R := R) n)
    : sum_range (fun k => inl (step_weight m) * (indicator (step_set F (dyadic (S k) m)) x
                                                 * of_real (Rabs (det (Dg x)))))
        (dyadic_count m)
      ≤ indicator U x * of_real (F x * Rabs (det (Dg x))).
  Proof.
    destruct (LEM (U x) _) as [u | nu].
    - rewrite (indicator_in U x u), ennreal_mult_one_l.
      assert (e : sum_range (fun k => inl (step_weight m)
                                      * (indicator (step_set F (dyadic (S k) m)) x
                                         * of_real (Rabs (det (Dg x))))) (dyadic_count m)
                  = of_real (dyadic_step m (F x) * Rabs (det (Dg x)))).
      { unfold dyadic_step, step_sum. rewrite sum_range_mult_r, <- sum_range_of_real.
        2:{ intros k. refine (Rmult_le_pos _ _ _ (Rabs_pos _)).
            exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (half_pow_pos m)) (level_step_nonneg _ _)). }
        apply (ap (fun u => sum_range u _)). apply path_forall; intros k.
        rewrite (indicator_level (step_set F (dyadic (S k) m)) x (dyadic (S k) m) (F x)
                   (fun s => snd s) (fun l => (u, l))).
        rewrite (of_real_mult_nonneg _ _ (level_step_nonneg _ _)).
        change (inl (step_weight m)) with (fin (half_pow m) (step_weight m).2).
        rewrite <- of_real_fin, (of_real_mult_nonneg _ _ (step_weight m).2).
        apply ap. change ((half_pow m) * (level_step (dyadic (S k) m) (F x) * Rabs (det (Dg x)))
                = half_pow m * level_step (dyadic (S k) m) (F x) * Rabs (det (Dg x))).
        ring_paths. }
      rewrite e. apply of_real_le.
      exact (Rmult_le_compat_r _ _ _ (Rabs_pos _) (dyadic_step_le m (F x) (F0 x))).
    - rewrite (indicator_out U x nu), ennreal_mult_zero_l.
      refine (transport (fun w => w ≤ 0) (sum_range_zero_e _ _ _)^ (reflexivity _)).
      intros k _. cbn beta.
      rewrite (indicator_out _ x (fun s => nu (fst s))), ennreal_mult_zero_l.
      exact (ennreal_mult_zero_r _).
  Qed.

  (** * 2. Lower semicontinuous integrands *)

  (** One dyadic step: Differential/DiffeoOpen's bound on each open
      superlevel set, summed. *)
  Lemma lsc_step_le (F : fvec (R := R) n -> R) (F0 : forall x, 0 ≤ F x)
    (oF : forall t, IsOpenVec (step_set F t)) (m : nat)
    : lintegral (lebesgue_vec n) (fun y => indicator V y * of_real (dyadic_step m (F (h y))))
      ≤ lintegral (lebesgue_vec n) (fun x => indicator U x * of_real (F x * Rabs (det (Dg x)))).
  Proof.
    pose (W := fun k => step_set F (dyadic (S k) m)).
    assert (sW : forall k, subset (W k) U) by (intros k x [u _]; exact u).
    assert (mA : forall k, is_measurable (V ⊓ preimage h (W k)))
      by (intros k; exact (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_isopen _ (oF _)))).
    rewrite (lintegral_ext (lebesgue_vec n) _ _ (fun y => (left_step F m y)^)).
    rewrite (lintegral_sum_range (lebesgue_vec n) _
               (fun k => measurable_scaled_indicator _ _ (mA k))).
    refine (transitivity _ (lintegral_mono (lebesgue_vec n) _ _ (right_step F F0 m))).
    assert (mW : forall k, IsMeasurableMap (fun x => inl (step_weight m)
                                                    * (indicator (W k) x
                                                       * of_real (Rabs (det (Dg x)))))).
    { intros k. pose proof (measurable_det_on U V g h Dg Dh (W k) (oF _) (sW k)).
      exact (measurable_ennreal_scale _ _). }
    rewrite (lintegral_sum_range (lebesgue_vec n) _ mW).
    apply sum_range_mono. intros k.
    pose proof (measurable_indicator (V ⊓ preimage h (W k)) (mA k)).
    pose proof (measurable_det_on U V g h Dg Dh (W k) (oF _) (sW k)).
    rewrite (lintegral_scale (lebesgue_vec n) (step_weight m) (indicator (V ⊓ preimage h (W k)))),
      (lintegral_scale (lebesgue_vec n) (step_weight m)
         (fun x => indicator (W k) x * of_real (Rabs (det (Dg x))))).
    apply ennreal_mult_le_compat_l.
    rewrite (lintegral_indicator_one (lebesgue_vec n) _ (mA k)).
    exact (lebesgue_vec_open_le U V g h Dg Dh (W k) (oF _) (sW k)).
  Qed.

  (** [∫_V F∘h ≤ ∫_U F |det Dg|] for [F ≥ 0] whose superlevel sets in
      [U] are open. *)
  Theorem lintegral_lsc_le (F : fvec (R := R) n -> R) (F0 : forall x, 0 ≤ F x)
    (oF : forall t, IsOpenVec (step_set F t))
    : lintegral (lebesgue_vec n) (fun y => indicator V y * of_real (F (h y)))
      ≤ lintegral (lebesgue_vec n) (fun x => indicator U x * of_real (F x * Rabs (det (Dg x)))).
  Proof.
    pose (u := fun m y => indicator V y * of_real (dyadic_step m (F (h y)))).
    refine (transitivity (lintegral_mono (lebesgue_vec n) _ (fun y => sup_seq (fun m => u m y)) _) _).
    - intros y. unfold u. destruct (LEM (V y) _) as [v | nv].
      + rewrite (indicator_in V y v), ennreal_mult_one_l.
        refine (transitivity (le_sup_dyadic_step _ (F0 (h y))) (sup_seq_mono _ _ (fun m => _))).
        rewrite ennreal_mult_one_l. exact (reflexivity _).
      + rewrite (indicator_out V y nv), ennreal_mult_zero_l. exact (zero_le _).
    - rewrite (lintegral_sup_seq (lebesgue_vec n) u (measurable_left_step F oF)).
      + apply sup_seq_le. exact (lsc_step_le F F0 oF).
      + intros m y. apply ennreal_mult_le_compat_l. apply of_real_le. exact (dyadic_step_mono _ _).
  Qed.

  (** * 3. Examples *)

  Example step_set_at (F : fvec (R := R) n -> R) (t : R) (x : fvec (R := R) n)
    : step_set F t x = (U ⊓ level_gt F t) x := idpath.

  Example step_weight_at (m : nat) : (step_weight m).1 = half_pow m := idpath.

End Lsc.
