(** A clamp to [[0, 1]] and the second moment of a noise term scaled by
    a bounded factor. The clamp [max 0 (min 1 y)] of Reals/Clamp is [y]
    on [[0, 1]], so
    a random variable in [[0, 1]] almost surely equals its clamp almost
    surely, which is in [[0, 1]] everywhere. For [b] in [[-1, 1]]
    measurable over a sub-σ-algebra [G] and a conditional expectation of
    [w²] given [G] below [c] almost surely, [E (w b)² ≤ c E b²]: [b²]
    comes out of the conditional expectation of [w²]
    ([Measure/CondExpPosFactor]), and [b²] is integrable as it is
    bounded on a probability space. Examples: the clamp at a point, above
    [1] and below [0].

    Re-proved from FormalML QLearn/Dvoretzky
    ([isfe_almost_condexp_sqr_bounded], [isfe_rsqr],
    [isfe_sqr_X_almost_01], [isfe_rvmult_almost_01],
    [isfe_rvsqr_rvmult_almost_01] and the bound on
    [FiniteExpectation (rvsqr (rvmult (w n) (β n)))] inside
    [Dvoretzky_converge_W_alpha_beta_isf_seq_sum]; lines 3293-3700
    read; Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily
    Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the finiteness lemmas of [IsFiniteExpectation] are an
    integrability instance and [Rabs] bounds here; the bound on the
    second moment for a factor in [[-1, 1]] everywhere, a factor in
    [[0, 1]] almost surely being replaced by its clamp.

    Contents:
    1. The clamp to [[0, 1]]
    2. The second moment of the noise
    3. Examples

    Layer: Probability.

    Provenance: FormalML; module QLearn/Dvoretzky
    (`isfe_almost_condexp_sqr_bounded` to `isfe_rvsqr_rvmult_almost_01`, the
    second-moment bound inside `Dvoretzky_converge_W_alpha_beta_isf_seq_sum`,
    lines 3293-3700 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    4167 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import InfiniteProduct.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries Measure MeasurableReal MeasurableExtended AlmostEverywhere
  Integral Integrable IntegralScaling IntegralAdditive ExtendedToReal CondExpPos
  CondExpPosFactor.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The clamp to [[0, 1]] *)

Section Clamp.
  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  Lemma measurable_unit_clamp `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => clamp 0 1 (f x)).
  Proof. unfold clamp. exact _. Qed.
End Clamp.

(** * 2. The second moment of the noise *)

Section Moment.
  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (G : (X -> HProp) -> Type)
    (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Lemma integrable_square_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (b : X -> R) `{!IsMeasurableMap b} (hb : forall x, Rabs (b x) ≤ 1)
    : IsIntegrable (pmeasure P) (fun x => b x * b x).
  Proof.
    refine (integrable_dominated (pmeasure P) _ (fun _ => 1) (fun x => _)).
    rewrite Rabs_mult, (Rabs_pos_eq (1 : R) ltac:(linarith)).
    refine (Rle_trans _ _ _ (mult_le_both _ _ _ _ (Rabs_pos _) (Rabs_pos _) (hb x) (hb x)) _).
    rewrite Rmult_1_l. exact (Rle_refl _).
  Qed.

  (** [E (w b)² ≤ c E b²] for [b] in [[-1, 1]] measurable over [G] and [E[w² | G] ≤ c]. *)
  Theorem noise_moment_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (w b : X -> R) `{!IsMeasurableMap w} (mb : @IsMeasurableMap X R G _ b)
    (hb : forall x, Rabs (b x) ≤ 1) (c : nonneg_real) (g : X -> ennreal)
    (hg : is_cond_exp_pos (pmeasure P) G (fun x => of_real (w x * w x)) g)
    (hc : ae (pmeasure P) (fun x => g x ≤ inl c))
    : integral (pmeasure P) (fun x => w x * b x * (w x * b x))
      ≤ c.1 * integral (pmeasure P) (fun x => b x * b x).
  Proof.
    assert (mb' : IsMeasurableMap b) by exact (fun V mV => sub _ (mb V mV)).
    pose proof (integrable_square_bounded b hb) as ib.
    rewrite (integral_nonneg_eq _ _ (fun x => Rle_0_sqr (w x * b x))),
      (integral_nonneg_eq _ _ (fun x => Rle_0_sqr (b x))).
    assert (e : forall x, of_real (w x * b x * (w x * b x))
                          = of_real (w x * w x) * of_real (b x * b x)).
    { intros x. rewrite (of_real_mult_nonneg _ _ (Rle_0_sqr (w x))). apply ap. cring_paths. }
    rewrite (lintegral_ext _ _ _ e).
    pose proof (@measurable_of_real X G sG _ _ (fun x => b x * b x)
                  (measurable_real_mult (H := G) b b)) as mh.
    pose proof (cond_exp_pos_factor_le (pmeasure P) G sG sub _ g hg _ mh c hc) as q.
    pose proof (@integrable_finite X _ (pmeasure P) _ _ _ ib) as fin.
    rewrite (lintegral_ext _ _ (fun x => of_real (b x * b x))
               (fun x => ap of_real (Rabs_pos_eq _ (Rle_0_sqr (b x))))) in fin.
    rewrite <- to_real_scale.
    exact (to_real_mono _ _ q (finite_scale c _ fin)).
  Qed.
End Moment.

(** * 3. Examples *)

Example unit_clamp_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) : clamp 0 1 y = Rmax 0 (Rmin 1 y) := idpath.

(** Above [1] the clamp is [1]. *)
Example unit_clamp_two `{lem : ExcludedMiddle} `{ua : Univalence} : clamp 0 1 (1 + 1) = 1.
Proof. apply clamp_above; linarith. Qed.

(** Below [0] the clamp is [0]. *)
Example unit_clamp_neg_one `{lem : ExcludedMiddle} `{ua : Univalence} : clamp 0 1 (- (1 : R)) = 0.
Proof. apply clamp_below. linarith. Qed.
