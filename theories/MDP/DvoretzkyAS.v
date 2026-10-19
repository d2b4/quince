(** Dvoretzky's theorem in the almost-sure form of Derman and Sacks. Let
    [Xₙ₊₁ = Tₙ + Yₙ] with [Xₙ] and [Tₙ] adapted to a filtration [F], the
    noise [Yₙ] square integrable with [L²] conditional expectation zero
    given [Fₙ] and [Σ E Yₙ²] convergent, and
    [|Tₙ| ≤ max (alphaₙ, (1 + betaₙ) |Xₙ| - gammaₙ)] with [alphaₙ → 0],
    [Σ betaₙ] convergent and [Σ gammaₙ] divergent, all non-negative.
    Then [Xₙ → 0] almost surely. Almost surely the noise is eventually
    below thresholds [αₙ → 0] ([Probability/SmallNoise]); with [sₙ] the
    clamp of [Tₙ / αₙ] to [[-1, 1]], the signed noise [sₙ Yₙ] is
    orthogonal to the past, so its series converges almost surely
    ([Probability/SquareMartingale]). Both hold off one null set
    ([noise_pathwise]), where the recursion along the path
    ([Analysis/SignClamp]) gives [Xₙ → 0]; [MDP/DvoretzkyExtended]
    reuses the null set for random [alpha], [beta] and [gamma].
    Example: the signed noise at a point.

    Re-proved from FormalML QLearn/Dvoretzky ([IsFiniteExpectation_mult_sign],
    [DS_Dvor_ash_6_2_1], [Dvoretzky_DS]; lines 1616-1904 read;
    Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun,
    Nathan Fulton; IBM's FormalML project).
    Changes: the sign of [Tₙ] replaced by the clamp of [Tₙ / αₙ], a
    composite of maxima and so measurable without cases, which agrees
    with the sign wherever it is used; the conditional expectation the
    [L²] projection of [Measure/CondExpL2], so the signed noise is
    orthogonal to the past by the projection's defining property
    rather than by pulling the sign out of an [L¹] conditional
    expectation; the series of the signed noise by martingale
    convergence rather than Kolmogorov's inequality; [Σ E Yₙ²] and
    [Σ betaₙ] as [infinite_sum], [Σ gammaₙ] as [cv_infty].

    Contents:
    1. Square integrability by domination
    2. The signed noise
    3. Dvoretzky's theorem, almost surely

    Layer: MDP.
    Dependencies: DvoretzkyL2; Probability SmallNoise,
    SquareMartingale, Filtration, LebesgueExpectation,
    ProbabilityMeasure; Measure CondExpL2, L2Sub, L2Hilbert, L2Inner,
    LpSpace, LpIntegrable, AlmostEverywhere, IntegralLinear,
    Integrable, Integral, MeasurableReal, Measure,
    ExtendedReal, Borel, MeasurableMap, SigmaAlgebra; Topology
    InnerNorm; Analysis DermanSacks, SignClamp, SeriesThresholds,
    ProductDivergent, InfiniteProduct, AbsoluteSeries, Series,
    LimitOrder, LimitAlgebra, Sequences; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities, Abs, AbsTriangle, Dist, MinMax;
    Hierarchy Operations, Notations, Orders, OrderedRing, HPropLattice,
    Subsets, RangeSum; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Projective, Quotient, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing HPropLattice Subsets
  RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series AbsoluteSeries
  InfiniteProduct ProductDivergent SeriesThresholds SignClamp DermanSacks.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure MeasurableReal
  Integral Integrable IntegralLinear AlmostEverywhere LpIntegrable LpSpace L2Inner
  L2Hilbert L2Sub CondExpL2.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Filtration SquareMartingale SmallNoise.
From Quince.MDP Require Import DvoretzkyL2.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Square integrability by domination *)

Section Dominated.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  Lemma islp_two_dominated (f g : X -> R) `{!IsMeasurableMap f} `{!IsLp mu 2 g}
    (h : forall x, Rabs (f x) ≤ Rabs (g x))
    : IsLp mu 2 f.
  Proof.
    refine (islp_two_of_square mu f
              (IsIntegrable0 := integrable_dominated mu _ (fun x => g x * g x) (fun x => _))).
    rewrite !Rabs_mult. exact (Rmult_le_compat_nonneg _ _ _ _ (Rabs_pos _) (Rabs_pos _) (h x) (h x)).
  Qed.
End Dominated.

(** * 2. The signed noise *)

Section AlmostSure.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (Xs T Ys : nat -> X -> R) `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)}
    (mX : IsAdapted F Xs) (mT : IsAdapted F T)
    (hrec : forall n x, Xs (S n) x = T n x + Ys n x)
    (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
    (l : R) (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l).

  Local Notation thr := (threshold (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l).

  (** The sign of [Tₙ] where [|Tₙ| ≥ αₙ], measurable over [Fₙ]. *)
  Definition step_sign (n : nat) (x : X) : R := clamp (/ thr n * T n x).

  (** The noise turned by the sign, a martingale difference. *)
  Definition signed_noise (n : nat) (x : X) : R := Ys n x * step_sign n x.

  Example signed_noise_at (n : nat) (x : X)
    : signed_noise n x = Ys n x * clamp (/ thr n * T n x) := idpath.

  Lemma measurable_step_sign (n : nat) : @IsMeasurableMap X R (F n) _ (step_sign n).
  Proof.
    pose proof (mT n) as m. unfold step_sign, clamp.
    refine (measurable_real_max (H1 := F n) _ _ (IsMeasurableMap1 := measurable_real_opp (H1 := F n) _
              (IsMeasurableMap0 := measurable_real_max (H1 := F n) _ _
                 (IsMeasurableMap1 := measurable_real_opp (H1 := F n) _
                    (IsMeasurableMap0 := measurable_real_scal (H1 := F n) _ _ (IsMeasurableMap0 := m)))))).
    all: exact (measurable_real_const (H1 := F n) _).
  Qed.

  Lemma measurable_noise_succ (n : nat) : @IsMeasurableMap X R (F (S n)) _ (Ys n).
  Proof.
    assert (e : Ys n = fun x => Xs (S n) x + - T n x).
    { apply path_forall. intros x. rewrite hrec. ring_paths. }
    rewrite e.
    exact (measurable_real_plus (H1 := F (S n)) _ _ (IsMeasurableMap0 := mX (S n))
             (IsMeasurableMap1 := measurable_real_opp (H1 := F (S n)) _
                (IsMeasurableMap0 := measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _
                                       (mT n)))).
  Qed.

  Lemma measurable_signed_noise (n : nat) : @IsMeasurableMap X R (F (S n)) _ (signed_noise n).
  Proof.
    exact (measurable_real_mult (H1 := F (S n)) _ _ (IsMeasurableMap0 := measurable_noise_succ n)
             (IsMeasurableMap1 := measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _
                                    (measurable_step_sign n))).
  Qed.

  Lemma measurable_of_filtration (n : nat) (f : X -> R) (mf : @IsMeasurableMap X R (F n) _ f)
    : IsMeasurableMap f.
  Proof. intros V mV. exact (filtration_sub n _ (mf V mV)). Qed.

  Lemma abs_sign_mult (n : nat) (x : X) (y : R) : Rabs (y * step_sign n x) ≤ Rabs y.
  Proof.
    rewrite Rabs_mult. pose proof (clamp_abs (/ thr n * T n x)) as c.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rabs_pos y) c)). ring_paths.
  Qed.

  Global Instance islp_signed_noise (n : nat) : IsLp (pmeasure P) 2 (signed_noise n).
  Proof.
    exact (islp_two_dominated (pmeasure P) (signed_noise n) (Ys n)
             (IsMeasurableMap0 := measurable_of_filtration (S n) _ (measurable_signed_noise n))
             (fun x => abs_sign_mult n x (Ys n x))).
  Qed.

  (** The signed noise is orthogonal to the past: the sign is bounded and measurable over [Fₙ]. *)
  Lemma signed_noise_orth (n : nat) (g : X -> R) (lg : IsLp (pmeasure P) 2 g)
    (mg : @IsMeasurableMap X R (F n) _ g)
    : l2_inner (pmeasure P) (signed_noise n) g = 0.
  Proof.
    pose proof (measurable_real_mult (H1 := F n) _ _ (IsMeasurableMap0 := measurable_step_sign n)
                  (IsMeasurableMap1 := mg)) as mz.
    pose proof (islp_two_dominated (pmeasure P) (fun x => step_sign n x * g x) g
                  (IsMeasurableMap0 := measurable_of_filtration n _ mz)
                  (fun x => Rle_rewrite_l (ap Rabs (Rmult_comm _ _)) (abs_sign_mult n x (g x)))) as lz.
    refine (_ @ l2_inner_cond_exp_zero (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                  (Ys n) (fun x => step_sign n x * g x) mz (hce n)).
    unfold l2_inner. apply ap, path_forall. intros x. unfold signed_noise. ring_paths.
  Qed.

  Lemma signed_noise_sum (N : nat)
    : sum_range (fun n => l2_inner (pmeasure P) (signed_noise n) (signed_noise n)) N ≤ l.
  Proof.
    pose proof (fun n => l2_inner_self_nonneg (pmeasure P) (Ys n)) as q0.
    assert (le : forall n, l2_inner (pmeasure P) (signed_noise n) (signed_noise n)
                           ≤ l2_inner (pmeasure P) (Ys n) (Ys n)).
    { intros n. unfold l2_inner. refine (integral_mono (pmeasure P) _ _ (fun x => _)).
      rewrite <- (Rabs_square (signed_noise n x)), <- (Rabs_square (Ys n x)).
      pose proof (abs_sign_mult n x (Ys n x)) as b.
      exact (Rmult_le_compat_nonneg _ _ _ _ (Rabs_pos _) (Rabs_pos _) b b). }
    refine (Rle_trans _ _ _ (sum_range_Rle _ _ N le) _).
    set (q := fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) in *.
    pose proof (series_rest_nonneg q q0 l hs N) as r. unfold series_rest in r. linarith.
  Qed.

  (** Almost surely the noise is eventually below the thresholds and the signed noise is
      summable. *)
  Theorem noise_pathwise
    : ae (pmeasure P) (fun x => merely {N : nat & forall n, (N <= n)%nat -> Rabs (Ys n x) ≤ thr n}
                                * {s : R & infinite_sum (fun n => signed_noise n x) s})%type.
  Proof.
    destruct (square_martingale_series P F signed_noise measurable_signed_noise signed_noise_orth l
                signed_noise_sum) as [S a].
    exact (ae_mono (pmeasure P) _ _ (fun x w => (fst w, (S x; snd w)))
             (ae_and (pmeasure P) _ _ (noise_small P Ys l hs) a)).
  Qed.

  (** * 3. Dvoretzky's theorem, almost surely *)

  Theorem dvoretzky_almost_sure (alpha beta gamma : nat -> R)
    (hT : forall n x, Rabs (T n x) ≤ Rmax (alpha n) ((1 + beta n) * Rabs (Xs n x) - gamma n))
    (ha0 : forall n, 0 ≤ alpha n) (hb0 : forall n, 0 ≤ beta n) (hc0 : forall n, 0 ≤ gamma n)
    (ha : Un_cv alpha 0) (lb : R) (hb : infinite_sum beta lb) (hc : cv_infty (sum_range gamma))
    : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) 0).
  Proof.
    refine (ae_mono (pmeasure P) _ _ (fun x w => _) noise_pathwise).
    destruct w as [hN [S hS]]. strip_truncations. destruct hN as [N hN].
    exact (dvoretzky_path (fun n => Xs n x) (fun n => T n x) (fun n => Ys n x) thr alpha beta gamma
             (threshold_pos _ l) ha0 hb0 hc0 (fun n => hrec n x) N (fun n _ => hT n x) hN
             (threshold_lim _ (fun n => l2_inner_self_nonneg (pmeasure P) (Ys n)) l hs) ha lb hb hc S hS).
  Qed.
End AlmostSure.
