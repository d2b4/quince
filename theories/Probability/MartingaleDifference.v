(** Martingale differences and the conditional form of Hoeffding's
    lemma. Let [G] be a sub-σ-algebra and [D] a square-integrable random
    variable whose integral over every set of [G] is zero, as the
    increment of a martingale is over the sets of the past. Its
    conditional expectation given [G] is zero ([Measure/CondExpSets]), so
    it is orthogonal to every bounded [G]-measurable [W]:
    [E (W D) = 0]. If moreover [D] takes values in [[a, b]], then for
    every bounded non-negative [G]-measurable [W],
    [E (W e^{λ D}) ≤ e^{λ² (b - a)² / 8} E W]: [e^{λ D}] lies below the
    chord of [e^{λ x}] on [[a, b]], an affine function of [D], whose
    weighted expectation [Analysis/HoeffdingBound] bounds.

    Original; Williams, *Probability with Martingales*, section 9.7, and
    Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013),
    proof of Theorem 2.8 and Lemma 2.2, for the statements.

    Contents:
    1. Orthogonality to bounded measurable functions
    2. The conditional form of Hoeffding's lemma

    Layer: Probability.
    Dependencies: SubGaussian, MarkovIntegral, LebesgueExpectation,
    ProbabilityMeasure; Measure CondExpSets, CondExpL2, CondExpPosExists,
    L2Sub, L2Hilbert, L2Inner, LpSpace, LpIntegrable, IndicatorReal,
    Integrable, IntegralLinear, MeasurableReal, Measure, ExtendedSeries, Borel,
    MeasurableMap, SigmaAlgebra; Analysis Exp, HoeffdingBound; Numbers
    Linarith; Reals Axioms, Ring, Order, Inequalities, Abs, AbsTriangle;
    Hierarchy
    Operations, Notations, OrderedRing, HPropLattice, Subsets; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective.
From Quince.Hierarchy Require Import Operations Notations OrderedRing HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp HoeffdingBound.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedSeries Measure MeasurableReal Integrable
  IndicatorReal IntegralLinear LpIntegrable LpSpace L2Inner L2Hilbert L2Sub CondExpL2 CondExpSets
  CondExpPosExists.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  SubGaussian.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Difference.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation mu := (pmeasure P).

  (** Stated once, so that instance search does not take [sG] for the σ-algebra of [X]. *)
  #[local] Instance ismeasure_mu : IsMeasure mu := @ismeasure_pmeasure X _ _ P _.

  Local Notation hfin := (fun U => of_real_ne_infty (P U)).
  Local Notation E := (cond_exp mu G sG sub).
  Local Notation class f l := (lp_class mu 2 (Build_LpFun mu 2 f l)).

  (** * 1. Orthogonality to bounded measurable functions *)

  Lemma measurable_of_sub (W : X -> R) (mW : @IsMeasurableMap X R G _ W) : IsMeasurableMap W.
  Proof. intros V mV. exact (sub _ (mW V mV)). Qed.

  Theorem orthogonal_of_sets (D : X -> R) `{!IsLp mu 2 D}
    (hD : forall A, G A -> expectation P (fun x => D x * rind A x) = 0)
    (W : X -> R) (mW : @IsMeasurableMap X R G _ W) (c : R) (c0 : 0 ≤ c)
    (hW : forall x, Rabs (W x) ≤ c)
    : expectation P (fun x => D x * W x) = 0.
  Proof.
    pose proof (measurable_of_sub W mW) as mW'.
    pose proof (islp_bounded mu hfin W c c0 hW) as lW.
    assert (hw : l2_sub mu G (class W lW))
      by exact (snd (l2_sub_iff mu G _) (tr (Build_LpFun mu 2 W lW; (mW, idpath)))).
    assert (e0 : E (class D IsLp0) = @zero _ (zero_l2 mu)).
    { apply (cond_exp_unique_sets mu hfin G sG sub).
      - exact (snd (l2_sub_iff mu G _)
                 (tr (lpf_zero mu 2; (measurable_real_const (H1 := G) 0, idpath)))).
      - intros A gA. pose proof (sub A gA) as mA.
        change (integral mu (fun x => 0 * rind A x) = integral mu (fun x => D x * rind A x)).
        pose proof (@measurable_rind _ _ X H1 H2 A mA) as mrA.
        rewrite (@integral_scal _ _ X H1 H2 mu _ 0 (rind A) mrA).
        refine (_ @ (hD A gA)^). ring_paths. }
    change (l2_qinner mu (class D IsLp0) (class W lW) = 0).
    rewrite (cond_exp_inner mu G sG sub _ _ hw), e0.
    exact (l2_qinner_zero_l mu _).
  Qed.

  (** * 2. The conditional form of Hoeffding's lemma *)

  Theorem cond_hoeffding (D : X -> R) `{!IsMeasurableMap D} (a b : R) (hab : a < b)
    (hD : forall x, (a ≤ D x) * (D x ≤ b))
    (hs : forall A, G A -> expectation P (fun x => D x * rind A x) = 0)
    (W : X -> R) (mW : @IsMeasurableMap X R G _ W) (c : R)
    (hW : forall x, (0 ≤ W x) * (W x ≤ c)) (lam : R)
    : expectation P (fun x => W x * exp (lam * D x))
      ≤ exp (lam * lam * ((b - a) * (b - a)) / (2 * 4)) * expectation P W.
  Proof.
    pose proof (measurable_of_sub W mW) as mW'.
    set (B := Rabs a + Rabs b).
    assert (bD : forall x, Rabs (D x) ≤ B).
    { intros x. destruct (hD x) as [l u]. unfold B.
      pose proof (Rle_abs b) as rb. pose proof (Rabs_pos a) as ra. pose proof (Rabs_pos b) as rb'.
      pose proof (Rle_abs (- a)) as ra'. rewrite Rabs_Ropp in ra'.
      destruct (Rle_lt_dec 0 (D x)) as [s | s].
      - rewrite (Rabs_pos_eq _ s). linarith.
      - rewrite (Rabs_left _ s). linarith. }
    assert (bW : forall x, Rabs (W x) ≤ Rabs c).
    { intros x. destruct (hW x) as [l u]. rewrite (Rabs_pos_eq _ l).
      exact (Rle_trans _ _ _ u (Rle_abs c)). }
    assert (B0 : 0 ≤ B) by exact (Rplus_le_0_compat _ _ (Rabs_pos a) (Rabs_pos b)).
    pose proof (islp_bounded mu hfin D B B0 bD) as lD.
    pose proof (orthogonal_of_sets D hs W mW (Rabs c) (Rabs_pos c) bW) as orth.
    (* [mW] is measurability for [G]; left in context it misleads instance search. *)
    clear mW.
    pose proof (integrable_between P D a b hD) as iD.
    assert (e0 : expectation P D = 0).
    { rewrite <- (hs ⊤ (@measurable_top X G sG)). apply ap. apply path_forall. intros x.
      rewrite (rind_in ⊤ x tt). ring_paths. }
    assert (a0 : a ≤ 0).
    { rewrite <- e0, <- (expectation_const P a). exact (expectation_mono P _ _ (fun x => fst (hD x))). }
    assert (b0 : 0 ≤ b).
    { rewrite <- e0, <- (expectation_const P b). exact (expectation_mono P _ _ (fun x => snd (hD x))). }
    assert (ba : 0 < b - a) by linarith.
    set (c0 := (b * exp (lam * a) - a * exp (lam * b)) / (b - a)).
    set (c1 := (exp (lam * b) - exp (lam * a)) / (b - a)).
    assert (iW : IsIntegrable mu W) by exact (integrable_bounded P W (Rabs c) bW).
    assert (iDW : IsIntegrable mu (fun x => D x * W x)).
    { refine (integrable_bounded P _ (B * Rabs c) _). intros x. rewrite Rabs_mult.
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rabs_pos _) (bD x))
               (Rmult_le_compat_l _ _ _ B0 (bW x))). }
    assert (iL : IsIntegrable mu (fun x => W x * exp (lam * D x))).
    { refine (integrable_bounded P _ (Rabs c * (exp (lam * a) + exp (lam * b))) _). intros x.
      destruct (hD x) as [l u].
      rewrite Rabs_mult, (Rabs_pos_eq (exp _) (Rlt_le_incl _ _ (exp_pos _))).
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos _)) (bW x))
               (Rmult_le_compat_l _ _ _ (Rabs_pos c) (exp_between lam a b _ l u))). }
    assert (ch : forall x, W x * exp (lam * D x) ≤ c0 * W x + c1 * (D x * W x)).
    { intros x. destruct (hD x) as [l u].
      refine (Rle_trans _ _ _
                (Rmult_le_compat_l _ _ _ (fst (hW x)) (exp_chord lam a b (D x) hab l u)) _).
      assert (z : W x * (((b - D x) * exp (lam * a) + (D x - a) * exp (lam * b)) / (b - a))
                  = c0 * W x + c1 * (D x * W x)).
      { unfold c0, c1. field_paths. exact (Rlt_Req_neq' _ ba). }
      rewrite z. exact (Rle_refl _). }
    refine (Rle_trans _ _ _ (expectation_mono P _ _ ch) _).
    rewrite (expectation_plus P (fun x => c0 * W x) (fun x => c1 * (D x * W x))),
      (expectation_scal P c0 W), (expectation_scal P c1 (fun x => D x * W x)), orth.
    assert (z : c0 * expectation P W + c1 * 0 = c0 * expectation P W) by ring_paths. rewrite z.
    exact (Rmult_le_compat_r _ _ _ (expectation_nonneg P W (fun x => fst (hW x)))
             (hoeffding_chord lam a b hab a0 b0)).
  Qed.

End Difference.
