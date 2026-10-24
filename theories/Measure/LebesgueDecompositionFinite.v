(** The Lebesgue decomposition of a finite measure against a finite
    measure, by von Neumann's proof. [VonNeumann] gives [g] with
    [∫ f (1 - g) dnu = ∫ f g dmu] for [f ∈ L²(mu + nu)], and
    [VonNeumannNull] gives [mu(B) = 0] for [B = {g ≥ 1}] and
    [nu(N) = 0] for [N = {g < 0}]. On a measurable [W] where
    [0 ≤ g < 1], the test functions [(1 + g + ⋯ + gⁿ) χ_W] give
    [∫_W (1 - gⁿ⁺¹) dnu = ∫_W (g + ⋯ + gⁿ⁺¹) dmu]; the integrands
    increase, to [χ_W] and to [g / (1 - g) χ_W], so monotone
    convergence on both sides gives [nu(W) = ∫_W g / (1 - g) dmu]. So
    [nu(U) = ∫_U h dmu + nu(U ∩ B)] with [h = g / (1 - g)] on
    [{0 ≤ g < 1}] and [0] elsewhere, and [mu(B) = 0]. Axler moves [g]
    into [[0, 1)] using [nu ≪ mu]; keeping [{g ≥ 1}] gives the
    decomposition as well, as in Rudin's proof (6.10). Examples: the
    ratio and the left-hand integrand at [g = 0].

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the proof of 9.36,
    pp. 272–273, and 9.35 (the Lebesgue decomposition), p. 271, for the
    statements; Rudin, *Real and Complex Analysis*, Theorem 6.10, from
    memory and not read, for keeping [{g ≥ 1}].

    Contents:
    1. The density on [{0 ≤ g < 1}]
    2. The decomposition
    3. Examples

    Layer: Measure.
    Dependencies: VonNeumannNull, VonNeumann, MeasurePlus, WithDensity,
    ExtendedIncreasing, MeasurableLimit, L2Inner, LpIntegrable,
    IntegralLinear, Integrable, IntegralAdditive, Integral,
    IntegralScaling, IndicatorReal, MeasurableReal, MeasurableExtended,
    Measure, MeasurableMap, Borel, ExtendedSeries, ExtendedSup,
    ExtendedReal, SigmaAlgebra; Analysis Sequences, Series,
    LimitAlgebra, PowLimit, GeometricSeries; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, Pow, Sum;
    Hierarchy Operations, Notations, Orders, HPropLattice, Subsets,
    Projective; HoTT Basics, Types, Truncations, ExcludedMiddle; Stdlib
    Setoid, Morphisms, Ring (for [ring_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Pow Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series LimitAlgebra PowLimit GeometricSeries.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries Measure MeasurableReal IndicatorReal IntegralScaling Integral
  IntegralAdditive Integrable IntegralLinear LpIntegrable L2Inner MeasurableLimit
  ExtendedIncreasing WithDensity MeasurePlus VonNeumann MeasurableExtended VonNeumannNull.
From Stdlib Require Import Setoid Morphisms Ring.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.


Section Decomposition.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
    (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty).

  Local Notation rho := (measure_plus mu nu).

  Section Density.

  Context (g : X -> R) (lg : IsLp rho 2 g)
    (hg : forall f : X -> R, IsLp rho 2 f -> integral nu f = integral rho (fun x => f x * g x)).

  Local Notation islp_bounded_top := (islp_bounded_top mu nu hmu hnu).
  Local Notation integrable_mu_test := (integrable_mu_test mu nu g lg).
  Local Notation integrable_nu_test := (integrable_nu_test mu nu hmu hnu g lg).
  Local Notation vn_big := (vn_big g).
  Local Notation vn_neg := (vn_neg g).
  Local Notation measurable_vn_big := (measurable_vn_big mu nu g lg).
  Local Notation measurable_vn_neg := (measurable_vn_neg mu nu g lg).
  Local Notation vn_neg_null := (vn_neg_null mu nu hmu hnu g lg hg).

  (** * 1. The density on [{0 ≤ g < 1}] *)

  Definition vn_ratio (x : X) : R := g x * / (1 - g x).

  Section OnSet.

  Context (W : X -> HProp) (mW : is_measurable W) (hW : forall x, W x -> (0 ≤ g x) * (g x < 1)).

  Definition vn_test (n : nat) (x : X) : R := sum_f_R0 (fun i => pow (g x) i) n * rind W x.
  Definition vn_left (n : nat) (x : X) : R := (1 - pow (g x) (S n)) * rind W x.
  Definition vn_right (n : nat) (x : X) : R := g x * sum_f_R0 (fun i => pow (g x) i) n * rind W x.

  Lemma islp_vn_test (n : nat) : IsLp rho 2 (vn_test n).
  Proof.
    pose proof lg as [mg _].
    pose proof (measurable_sum_pow g n) as m1. pose proof (measurable_rind W mW) as m2.
    pose proof (measurable_real_mult _ _ (IsMeasurableMap0 := m1) (IsMeasurableMap1 := m2)) as m.
    refine (islp_bounded_top _ (sum_f_R0 (fun i => pow 1 i) n) (fun x => _)).
    pose proof (sum_pow_nonneg 1 n (Rlt_le_incl _ _ Rlt_0_1)) as p1.
    unfold vn_test. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w), Rmult_1_r. destruct (hW x w) as [g0 g1].
      rewrite (Rabs_pos_eq _ (sum_pow_nonneg _ n g0)).
      exact (sum_pow_le _ n g0 (Rlt_le_incl _ _ g1)).
    - rewrite (rind_out W x w).
      assert (q : sum_f_R0 (fun i => pow (g x) i) n * 0 = 0) by ring_paths.
      rewrite q, (Rabs_pos_eq 0 (Rle_refl 0)). exact p1.
  Qed.

  Lemma vn_test_left (n : nat) (x : X) : vn_test n x * (1 - g x) = vn_left n x.
  Proof.
    unfold vn_test, vn_left. pose proof (GP_finite (g x) n) as e.
    transitivity (- (sum_f_R0 (fun i => pow (g x) i) n * (g x - 1)) * rind W x); [ring_paths |].
    rewrite e. ring_paths.
  Qed.

  Lemma vn_test_right (n : nat) (x : X) : vn_test n x * g x = vn_right n x.
  Proof. unfold vn_test, vn_right. ring_paths. Qed.

  Lemma integrable_vn_left (n : nat) : IsIntegrable nu (vn_left n).
  Proof.
    pose proof (integrable_nu_test (vn_test n) (IsLp0 := islp_vn_test n)) as i.
    exact (integrable_ext nu _ _ (vn_test_left n) (IsIntegrable0 := i)).
  Qed.

  Lemma integrable_vn_right (n : nat) : IsIntegrable mu (vn_right n).
  Proof.
    pose proof (integrable_mu_test (vn_test n) (IsLp0 := islp_vn_test n)) as i.
    exact (integrable_ext mu _ _ (vn_test_right n) (IsIntegrable0 := i)).
  Qed.

  Lemma vn_left_nonneg (n : nat) (x : X) : 0 ≤ vn_left n x.
  Proof.
    unfold vn_left. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w). destruct (hW x w) as [g0 g1].
      pose proof (pow_le_one (g x) (S n) g0 (Rlt_le_incl _ _ g1)). linarith.
    - rewrite (rind_out W x w). linarith.
  Qed.

  Lemma vn_right_nonneg (n : nat) (x : X) : 0 ≤ vn_right n x.
  Proof.
    unfold vn_right. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w), Rmult_1_r. destruct (hW x w) as [g0 g1].
      exact (Rmult_le_pos _ _ g0 (sum_pow_nonneg _ n g0)).
    - rewrite (rind_out W x w). linarith.
  Qed.

  Lemma vn_left_succ (n : nat) (x : X) : vn_left n x ≤ vn_left (S n) x.
  Proof.
    unfold vn_left. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w). destruct (hW x w) as [g0 g1].
      pose proof (pow_succ_le (g x) (S n) g0 (Rlt_le_incl _ _ g1)). linarith.
    - rewrite (rind_out W x w). linarith.
  Qed.

  Lemma vn_right_succ (n : nat) (x : X) : vn_right n x ≤ vn_right (S n) x.
  Proof.
    unfold vn_right. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w). destruct (hW x w) as [g0 g1].
      change (g x * sum_f_R0 (fun i => pow (g x) i) n * 1
              ≤ g x * (sum_f_R0 (fun i => pow (g x) i) n + pow (g x) (S n)) * 1).
      pose proof (Rmult_le_pos _ _ g0 (pow_le (g x) (S n) g0)). linarith.
    - rewrite (rind_out W x w). linarith.
  Qed.

  Lemma vn_left_cv (x : X) : Un_cv (fun n => vn_left n x) (rind W x).
  Proof.
    unfold vn_left. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w). destruct (hW x w) as [g0 g1].
      assert (a : Rabs (g x) < 1) by (rewrite (Rabs_pos_eq _ g0); exact g1).
      refine (Un_cv_ext (fun n => 1 - pow (g x) (S n)) (fun n => (1 - pow (g x) (S n)) * 1) _
                (fun n => ltac:(ring_paths)) _).
      refine (transport (fun w => Un_cv _ w) _
                (CV_minus (fun _ => 1) _ 1 0 (Un_cv_const 1)
                   (Un_cv_shift_S _ 0 (pow_lt_1_zero (g x) a)))).
      ring_paths.
    - rewrite (rind_out W x w).
      exact (Un_cv_ext (fun _ => 0) (fun n => (1 - pow (g x) (S n)) * 0) _
               (fun n => ltac:(ring_paths)) (Un_cv_const 0)).
  Qed.

  Lemma vn_right_cv (x : X) : Un_cv (fun n => vn_right n x) (vn_ratio x * rind W x).
  Proof.
    unfold vn_right, vn_ratio. destruct (LEM (W x) _) as [w | w].
    - rewrite (rind_in W x w). destruct (hW x w) as [g0 g1].
      assert (a : Rabs (g x) < 1) by (rewrite (Rabs_pos_eq _ g0); exact g1).
      refine (Un_cv_ext (fun n => g x * sum_f_R0 (fun i => pow (g x) i) n)
                (fun n => g x * sum_f_R0 (fun i => pow (g x) i) n * 1) _
                (fun n => ltac:(ring_paths)) _).
      refine (transport (fun w => Un_cv _ w) _ (CV_scal (g x) _ _ (GP_infinite (g x) a))).
      ring_paths.
    - rewrite (rind_out W x w).
      refine (Un_cv_ext (fun _ => 0) (fun n => g x * sum_f_R0 (fun i => pow (g x) i) n * 0) _
                (fun n => ltac:(ring_paths)) _).
      refine (transport (fun w => Un_cv _ w) _ (Un_cv_const 0)). ring_paths.
  Qed.

  Lemma vn_left_right (n : nat)
    : lintegral nu (fun x => of_real (vn_left n x)) = lintegral mu (fun x => of_real (vn_right n x)).
  Proof.
    rewrite (lintegral_integral nu (vn_left n) (vn_left_nonneg n) (IsIntegrable0 := integrable_vn_left n)),
      (lintegral_integral mu (vn_right n) (vn_right_nonneg n) (IsIntegrable0 := integrable_vn_right n)).
    apply ap.
    rewrite <- (path_forall _ _ (vn_test_left n)), <- (path_forall _ _ (vn_test_right n)).
    exact (vn_identity mu nu hmu hnu g (IsLp0 := lg) hg (vn_test n) (IsLp1 := islp_vn_test n)).
  Qed.

  Theorem vn_density_on : nu W = lintegral mu (fun x => of_real (vn_ratio x * rind W x)).
  Proof.
    assert (ml : forall n, IsMeasurableMap (fun x => of_real (vn_left n x))).
    { intros n. pose proof (integrable_vn_left n) as [m _]. exact (measurable_of_real _). }
    assert (mr : forall n, IsMeasurableMap (fun x => of_real (vn_right n x))).
    { intros n. pose proof (integrable_vn_right n) as [m _]. exact (measurable_of_real _). }
    rewrite <- (lintegral_rind nu W mW).
    transitivity (lintegral nu (fun x => sup_seq (fun n => of_real (vn_left n x)))).
    { apply (ap (lintegral nu)). apply path_forall. intros x.
      exact (sup_seq_of_is_sup _ _ (is_sup_of_real_cv _ (fun n => vn_left_nonneg n x)
                                      (fun n => vn_left_succ n x) _ (vn_left_cv x)))^. }
    rewrite (lintegral_sup_seq nu (fun n x => of_real (vn_left n x)) ml
               (fun n x => of_real_le _ _ (vn_left_succ n x))).
    rewrite (path_forall _ _ vn_left_right).
    rewrite <- (lintegral_sup_seq mu (fun n x => of_real (vn_right n x)) mr
                  (fun n x => of_real_le _ _ (vn_right_succ n x))).
    apply (ap (lintegral mu)). apply path_forall. intros x.
    exact (sup_seq_of_is_sup _ _ (is_sup_of_real_cv _ (fun n => vn_right_nonneg n x)
                                    (fun n => vn_right_succ n x) _ (vn_right_cv x))).
  Qed.

  End OnSet.

  (** * 2. The decomposition *)

  Definition vn_set : X -> HProp := Subsets.complement vn_big ⊓ Subsets.complement vn_neg.

  Definition vn_h (x : X) : R := vn_ratio x * rind vn_set x.

  Lemma measurable_vn_set : is_measurable vn_set.
  Proof.
    exact (measurable_meet _ _ (measurable_compl _ measurable_vn_big)
             (measurable_compl _ measurable_vn_neg)).
  Qed.

  Lemma vn_set_range (x : X) (w : vn_set x) : (0 ≤ g x) * (g x < 1).
  Proof.
    destruct w as [nb nn]. split.
    - destruct (Rle_lt_dec 0 (g x)) as [l | l]; [exact l | destruct (nn l)].
    - destruct (Rle_lt_dec 1 (g x)) as [l | l]; [| exact l].
      destruct (nb (fun lt => Rlt_not_le _ _ lt l)).
  Qed.

  Lemma measurable_vn_h : IsMeasurableMap vn_h.
  Proof.
    assert (m : forall n, IsMeasurableMap (vn_right vn_set n)).
    { intros n. destruct (integrable_vn_right vn_set measurable_vn_set vn_set_range n) as [m _].
      exact m. }
    exact (measurable_real_lim (vn_right vn_set) m vn_h (vn_right_cv vn_set vn_set_range)).
  Qed.

  Lemma vn_h_nonneg (x : X) : 0 ≤ vn_h x.
  Proof.
    unfold vn_h, vn_ratio. destruct (LEM (vn_set x) _) as [w | w].
    - rewrite (rind_in _ x w), Rmult_1_r. destruct (vn_set_range x w) as [g0 g1].
      refine (Rmult_le_pos _ _ g0 (Rlt_le_incl _ _ (Rinv_pos _ _))). linarith.
    - rewrite (rind_out _ x w). linarith.
  Qed.

  Theorem vn_decomposition (U : X -> HProp) (mU : is_measurable U)
    : nu U = with_density mu vn_h U + nu (U ⊓ vn_big).
  Proof.
    set (V := U ⊓ Subsets.complement vn_big).
    assert (mV : is_measurable V)
      by exact (measurable_meet _ _ mU (measurable_compl _ measurable_vn_big)).
    set (W := V ⊓ Subsets.complement vn_neg).
    assert (mW : is_measurable W)
      by exact (measurable_meet _ _ mV (measurable_compl _ measurable_vn_neg)).
    assert (hW : forall x, W x -> (0 ≤ g x) * (g x < 1)).
    { intros x [[_ nb] nn]. exact (vn_set_range x (nb, nn)). }
    assert (z : nu (V ⊓ vn_neg) = 0).
    { apply le_zero_eq. rewrite <- vn_neg_null.
      exact (emeasure_mono nu _ _ (measurable_meet _ _ mV measurable_vn_neg) measurable_vn_neg
               (fun x p => snd p)). }
    rewrite (emeasure_split nu U vn_big mU measurable_vn_big), ennreal_plus_comm.
    apply (ap (fun t => t + _)).
    change (nu V = with_density mu vn_h U).
    rewrite (emeasure_split nu V vn_neg mV measurable_vn_neg), z, ennreal_plus_zero_l.
    change (nu W = with_density mu vn_h U).
    rewrite (vn_density_on W mW hW). unfold with_density.
    apply (ap (lintegral mu)). apply path_forall. intros x. apply ap.
    unfold vn_h. transitivity (vn_ratio x * (rind vn_set x * rind U x)); [| ring_paths].
    apply ap. destruct (LEM (U x) _) as [u | u].
    - rewrite (rind_in U x u). destruct (LEM (vn_set x) _) as [w | w].
      + rewrite (rind_in vn_set x w), (rind_in W x ((u, fst w), snd w)). ring_paths.
      + rewrite (rind_out vn_set x w), (rind_out W x (fun p => w (snd (fst p), snd p))).
        ring_paths.
    - rewrite (rind_out U x u), (rind_out W x (fun p => u (fst (fst p)))). ring_paths.
  Qed.

  End Density.

  Theorem lebesgue_decomposition_finite `{HasTrChoice 0 nat}
    : merely {B : X -> HProp & {h : X -> R & (is_measurable B * (mu B = 0) * IsMeasurableMap h
        * (forall x, 0 ≤ h x)
        * (forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy))%type}}.
  Proof.
    pose proof (vn_density mu nu hmu hnu) as d. strip_truncations. destruct d as [g [lg hg]].
    apply tr. exists (vn_big g), (vn_h g).
    exact (measurable_vn_big mu nu g lg, vn_big_null mu nu hmu hnu g lg hg, measurable_vn_h g lg, vn_h_nonneg g,
           vn_decomposition g lg hg).
  Qed.

End Decomposition.


(** * 3. Examples *)

Example vn_ratio_zero `{Univalence} `{ExcludedMiddle} {X : Type} (x : X)
  : vn_ratio (fun _ : X => 0) x = 0.
Proof. unfold vn_ratio. ring_paths. Qed.

Example vn_left_zero `{Univalence} `{ExcludedMiddle} {X : Type} (W : X -> HProp) (n : nat) (x : X)
  : vn_left (fun _ : X => 0) W n x = rind W x.
Proof. unfold vn_left. rewrite pow_S. ring_paths. Qed.
