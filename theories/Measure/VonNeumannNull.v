(** The null sets of von Neumann's density. For finite measures [mu]
    and [nu] on [X], [VonNeumann] gives [g ∈ L²(mu + nu)] with
    [∫ f (1 - g) dnu = ∫ f g dmu] for [f ∈ L²(mu + nu)]. A bounded
    measurable function is in [L²(mu + nu)], as the measure is finite,
    so the identity applies to indicators and to the bounded test
    functions [(1 + g + ⋯ + gⁿ) χ_W]. With [f] the indicator of
    [B = {g ≥ 1}], [mu(B) ≤ ∫_B g dmu = ∫_B (1 - g) dnu ≤ 0]; with the
    indicator of [N = {g < 0}], [nu(N) ≤ ∫_N (1 - g) dnu = ∫_N g dmu ≤ 0].
    Also the bounds on powers and on the partial sums
    [1 + x + ⋯ + xⁿ] for [0 ≤ x ≤ 1] that the test functions need.
    Examples: the partial sums at [x = 0], and their bound.

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the proof of 9.36,
    pp. 272–273, for the two null sets.

    Contents:
    1. Powers and partial sums
    2. Bounded functions in [L²]
    3. The null sets
    4. Examples

    Layer: Measure.
    Dependencies: ExtendedArith, VonNeumann, MeasurePlus, L2Inner,
    LpIntegrable, IntegralLinear, Integrable, IntegralScaling,
    IndicatorReal, MeasurableReal, Measure, MeasurableMap, Borel,
    ExtendedReal, SigmaAlgebra; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Pow, Sum; Hierarchy
    Operations, Notations, Orders, HPropLattice, Subsets; HoTT Basics,
    Types, ExcludedMiddle; Stdlib Setoid, Morphisms, Ring (for
    [ring_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Pow
  Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal Measure MeasurableReal IndicatorReal IntegralScaling Integrable
  IntegralLinear LpIntegrable L2Inner MeasurePlus VonNeumann SimpleFunction.
From Stdlib Require Import Setoid Morphisms Ring.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Powers and partial sums *)

Lemma pow_le_one (x : R) (n : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : pow x n ≤ 1.
Proof. rewrite <- (pow_1_l n). exact (pow_incr x 1 n h0 h1). Qed.

Lemma pow_succ_le (x : R) (n : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1) : pow x (S n) ≤ pow x n.
Proof.
  rewrite pow_S. pose proof (pow_le x n h0) as p.
  pose proof (Rmult_le_compat_r _ _ _ p h1) as q. rewrite Rmult_1_l in q. exact q.
Qed.

Lemma sum_pow_nonneg (x : R) (n : nat) (h0 : 0 ≤ x) : 0 ≤ sum_f_R0 (fun i => pow x i) n.
Proof.
  induction n as [| n IH].
  { change (0 ≤ 0 + pow x 0). pose proof (pow_le x 0 h0). linarith. }
  change (0 ≤ sum_f_R0 (fun i => pow x i) n + pow x (S n)).
  pose proof (pow_le x (S n) h0). linarith.
Qed.

Lemma sum_pow_le (x : R) (n : nat) (h0 : 0 ≤ x) (h1 : x ≤ 1)
  : sum_f_R0 (fun i => pow x i) n ≤ sum_f_R0 (fun i => pow 1 i) n.
Proof.
  induction n as [| n IH].
  { change (0 + pow x 0 ≤ 0 + pow 1 0).
    pose proof (pow_le_one x 0 h0 h1). pose proof (pow_1_l 0). linarith. }
  change (sum_f_R0 (fun i => pow x i) n + pow x (S n)
          ≤ sum_f_R0 (fun i => pow 1 i) n + pow 1 (S n)).
  pose proof (pow_le_one x (S n) h0 h1). pose proof (pow_1_l (S n)). linarith.
Qed.

Section Measurable.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  Lemma measurable_pow_map (f : X -> R) `{!IsMeasurableMap f} (n : nat)
    : IsMeasurableMap (fun x => pow (f x) n).
  Proof.
    induction n as [| n IH]; [exact (measurable_real_const 1) |].
    change (IsMeasurableMap (fun x => f x * pow (f x) n)).
    exact (measurable_real_mult f (fun x => pow (f x) n)).
  Qed.

  Lemma measurable_sum_pow (f : X -> R) `{!IsMeasurableMap f} (n : nat)
    : IsMeasurableMap (fun x => sum_f_R0 (fun i => pow (f x) i) n).
  Proof.
    induction n as [| n IH].
    { pose proof (measurable_pow_map f 0).
      change (IsMeasurableMap (fun x => 0 + pow (f x) 0)).
      exact (measurable_real_plus (fun _ => 0) (fun x => pow (f x) 0)). }
    pose proof (measurable_pow_map f (S n)).
    change (IsMeasurableMap (fun x => sum_f_R0 (fun i => pow (f x) i) n + pow (f x) (S n))).
    exact (measurable_real_plus (fun x => sum_f_R0 (fun i => pow (f x) i) n)
             (fun x => pow (f x) (S n))).
  Qed.

End Measurable.

Section Decomposition.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
    (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty).

  Local Notation rho := (measure_plus mu nu).

  (** * 2. Bounded functions in [L²] *)

  Lemma islp_bounded_top (f : X -> R) `{!IsMeasurableMap f} (c : R) (hf : forall x, Rabs (f x) ≤ c)
    : IsLp rho 2 f.
  Proof.
    pose proof (integrable_rind rho ⊤ measurable_top (measure_plus_finite mu nu hmu hnu)) as i1.
    pose proof (integrable_scal rho (c * c) (rind ⊤) (IsIntegrable0 := i1)) as ic.
    assert (sq : IsIntegrable rho (fun x => f x * f x)).
    { refine (@integrable_dominated _ _ _ _ rho (fun x => f x * f x) (fun x => c * c * rind ⊤ x)
                (measurable_real_mult f f) ic (fun x => _)).
      rewrite (rind_in ⊤ x tt), Rabs_mult.
      pose proof (hf x) as b. pose proof (Rabs_pos (f x)) as p.
      refine (Rle_trans _ (Rabs (f x) * c) _ (Rmult_le_compat_l _ _ _ p b) _).
      refine (Rle_trans _ (c * c) _ (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ p b) b) _).
      rewrite Rmult_1_r. exact (Rle_abs _). }
    exact (islp_two_of_square rho f).
  Qed.

  Lemma islp_rind_rho (A : X -> HProp) (mA : is_measurable A) : IsLp rho 2 (rind A).
  Proof.
    pose proof (measurable_rind A mA) as m.
    refine (islp_bounded_top _ 1 (fun x => _)).
    rewrite (Rabs_pos_eq _ (rind_nonneg A x)). exact (rind_le_one A x).
  Qed.

  Section Density.

  Context (g : X -> R) (lg : IsLp rho 2 g)
    (hg : forall f : X -> R, IsLp rho 2 f -> integral nu f = integral rho (fun x => f x * g x)).

  Lemma integrable_mu_test (f : X -> R) `{!IsLp rho 2 f}
    : IsIntegrable mu (fun x => f x * g x).
  Proof.
    pose proof (integrable_mult_l2 rho f g (IsLp1 := lg)). exact (integrable_plus_l mu nu _).
  Qed.

  Lemma integrable_nu_test (f : X -> R) `{!IsLp rho 2 f}
    : IsIntegrable nu (fun x => f x * (1 - g x)).
  Proof.
    pose proof (integrable_mult_l2 rho f g (IsLp1 := lg)) as i1.
    pose proof (integrable_of_l2 mu nu hmu hnu f) as i2.
    pose proof (integrable_plus rho f (fun x => - (f x * g x))) as i3.
    assert (e : forall x, f x + - (f x * g x) = f x * (1 - g x)) by (intros x; ring_paths).
    pose proof (integrable_ext rho _ _ e (IsIntegrable0 := i3)) as i4.
    exact (integrable_plus_r mu nu _ (IsIntegrable0 := i4)).
  Qed.

  (** * 3. The null sets *)

  Definition vn_big : X -> HProp := Subsets.complement (level_lt g 1).
  Definition vn_neg : X -> HProp := level_lt g 0.

  Lemma measurable_vn_big : is_measurable vn_big.
  Proof.
    pose proof lg as [mg _].
    exact (measurable_complement_of _ _ (measurable_real_lt g 1) (fun x => (idmap, idmap))).
  Qed.

  Lemma measurable_vn_neg : is_measurable vn_neg.
  Proof.
    pose proof lg as [mg _].
    exact (measurable_real_lt g 0).
  Qed.

  Lemma finite_sub (m : (X -> HProp) -> ennreal) `{!IsMeasure m} (hm : m ⊤ <> infty)
    (A : X -> HProp) (mA : is_measurable A)
    : m A <> infty.
  Proof. exact (finite_le _ _ (emeasure_mono m A ⊤ mA measurable_top (fun _ _ => tt)) hm). Qed.

  Lemma to_real_le_zero (a : ennreal) (fa : a <> infty) (l : to_real a ≤ 0) : a = 0.
  Proof.
    rewrite <- (of_real_to_real a fa).
    rewrite (Rle_antisym _ _ l (to_real_nonneg a)). exact of_real_zero.
  Qed.

  Theorem vn_big_null : mu vn_big = 0.
  Proof.
    pose proof (islp_rind_rho vn_big measurable_vn_big).
    pose proof (integrable_mu_test (rind vn_big)). pose proof (integrable_nu_test (rind vn_big)).
    pose proof (integrable_rind mu vn_big measurable_vn_big
                  (finite_sub mu hmu vn_big measurable_vn_big)).
    pose proof (vn_identity mu nu hmu hnu g (IsLp0 := lg) hg (rind vn_big)) as e.
    assert (l1 : integral nu (fun x => rind vn_big x * (1 - g x)) ≤ 0).
    { rewrite <- (integral_zero nu).
      refine (integral_mono nu _ _ (fun x => _)).
      destruct (LEM (vn_big x) _) as [b | b].
      - rewrite (rind_in _ x b). destruct (Rle_lt_dec 1 (g x)) as [l | l]; [linarith |].
        destruct (b l).
      - rewrite (rind_out _ x b). linarith. }
    assert (l2 : to_real (mu vn_big) ≤ integral mu (fun x => rind vn_big x * g x)).
    { rewrite <- (integral_rind mu vn_big measurable_vn_big).
      refine (integral_mono mu _ _ (fun x => _)).
      destruct (LEM (vn_big x) _) as [b | b].
      - rewrite (rind_in _ x b). destruct (Rle_lt_dec 1 (g x)) as [l | l]; [linarith |].
        destruct (b l).
      - rewrite (rind_out _ x b). linarith. }
    refine (to_real_le_zero _ _ _).
    - exact (finite_sub mu hmu vn_big measurable_vn_big).
    - linarith.
  Qed.

  Theorem vn_neg_null : nu vn_neg = 0.
  Proof.
    pose proof (islp_rind_rho vn_neg measurable_vn_neg).
    pose proof (integrable_mu_test (rind vn_neg)). pose proof (integrable_nu_test (rind vn_neg)).
    pose proof (integrable_rind nu vn_neg measurable_vn_neg
                  (finite_sub nu hnu vn_neg measurable_vn_neg)).
    pose proof (vn_identity mu nu hmu hnu g (IsLp0 := lg) hg (rind vn_neg)) as e.
    assert (l1 : integral mu (fun x => rind vn_neg x * g x) ≤ 0).
    { rewrite <- (integral_zero mu).
      refine (integral_mono mu _ _ (fun x => _)).
      destruct (LEM (vn_neg x) _) as [b | b].
      - rewrite (rind_in _ x b). change (g x < 0) in b. linarith.
      - rewrite (rind_out _ x b). linarith. }
    assert (l2 : to_real (nu vn_neg) ≤ integral nu (fun x => rind vn_neg x * (1 - g x))).
    { rewrite <- (integral_rind nu vn_neg measurable_vn_neg).
      refine (integral_mono nu _ _ (fun x => _)).
      destruct (LEM (vn_neg x) _) as [b | b].
      - rewrite (rind_in _ x b). change (g x < 0) in b. linarith.
      - rewrite (rind_out _ x b). linarith. }
    refine (to_real_le_zero _ _ _).
    - exact (finite_sub nu hnu vn_neg measurable_vn_neg).
    - linarith.
  Qed.

  End Density.

End Decomposition.

(** * 4. Examples *)

Example sum_pow_at_zero : sum_f_R0 (fun i => pow 0 i) 0 = 1.
Proof. change (0 + pow 0 0 = 1). rewrite pow_0. ring_paths. Qed.

Example test_bound_at_zero (n : nat)
  : sum_f_R0 (fun i => pow 0 i) n ≤ sum_f_R0 (fun i => pow 1 i) n
  := sum_pow_le 0 n (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1).
