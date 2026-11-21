(** Integrals of integrable functions over sets. The integrals of two
    integrable functions over a measurable set [A], [∫ f 1_A] and
    [∫ g 1_A], differ by at most [∫ |f - g|], so a sequence converging
    in [L¹] has converging integrals over every set. For a σ-algebra
    [G] inside the ambient one, an integrable [G]-measurable function
    whose integrals over the sets of [G] are non-negative is
    non-negative almost everywhere, since the set where it is negative
    is in [G]; two such functions with the same integrals over the sets
    of [G] agree almost everywhere.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([is_conditional_expectation_unique],
    [is_conditional_expectation_ale]; the module names no author; IBM's
    FormalML project).
    Changes: real-valued integrable functions over any
    [[0, ∞]]-valued measure, the integral over a set as the integral of
    the product with its indicator.

    Contents:
    1. Integrals over a set
    2. Functions determined by their integrals over the sets of [G]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`is_conditional_expectation_unique`, `is_conditional_expectation_ale`,
    lines 482-535 and 1459-1470 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable IntegralLinear IntegralAE LpIntegrable IndicatorReal
  DominatedConvergence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section IntegrableSets.

  (** * 1. Integrals over a set *)

  Lemma abs_mult_rind_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (y : R) (A : X -> HProp) (x : X) : Rabs (y * rind A x) ≤ Rabs y.
  Proof.
    rewrite Rabs_mult, (Rabs_pos_eq _ (rind_nonneg A x)). destruct (LEM (A x) _) as [a | n].
    - rewrite (rind_in A x a). assert (e : Rabs y * 1 = Rabs y) by cring_paths. rewrite e.
      exact (Rle_refl _).
    - rewrite (rind_out A x n). assert (e : Rabs y * 0 = 0) by cring_paths. rewrite e.
      exact (Rabs_pos _).
  Qed.

  Lemma integrable_mult_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (f : X -> R) `{!IsIntegrable mu f} (A : X -> HProp)
    (mA : is_measurable A) : IsIntegrable mu (fun x => f x * rind A x).
  Proof.
    pose proof (measurable_rind A mA).
    exact (integrable_dominated mu _ f (fun x => abs_mult_rind_le (f x) A x)).
  Qed.

  Lemma set_integral_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    (A : X -> HProp) (mA : is_measurable A)
    : Rabs (integral mu (fun x => f x * rind A x) - integral mu (fun x => g x * rind A x))
      ≤ integral mu (fun x => Rabs (f x - g x)).
  Proof.
    pose proof (integrable_mult_rind mu f A mA). pose proof (integrable_mult_rind mu g A mA).
    rewrite <- (integral_minus mu (fun x => f x * rind A x) (fun x => g x * rind A x)).
    refine (Rle_trans _ _ _ (integral_abs_le mu _) _).
    apply integral_mono; [exact _ | exact _ | exact _ |]. intros x.
    assert (e : f x * rind A x - g x * rind A x = (f x - g x) * rind A x) by cring_paths.
    rewrite e. exact (abs_mult_rind_le _ A x).
  Qed.

  Theorem set_integral_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (u : nat -> X -> R) `{hu : forall n, IsIntegrable mu (u n)}
    (f : X -> R) `{!IsIntegrable mu f}
    (c : Un_cv (fun n => integral mu (fun x => Rabs (u n x - f x))) 0)
    (A : X -> HProp) (mA : is_measurable A)
    : Un_cv (fun n => integral mu (fun x => u n x * rind A x)) (integral mu (fun x => f x * rind A x)).
  Proof.
    intros eps he. pose proof (c eps he) as t. strip_truncations. destruct t as [N hN].
    refine (tr (N; fun n hn => _)). pose proof (hN n hn) as q. unfold Rdist in q |- *.
    pose proof (set_integral_dist mu (u n) f A mA) as d.
    pose proof (Rle_abs (integral mu (fun x => Rabs (u n x - f x)) - 0)). linarith.
  Qed.

  (** * 2. Functions determined by their integrals over the sets of [G] *)

  Theorem ae_nonneg_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (h : X -> R) `{!IsIntegrable mu h} (mh : @IsMeasurableMap X R G _ h)
    (p : forall A (gA : G A), 0 ≤ integral mu (fun x => h x * rind A x))
    : ae mu (fun x => 0 ≤ h x).
  Proof.
    pose (A := level_lt h 0). pose (gA := @measurable_real_lt X G sG h _ _ mh 0 : G A).
    pose proof (p A gA) as q. pose proof (integrable_mult_rind mu h A (sub A gA)).
    pose (k := fun x => - (h x * rind A x)).
    assert (nn : forall x, 0 ≤ k x).
    { intros x. unfold k. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). assert (e : - (h x * 1) = - h x) by cring_paths. rewrite e.
        change (h x < 0) in a. linarith.
      - rewrite (rind_out A x n). assert (e : - (h x * 0) = 0) by cring_paths. rewrite e.
        exact (Rle_refl 0). }
    assert (z : lp_integral mu 1 k = 0).
    { rewrite lp_integral_one, (path_forall _ _ (fun x => Rabs_pos_eq _ (nn x))).
      pose proof (integral_nonneg mu k nn) as r. unfold k in r |- *. rewrite integral_opp in r |- *.
      apply Rle_antisym; linarith. }
    refine (ae_mono mu _ _ _ (ae_zero_of_lp_integral mu 1 Rlt_0_1 k z)). intros x e.
    destruct (Rle_lt_dec 0 (h x)) as [l | l]; [exact l |].
    unfold k in e. rewrite (rind_in A x l) in e.
    assert (e1 : - (h x * 1) = - h x) by cring_paths. rewrite e1 in e.
    assert (r : - h x ≤ 0) by (rewrite e; exact (Rle_refl 0)). linarith.
  Qed.

  Theorem ae_eq_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (h k : X -> R) `{!IsIntegrable mu h} `{!IsIntegrable mu k}
    (mh : @IsMeasurableMap X R G _ h) (mk : @IsMeasurableMap X R G _ k)
    (p : forall A (gA : G A), integral mu (fun x => h x * rind A x) = integral mu (fun x => k x * rind A x))
    : ae_eq mu h k.
  Proof.
    assert (side : forall a b : X -> R, IsIntegrable mu a -> IsIntegrable mu b
      -> @IsMeasurableMap X R G _ a -> @IsMeasurableMap X R G _ b
      -> (forall A (gA : G A),
            integral mu (fun x => a x * rind A x) = integral mu (fun x => b x * rind A x))
      -> ae mu (fun x => 0 ≤ a x - b x)).
    { intros a b ia ib ma mb q.
      refine (ae_nonneg_of_sets mu G sG sub (fun x => a x - b x)
                (measurable_real_plus (H := G) a (fun x => - b x)
                   (IsMeasurableMap1 := measurable_real_opp (H := G) b)) _).
      intros A gA. pose proof (integrable_mult_rind mu a A (sub A gA)).
      pose proof (integrable_mult_rind mu b A (sub A gA)).
      rewrite (path_forall _ _ (fun x => (ltac:(cring_paths)
                 : (a x - b x) * rind A x = a x * rind A x - b x * rind A x))).
      rewrite (integral_minus mu (fun x => a x * rind A x) (fun x => b x * rind A x)), (q A gA).
      rewrite (Rplus_opp_r _). exact (Rle_refl 0). }
    pose proof (side h k _ _ mh mk p) as a. pose proof (side k h _ _ mk mh (fun A gA => (p A gA)^)) as b.
    refine (ae_mono mu _ _ _ (ae_and mu _ _ a b)). intros x [l l1]. apply Rle_antisym; linarith.
  Qed.

End IntegrableSets.
