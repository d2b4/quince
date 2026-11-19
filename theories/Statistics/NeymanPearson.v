(** The Neyman–Pearson lemma: the likelihood-ratio test is most
    powerful. Two laws [P₀], [P₁] have densities [p₀], [p₁] over a
    measure [μ]. A test ([IsTest]) is a measurable map [φ] into
    [[0, 1]], the probability of rejecting [P₀]; its level is
    [E_{P₀} φ = ∫ φ p₀] and its power [E_{P₁} φ = ∫ φ p₁]. For [c] and
    [γ ∈ [0, 1]] the Neyman–Pearson test [δ] ([np_test]) rejects where
    [p₁ > c p₀], rejects with probability [γ] where [p₁ = c p₀], and
    accepts where [p₁ < c p₀]; it reads the sign of [p₁ - c p₀]
    ([np_gap]).

    For every test [φ], [(δ - φ)(p₁ - c p₀) ≥ 0] pointwise
    ([np_pointwise]): where [p₁ > c p₀], [δ = 1 ≥ φ]; where
    [p₁ < c p₀], [δ = 0 ≤ φ]. Integrating, [∫ (δ - φ) p₁ ≥
    c ∫ (δ - φ) p₀], so for [c ≥ 0] a test of level at most [δ]'s has
    power at most [δ]'s ([neyman_pearson]). That every level
    [α ∈ ]0, 1[] is reached by some [δ] is Statistics/NeymanPearsonLevel.

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Theorem 7.1 (p. 518), part (ii), read for the
    statement, whose proof the PDF leaves blank; the proof is the
    pointwise argument above. Part (iii), that a test as powerful as
    [δ] agrees with it almost everywhere off the tie set, is
    Statistics/NeymanPearsonUnique; densities for two arbitrary laws are
    Statistics/NeymanPearsonLaws.

    Contents:
    1. Tests and the Neyman–Pearson test
    2. The pointwise inequality
    3. The Neyman–Pearson test is most powerful

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal SimpleStandard.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section NeymanPearson.

  (** * 1. Tests and the Neyman–Pearson test *)

  (** A test: a measurable map into [[0, 1]]. *)
  Definition IsTest `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (phi : X -> R) : Type
    := IsMeasurableMap phi * forall x, (0 ≤ phi x) * (phi x ≤ 1).

  Example istest_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (phi : X -> R)
    : IsTest phi = prod (IsMeasurableMap phi) (forall x, prod (0 ≤ phi x) (phi x ≤ 1))
    := idpath.

  (** [p₁ - c p₀], whose sign the test reads. *)
  Definition np_gap {X : Type} (p0 p1 : X -> R) (c : R) (x : X) : R := p1 x - c * p0 x.

  Definition np_reject
      {X : Type} (p0 p1 : X -> R) (c : R) : X -> HProp := level_gt (np_gap p0 p1 c) 0.

  Definition np_tie `{ua : Univalence}
      {X : Type} (p0 p1 : X -> R)
      (c : R) : X -> HProp := fun x => Build_HProp (np_gap p0 p1 c x = 0).

  Definition np_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (p0 p1 : X -> R) (c gam : R) (x : X) : R
    := rind (np_reject p0 p1 c) x + gam * rind (np_tie p0 p1 c) x.

  Example np_test_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (p0 p1 : X -> R) (c gam : R) (x : X)
    : np_test p0 p1 c gam x = rind (level_gt (fun y => p1 y - c * p0 y) 0) x
        + gam * rind (fun y => Build_HProp (p1 y - c * p0 y = 0)) x := idpath.

  Lemma measurable_np_reject `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (c : R) : is_measurable (np_reject p0 p1 c).
  Proof. exact (measurable_real_gt (np_gap p0 p1 c) 0). Qed.

  Lemma measurable_np_tie `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (c : R) : is_measurable (np_tie p0 p1 c).
  Proof. exact (measurable_real_eq (np_gap p0 p1 c) 0). Qed.

  Lemma np_test_is_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (c gam : R) (hg : 0 ≤ gam) (hg1 : gam ≤ 1) : IsTest (np_test p0 p1 c gam).
  Proof.
    split.
    { pose proof (measurable_rind _ (measurable_np_reject mu p0 p1 c)).
      pose proof (measurable_rind _ (measurable_np_tie mu p0 p1 c)). unfold np_test. exact _. }
    intros x. unfold np_test.
    destruct (LEM (np_reject p0 p1 c x) _) as [r | r]; destruct (LEM (np_tie p0 p1 c x) _) as [t | t].
    - change (0 < (np_gap p0 p1) c x) in r. change (np_gap p0 p1 c x = 0) in t. rewrite t in r.
      elim (Rlt_irrefl _ r).
    - rewrite (rind_in _ x r), (rind_out _ x t). split; linarith.
    - rewrite (rind_out _ x r), (rind_in _ x t). split; linarith.
    - rewrite (rind_out _ x r), (rind_out _ x t). split; linarith.
  Qed.

  (** * 2. The pointwise inequality *)

  Lemma np_pointwise `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (p0 p1 : X -> R)
      (c gam : R) (phi : X -> R) (tphi : IsTest phi) (x : X)
    : 0 ≤ (np_test p0 p1 c gam x - phi x) * (np_gap p0 p1) c x.
  Proof.
    destruct tphi as [_ b]. destruct (b x) as [b0 b1]. unfold np_test.
    destruct (Rle_lt_dec (np_gap p0 p1 c x) 0) as [r | r].
    - rewrite (rind_out (np_reject p0 p1 c) x (fun t => Rlt_not_le _ _ t r)).
      destruct (LEM (np_tie p0 p1 c x) _) as [t | t].
      + change (np_gap p0 p1 c x = 0) in t. rewrite t.
        assert (e : forall w : R, w * 0 = 0) by (intro; cring_paths). rewrite e.
        exact (Rle_refl 0).
      + rewrite (rind_out _ x t).
        assert (e : (0 + gam * 0 - phi x) * (np_gap p0 p1) c x = phi x * (- (np_gap p0 p1) c x)) by cring_paths.
        rewrite e. apply Rmult_le_pos; linarith.
    - rewrite (rind_in (np_reject p0 p1 c) x r),
        (rind_out (np_tie p0 p1 c) x (fun t => Rlt_irrefl _ (transport (fun w => 0 < w) t r))).
      apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ r)].
  Qed.

  (** * 3. The Neyman–Pearson test is most powerful *)

  (** A test times an integrable map is integrable. *)
  Lemma integrable_test_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (phi : X -> R) (tphi : IsTest phi) (p : X -> R)
    `{!IsIntegrable mu p}
    : IsIntegrable mu (fun x => phi x * p x).
  Proof.
    destruct tphi as [m b]. refine (integrable_dominated mu _ p _). intros x.
    destruct (b x) as [b0 b1]. rewrite Rabs_mult, (Rabs_pos_eq _ b0).
    refine (Rle_trans _ (1 * Rabs (p x)) _ (Rmult_le_compat_r _ _ _ (Rabs_pos _) b1) _).
    rewrite Rmult_1_l. exact (Rle_refl _).
  Qed.

  Theorem neyman_pearson `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (c gam : R) (hc : 0 ≤ c) (hg : 0 ≤ gam) (hg1 : gam ≤ 1)
    (phi : X -> R) (tphi : IsTest phi)
    (hlev : integral mu (fun x => phi x * p0 x) ≤ integral mu (fun x => (np_test p0 p1) c gam x * p0 x))
    : integral mu (fun x => phi x * p1 x) ≤ integral mu (fun x => (np_test p0 p1) c gam x * p1 x).
  Proof.
    pose proof (np_test_is_test mu p0 p1 c gam hg hg1) as td.
    pose proof (integrable_test_mult mu _ td p1). pose proof (integrable_test_mult mu _ tphi p1).
    pose proof (integrable_test_mult mu _ td p0). pose proof (integrable_test_mult mu _ tphi p0).
    pose proof (integral_nonneg mu _ (np_pointwise p0 p1 c gam phi tphi)) as k.
    assert (e : (fun x => (np_test p0 p1 c gam x - phi x) * (np_gap p0 p1) c x)
      = fun x => (np_test p0 p1) c gam x * p1 x + (- (phi x * p1 x)
          + (- c) * (np_test p0 p1 c gam x * p0 x + - (phi x * p0 x)))).
    { apply path_forall. intro x. unfold np_gap. cring_paths. }
    rewrite e in k. clear e.
    rewrite integral_plus, integral_plus, integral_opp, integral_scal, integral_plus,
      integral_opp in k; try exact _.
    assert (q : 0 ≤ c * (integral mu (fun x => (np_test p0 p1) c gam x * p0 x)
                         - integral mu (fun x => phi x * p0 x))).
    { apply Rmult_le_pos; linarith. }
    linarith.
  Qed.

End NeymanPearson.
