(** The size of the Neyman–Pearson test's strict rejection region, the
    first step towards part (i) of the Neyman–Pearson lemma
    (Statistics/NeymanPearsonLevel). With densities [p₀], [p₁] as in
    Statistics/NeymanPearson, non-negative and [∫ p₀ = 1], let
    [G(c) = P₀(p₁ > c p₀)] ([np_size]) and [E(c) = P₀(p₁ = c p₀)]
    ([np_tie_mass]); the test [δ_{c,γ}] has level [G(c) + γ E(c)]
    ([np_test_level]).

    [G] is non-increasing ([np_size_anti]) and, by Markov's bound
    [G(c) ≤ ∫ p₁ / c], at most [α] for large [c] ([np_size_small]).
    By dominated convergence it is right continuous
    ([np_size_right]), and as [c'] rises to [c > 0] it tends to
    [G(c) + E(c)] ([np_size_left]), the sets [p₁ > c' p₀] shrinking to
    [p₁ ≥ c p₀] where [p₀ > 0]. Pointwise, each limit is reached by an
    eventually constant sequence (Analysis/LimitOrder's
    [cv_eventually]).

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Theorem 7.1 (p. 518), part (i), read for the
    statement, whose proof the PDF leaves blank; the argument is that of
    a distribution function's right continuity
    (Probability/DistributionFunction).

    Contents:
    1. The size of the strict rejection region
    2. Its limits from the right and from the left

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal SimpleStandard DominatedConvergence.
From Quince.Statistics Require Import NeymanPearson.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Size.

  (** * 1. The size of the strict rejection region *)

  (** [G(c) = P₀(p₁ > c p₀)]. *)
  Definition np_size `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p0 p1 : X -> R)
      (c : R) : R := integral mu (fun x => rind (np_reject p0 p1 c) x * p0 x).

  (** [E(c) = P₀(p₁ = c p₀)]. *)
  Definition np_tie_mass `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p0 p1 : X -> R)
      (c : R) : R := integral mu (fun x => rind (np_tie p0 p1 c) x * p0 x).

  Example np_size_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p0 p1 : X -> R) (c : R)
    : np_size mu p0 p1 c = integral mu (fun x => rind (level_gt (fun y => p1 y - c * p0 y) 0) x * p0 x)
    := idpath.

  Example np_tie_mass_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p0 p1 : X -> R) (c : R)
    : np_tie_mass mu p0 p1 c
      = integral mu (fun x => rind (fun y => Build_HProp (p1 y - c * p0 y = 0)) x * p0 x)
    := idpath.

  Lemma rind_is_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (A : X -> HProp) (mA : is_measurable A) : IsTest (rind A).
  Proof.
    split; [exact (measurable_rind A mA) |]. intros x. exact (rind_nonneg A x, rind_le_one A x).
  Qed.

  Lemma integrable_size `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (c : R) : IsIntegrable mu (fun x => rind (np_reject p0 p1 c) x * p0 x).
  Proof. exact (integrable_test_mult mu _ (rind_is_test _ (measurable_np_reject mu p0 p1 c)) p0). Qed.

  Lemma integrable_tie_mass `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (c : R) : IsIntegrable mu (fun x => rind (np_tie p0 p1 c) x * p0 x).
  Proof. exact (integrable_test_mult mu _ (rind_is_test _ (measurable_np_tie mu p0 p1 c)) p0). Qed.

  Lemma np_test_level `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1} (c gam : R)
    : integral mu (fun x => np_test p0 p1 c gam x * p0 x) = (np_size mu p0 p1) c + gam * (np_tie_mass mu p0 p1) c.
  Proof.
    pose proof (integrable_size mu p0 p1 c). pose proof (integrable_tie_mass mu p0 p1 c).
    assert (e : (fun x => np_test p0 p1 c gam x * p0 x)
      = fun x => rind (np_reject p0 p1 c) x * p0 x + gam * (rind (np_tie p0 p1 c) x * p0 x)).
    { apply path_forall. intro x. unfold np_test. cring_paths. }
    rewrite e, integral_plus, integral_scal; try exact _. reflexivity.
  Qed.

  Lemma np_size_anti `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (hp0 : forall x, 0 ≤ p0 x)
      (c c' : R) (l : c ≤ c') : np_size mu p0 p1 c' ≤ (np_size mu p0 p1) c.
  Proof.
    pose proof (integrable_size mu p0 p1 c). pose proof (integrable_size mu p0 p1 c').
    unfold np_size. apply integral_mono; try exact _. intros x.
    apply (Rmult_le_compat_r _ _ _ (hp0 x)). apply rind_mono. intros r.
    change (0 < np_gap p0 p1 c' x) in r. change (0 < np_gap p0 p1 c x). unfold np_gap in *.
    assert (q : 0 ≤ (c' - c) * p0 x) by (apply Rmult_le_pos; [linarith | exact (hp0 x)]).
    assert (e : (c' - c) * p0 x = c' * p0 x - c * p0 x) by cring_paths. rewrite e in q. linarith.
  Qed.

  Lemma np_size_small `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (hp1 : forall x, 0 ≤ p1 x) (alpha : R) (ha : 0 < alpha)
    : {c : R & prod (0 ≤ c) (np_size mu p0 p1 c ≤ alpha)}.
  Proof.
    pose proof (integral_nonneg mu p1 hp1) as i1.
    set (K := integral mu p1 + 1).
    assert (hK : 0 < K) by (unfold K; pose proof Rlt_0_1; linarith).
    pose proof (Rdiv_pos _ _ ha hK) as hq. pose proof (Rdiv_pos _ _ hK ha) as hc.
    exists (K / alpha). split; [exact (Rlt_le_incl _ _ hc) |].
    pose proof (integrable_size mu p0 p1 (K / alpha)).
    (* Markov: [p₀ ≤ (α / K) p₁] where [p₁ > (K / α) p₀]. *)
    assert (b : np_size mu p0 p1 (K / alpha) ≤ integral mu (fun x => alpha / K * p1 x)).
    { unfold np_size. apply integral_mono; try exact _. intros x.
      destruct (LEM (np_reject p0 p1 (K / alpha) x) _) as [r | r].
      - rewrite (rind_in _ x r). change (0 < p1 x - K / alpha * p0 x) in r.
        assert (k : alpha / K * (K / alpha * p0 x) ≤ alpha / K * p1 x).
        { apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hq)). linarith. }
        assert (e : alpha / K * (K / alpha * p0 x) = 1 * p0 x).
        { cfield_paths. split; apply Rlt_neq; assumption. }
        rewrite e in k. exact k.
      - rewrite (rind_out _ x r). assert (e : 0 * p0 x = 0) by cring_paths. rewrite e.
        exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hq) (hp1 x)). }
    rewrite integral_scal in b; try exact _.
    refine (Rle_trans _ _ _ b _).
    assert (k : alpha / K * integral mu p1 ≤ alpha / K * K).
    { apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hq)). unfold K. pose proof Rlt_0_1. linarith. }
    assert (e : alpha / K * K = alpha) by (cfield_paths; apply Rlt_neq; exact hK).
    rewrite e in k. exact k.
  Qed.

  (** * 2. Its limits from the right and from the left *)

  (** Where [p₁ ≥ c p₀] the test rejects, strictly or at the tie. *)
  Lemma np_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (p0 p1 : X -> R) (c : R) (x : X) (g : 0 ≤ np_gap p0 p1 c x)
    : rind (np_reject p0 p1 c) x + rind (np_tie p0 p1 c) x = 1.
  Proof.
    destruct (LEM (np_reject p0 p1 c x) _) as [t | t].
    - rewrite (rind_in _ x t), (rind_out (np_tie p0 p1 c) x).
      2:{ intro q. change (np_gap p0 p1 c x = 0) in q. change (0 < np_gap p0 p1 c x) in t.
          rewrite q in t. exact (Rlt_irrefl _ t). }
      cring_paths.
    - rewrite (rind_out _ x t), (rind_in (np_tie p0 p1 c) x).
      2:{ change (np_gap p0 p1 c x = 0).
          destruct (Rle_lt_dec (np_gap p0 p1 c x) 0) as [l | l];
            [exact (Rle_antisym _ _ l g) | elim (t l)]. }
      cring_paths.
  Qed.

  (** [p₀] dominates the integrands of [np_size]. *)
  Lemma np_size_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (p0 p1 : X -> R) (hp0 : forall x, 0 ≤ p0 x)
      (c : R) (x : X) : Rabs (rind (np_reject p0 p1 c) x * p0 x) ≤ p0 x.
  Proof.
    rewrite Rabs_mult, (Rabs_pos_eq _ (hp0 x)).
    refine (Rle_trans _ (1 * p0 x) _ (Rmult_le_compat_r _ _ _ (hp0 x) (rind_abs _ x)) _).
    rewrite Rmult_1_l. exact (Rle_refl _).
  Qed.

  Lemma np_size_right `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (hp0 : forall x, 0 ≤ p0 x)
      (c : R) : Un_cv (fun n => (np_size mu p0 p1) (c + / INR (S n))) (np_size mu p0 p1 c).
  Proof.
    refine (dominated_convergence mu (fun n x => rind (np_reject p0 p1 (c + / INR (S n))) x * p0 x)
      (fun n => _) (fun x => rind (np_reject p0 p1 c) x * p0 x) _ p0
      (fun n x => (np_size_bound p0 p1 hp0) _ x)).
    { pose proof (integrable_size mu p0 p1 (c + / INR (S n))). exact _. }
    intros x. destruct (Rle_lt_dec (np_gap p0 p1 c x) 0) as [r | r].
    - (* Not rejected at [c], so at no larger [c']. *)
      apply cv_eventually, tr. exists 0%nat. intros n _.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))) (hp0 x)) as zn.
      rewrite (rind_out (np_reject p0 p1 c) x (fun t => Rlt_not_le _ _ t r)).
      refine (ap (fun w => w * p0 x) (rind_out _ x _)). intros t.
      change (0 < np_gap p0 p1 (c + / INR (S n)) x) in t. unfold np_gap in r, t.
      assert (e : (c + / INR (S n)) * p0 x = c * p0 x + / INR (S n) * p0 x) by cring_paths.
      rewrite e in t. linarith.
    - (* Rejected at [c], so eventually at [c + 1 / (n + 1)]. *)
      pose proof (CV_minus _ _ _ _ (Un_cv_const (np_gap p0 p1 c x))
                    (CV_scal (p0 x) _ _ Un_cv_inv_INR)) as k.
      assert (e : np_gap p0 p1 c x - p0 x * 0 = np_gap p0 p1 c x) by cring_paths. rewrite e in k.
      pose proof (cv_eventually_pos _ _ k r) as k'. strip_truncations. destruct k' as [N k'].
      apply cv_eventually, tr. exists N. intros n hn.
      rewrite (rind_in (np_reject p0 p1 c) x r).
      refine (ap (fun w => w * p0 x) (rind_in _ x _)).
      change (0 < np_gap p0 p1 (c + / INR (S n)) x).
      assert (e' : np_gap p0 p1 (c + / INR (S n)) x = np_gap p0 p1 c x - p0 x * / INR (S n)).
      { unfold np_gap. cring_paths. }
      rewrite e'. exact (k' n hn).
  Qed.

  Lemma np_size_left `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (p0 p1 : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu p0} `{IsIntegrable1 : !IsIntegrable mu p1}
      (hp0 : forall x, 0 ≤ p0 x) (c : R) (hc : 0 < c)
    : Un_cv (fun n => (np_size mu p0 p1) (c - c * / INR (S (S n)))) (np_size mu p0 p1 c + (np_tie_mass mu p0 p1) c).
  Proof.
    pose proof (integrable_size mu p0 p1 c). pose proof (integrable_tie_mass mu p0 p1 c).
    unfold np_size, np_tie_mass. rewrite <- integral_plus; try exact _.
    refine (dominated_convergence mu
      (fun n x => rind (np_reject p0 p1 (c - c * / INR (S (S n)))) x * p0 x)
      (fun n => _) _ _ p0 (fun n x => (np_size_bound p0 p1 hp0) _ x)).
    { pose proof (integrable_size mu p0 p1 (c - c * / INR (S (S n)))). exact _. }
    intros x.
    assert (gn : forall n : nat, np_gap p0 p1 (c - c * / INR (S (S n))) x
                 = np_gap p0 p1 c x + c * p0 x * / INR (S (S n))).
    { intros n. unfold np_gap. cring_paths. }
    destruct (Rle_lt_dec (p0 x) 0) as [z | z].
    - assert (e0 : p0 x = 0) by exact (Rle_antisym _ _ z (hp0 x)).
      apply cv_eventually, tr. exists 0%nat. intros n _. rewrite e0. cring_paths.
    - destruct (Rle_lt_dec 0 (np_gap p0 p1 c x)) as [r | r].
      + (* [p₁ ≥ c p₀] and [p₀ > 0]: rejected at every [c' < c]. *)
        apply cv_eventually, tr. exists 0%nat. intros n _.
        rewrite (rind_in (np_reject p0 p1 _) x).
        2:{ change (0 < np_gap p0 p1 (c - c * / INR (S (S n))) x). rewrite gn.
            pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hc z)
                          (Rinv_pos _ (INR_S_pos (S n)))).
            linarith. }
        refine (_ @ ap (fun w => w * p0 x) (np_cover p0 p1 c x r)^ @ _); cring_paths.
      + (* [p₁ < c p₀]: eventually not rejected. *)
        pose proof (CV_opp _ _ (CV_plus _ _ _ _ (Un_cv_const (np_gap p0 p1 c x))
                      (CV_scal (c * p0 x) _ _ (Un_cv_shift_S _ _ Un_cv_inv_INR)))) as k.
        assert (e : - (np_gap p0 p1 c x + c * p0 x * 0) = - np_gap p0 p1 c x) by cring_paths.
        rewrite e in k. assert (r' : 0 < - np_gap p0 p1 c x) by linarith.
        pose proof (cv_eventually_pos _ _ k r') as k'. strip_truncations. destruct k' as [N k'].
        apply cv_eventually, tr. exists N. intros n hn.
        rewrite (rind_out (np_reject p0 p1 c) x (fun t => Rlt_not_le _ _ t (Rlt_le_incl _ _ r))).
        rewrite (rind_out (np_tie p0 p1 c) x).
        2:{ intro q. change (np_gap p0 p1 c x = 0) in q. rewrite q in r. exact (Rlt_irrefl _ r). }
        rewrite (rind_out (np_reject p0 p1 _) x).
        2:{ intro t. change (0 < np_gap p0 p1 (c - c * / INR (S (S n))) x) in t. rewrite gn in t.
            pose proof (k' n hn). linarith. }
        cring_paths.
  Qed.

End Size.
