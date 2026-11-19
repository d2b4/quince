(** The Azuma-Hoeffding inequality. Let [Y] be a martingale for a
    filtration [F] on a probability space whose increments
    [Y (k+1) - Y k] lie in [[a_k, b_k]]. The increment has zero integral
    over every set of [F k], and [e^{λ (Y k - Y 0)}] is bounded and
    [F k]-measurable, so the conditional form of Hoeffding's lemma
    ([MartingaleDifference]) gives
    [E e^{λ (Y (k+1) - Y 0)} ≤ e^{λ² (b_k - a_k)² / 8} E e^{λ (Y k - Y 0)}].
    By induction [Y n - Y 0] is sub-Gaussian with proxy
    [Σ_{k < n} (b_k - a_k)² / 4], hence
    [P (Y n - Y 0 ≥ t) ≤ e^{-2 t² / Σ_{k < n} (b_k - a_k)²}] and twice that
    for [|Y n - Y 0|]; for [|Y (k+1) - Y k| ≤ c_k] this is Azuma's
    [P (Y n - Y 0 ≥ t) ≤ e^{-t² / (2 Σ_{k < n} c_k²)}].

    Original, following Williams, *Probability with Martingales*,
    exercise E14.2, for the statements, and Boucheron, Lugosi and
    Massart, *Concentration Inequalities* (2013), Lemma 2.2, for the
    bound on each increment.

    Contents:
    1. Increments of a martingale
    2. The Azuma-Hoeffding inequality
    3. Azuma's inequality

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice RangeSum CFieldTactic CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp HoeffdingBound.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IndicatorReal IntegrableSets.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Filtration Martingale SubGaussian Hoeffding MartingaleDifference.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
Section Azuma.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (F : nat -> (X -> HProp) -> Type)
    `{!IsFiltration F} (Y : nat -> X -> R).

  Local Notation mu := (pmeasure P).

  (** * 1. Increments of a martingale *)

  Definition increment (k : nat) (x : X) : R := Y (S k) x - Y k x.

  Global Instance measurable_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{IsMartingale0 : !IsMartingale (pmeasure P) F Y} (k : nat) : IsMeasurableMap (increment k).
  Proof.
    unfold increment. exact _.
  Qed.

  Lemma increment_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{IsMartingale0 : !IsMartingale (pmeasure P) F Y} (n : nat) (A : X -> HProp) (fA : F n A)
    : expectation P (fun x => increment n x * rind A x) = 0.
  Proof.
    pose proof (filtration_sub n A fA) as mA.
    pose proof (integrable_mult_rind mu (Y (S n)) A mA) as i1.
    pose proof (integrable_mult_rind mu (Y n) A mA) as i2.
    pose proof (martingale_step mu F (Y := Y) n A fA) as e. unfold sint in e.
    assert (q : (fun x => increment n x * rind A x)
                = (fun x => Y (S n) x * rind A x + - (Y n x * rind A x))).
    { apply path_forall. intros x. unfold increment. cring_paths. }
    rewrite q, (expectation_plus P (fun x => Y (S n) x * rind A x) (fun x => - (Y n x * rind A x))),
      (expectation_opp P).
    change (integral mu (fun x => Y (S n) x * rind A x) + - integral mu (fun x => Y n x * rind A x)
            = 0).
    rewrite e. cring_paths.
  Qed.

  Lemma diff_sum `{ua : Univalence}
      (n : nat) (x : X) : Y n x - Y 0 x = sum_range (fun k => increment k x) n.
  Proof.
    induction n as [| n IH]; [change (Y 0 x - Y 0 x = 0); cring_paths |].
    change (Y (S n) x - Y 0 x = sum_range (fun k => increment k x) n + increment n x).
    rewrite <- IH. unfold increment. cring_paths.
  Qed.

  Lemma measurable_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMartingale0 : !IsMartingale (pmeasure P) F Y}
      (n : nat) : @IsMeasurableMap X R (F n) _ (fun x => Y n x - Y 0 x).
  Proof.
    pose proof (process_adapted mu F (Y := Y) n) as mn.
    pose proof (measurable_filtration_le F 0 n (leq_zero_l n) (Y 0) (process_adapted mu F (Y := Y) 0))
      as m0.
    pose proof (measurable_real_opp (H := F n) (IsMeasurableMap0 := m0) (Y 0)) as m0'.
    exact (measurable_real_plus (H := F n) (IsMeasurableMap0 := mn) (IsMeasurableMap1 := m0')
             (Y n) (fun x => - Y 0 x)).
  Qed.

  Lemma measurable_diff' `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{IsMartingale0 : !IsMartingale (pmeasure P) F Y}
      (n : nat) : IsMeasurableMap (fun x => Y n x - Y 0 x).
  Proof. exact _. Qed.

  (** * 2. The Azuma-Hoeffding inequality *)

  Section Bounded.

    Context (a b : nat -> R) (hab : forall k, a k < b k)
      (hd : forall k x, (a k ≤ increment k x) * (increment k x ≤ b k)).

    Lemma diff_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : X)
      : (sum_range a n ≤ Y n x - Y 0 x) * (Y n x - Y 0 x ≤ sum_range b n).
    Proof.
      rewrite (diff_sum n x). induction n as [| n IH]; [split; exact (Rle_refl _) |].
      destruct IH as [l u]. destruct (hd n x) as [l' u'].
      change ((sum_range a n + a n ≤ sum_range (fun k => increment k x) n + increment n x)
              * (sum_range (fun k => increment k x) n + increment n x ≤ sum_range b n + b n)).
      split; linarith.
    Qed.

    Theorem azuma_mgf `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{IsMartingale0 : !IsMartingale (pmeasure P) F Y} (lam : R) (n : nat)
      : IsIntegrable mu (fun x => exp (lam * (Y n x - Y 0 x)))
        * (expectation P (fun x => exp (lam * (Y n x - Y 0 x)))
           ≤ exp (lam * lam * (hoeffding_width a b n / 4) / 2)).
    Proof.
      assert (mX : forall m, IsMeasurableMap (fun x => exp (lam * (Y m x - Y 0 x))))
        by (intros m; exact _).
      assert (iW : forall m, IsIntegrable mu (fun x => exp (lam * (Y m x - Y 0 x)))).
      { intros m.
        refine (integrable_between P _ 0 (exp (lam * sum_range a m) + exp (lam * sum_range b m)) _).
        intros x. destruct (diff_bounds m x) as [l u].
        exact (Rlt_le_incl _ _ (exp_pos _), exp_between lam _ _ _ l u). }
      refine (iW n, _). clear mX. induction n as [| n IH].
      - assert (q : (fun x => exp (lam * (Y 0 x - Y 0 x))) = (fun _ : X => 1)).
        { apply path_forall. intros x. assert (z : lam * (Y 0 x - Y 0 x) = 0) by cring_paths.
          rewrite z. exact exp_0. }
        rewrite q, (expectation_const P).
        assert (z : lam * lam * (hoeffding_width a b 0 / 4) / 2 = 0).
        { change (lam * lam * (0 / 4) / 2 = 0). cring_paths. }
        rewrite z, exp_0. exact (Rle_refl _).
      - (** [e^{λ (Y (n+1) - Y 0)} = W e^{λ (Y (n+1) - Y n)}] with [W] bounded and [F n]-measurable. *)
        pose (W := fun x => exp (lam * (Y n x - Y 0 x))).
        assert (q : (fun x => exp (lam * (Y (S n) x - Y 0 x)))
                    = (fun x => W x * exp (lam * increment n x))).
        { apply path_forall. intros x. unfold W, increment. rewrite <- exp_plus. apply ap.
          cring_paths. }
        rewrite q.
        pose proof (measurable_exp_scal (H := F n) (H0 := filtration_sigma n) lam
                      (fun x => Y n x - Y 0 x) (IsMeasurableMap0 := measurable_diff n)) as mW.
        pose proof (cond_hoeffding P (F n) (filtration_sigma n) (filtration_sub n) (increment n)
                      (a n) (b n) (hab n) (hd n) (increment_sets n) W mW
                      (exp (lam * sum_range a n) + exp (lam * sum_range b n))
                      (fun x => (Rlt_le_incl _ _ (exp_pos _),
                                 exp_between lam _ _ _ (fst (diff_bounds n x)) (snd (diff_bounds n x))))
                      lam) as c.
        clear mW.
        refine (Rle_trans _ _ _ c _).
        refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) IH) _).
        rewrite <- exp_plus.
        assert (z : lam * lam * ((b n - a n) * (b n - a n)) / (2 * 4)
                    + lam * lam * (hoeffding_width a b n / 4) / 2
                    = lam * lam * (hoeffding_width a b (S n) / 4) / 2).
        { change (hoeffding_width a b (S n))
            with (hoeffding_width a b n + (b n - a n) * (b n - a n)).
          cfield_paths. hb_nonzero. }
        rewrite z. exact (Rle_refl _).
    Qed.

    Theorem azuma_subgaussian `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{IsMartingale0 : !IsMartingale (pmeasure P) F Y} (n : nat)
      : SubGaussian P (fun x => Y n x - Y 0 x) (hoeffding_width a b n / 4).
    Proof. intros lam. exact (azuma_mgf lam n). Qed.

    Theorem azuma_hoeffding `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{IsMartingale0 : !IsMartingale (pmeasure P) F Y}
        (n : nat) (hw : 0 < hoeffding_width a b n) (t : R) (ht : 0 ≤ t)
      : P (ge_event (fun x => Y n x - Y 0 x) t) ≤ exp (- (2 * (t * t)) / hoeffding_width a b n).
    Proof.
      pose proof (measurable_diff' n). assert (p4 : (0 : R) < 4) by linarith.
      assert (h4 : 0 < hoeffding_width a b n / 4)
        by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
      pose proof (subgaussian_tail P _ _ h4 (azuma_subgaussian n) t ht) as q.
      assert (z : - (t * t) / (2 * (hoeffding_width a b n / 4))
                  = - (2 * (t * t)) / hoeffding_width a b n).
      { cfield_paths. repeat split; first [exact (Rlt_neq _ hw) | apply Rlt_neq;
          repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
      rewrite z in q. exact q.
    Qed.

    Theorem azuma_hoeffding_abs `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{IsMartingale0 : !IsMartingale (pmeasure P) F Y}
        (n : nat) (hw : 0 < hoeffding_width a b n) (t : R) (ht : 0 ≤ t)
      : P (abs_ge_event (fun x => Y n x - Y 0 x) t)
        ≤ 2 * exp (- (2 * (t * t)) / hoeffding_width a b n).
    Proof.
      pose proof (measurable_diff' n). assert (p4 : (0 : R) < 4) by linarith.
      assert (h4 : 0 < hoeffding_width a b n / 4)
        by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
      pose proof (subgaussian_tail_abs P _ _ h4 (azuma_subgaussian n) t ht) as q.
      assert (z : - (t * t) / (2 * (hoeffding_width a b n / 4))
                  = - (2 * (t * t)) / hoeffding_width a b n).
      { cfield_paths. repeat split; first [exact (Rlt_neq _ hw) | apply Rlt_neq;
          repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
      rewrite z in q. exact q.
    Qed.

  End Bounded.

  (** * 3. Azuma's inequality *)

  Theorem azuma `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{IsMartingale0 : !IsMartingale (pmeasure P) F Y} (c : nat -> R) (hc : forall k, 0 < c k)
    (hd : forall k x, Rabs (increment k x) ≤ c k) (n : nat)
    (hw : 0 < sum_range (fun k => c k * c k) n) (t : R) (ht : 0 ≤ t)
    : P (ge_event (fun x => Y n x - Y 0 x) t)
      ≤ exp (- (t * t) / (2 * sum_range (fun k => c k * c k) n)).
  Proof.
    assert (hab : forall k, - c k < c k) by (intros k; pose proof (hc k); linarith).
    assert (hd' : forall k x, (- c k ≤ increment k x) * (increment k x ≤ c k)).
    { intros k x. pose proof (hd k x). pose proof (Rabs_opp_le (increment k x)).
      pose proof (Rle_abs (increment k x)). split; linarith. }
    assert (w : hoeffding_width (fun k => - c k) c n = 4 * sum_range (fun k => c k * c k) n).
    { unfold hoeffding_width. rewrite sum_range_mult_l. apply ap011; [| reflexivity].
      apply path_forall. intros k. cring_paths. }
    assert (p4 : (0 : R) < 4) by linarith.
    assert (hw' : 0 < hoeffding_width (fun k => - c k) c n)
      by (rewrite w; exact (Rmult_lt_0_compat _ _ p4 hw)).
    pose proof (azuma_hoeffding _ _ hab hd' n hw' t ht) as q. rewrite w in q.
    assert (z : - (2 * (t * t)) / (4 * sum_range (fun k => c k * c k) n)
                = - (t * t) / (2 * sum_range (fun k => c k * c k) n)).
    { cfield_paths. repeat split; first [exact (Rlt_neq _ hw) | exact (Rlt_neq _ p4)
        | hb_nonzero]. }
    rewrite z in q. exact q.
  Qed.

End Azuma.
