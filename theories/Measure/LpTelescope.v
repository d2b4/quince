(** Telescoping sequences in [Lᵖ]. For [1 ≤ p], a sequence [Fₖ] of
    [Lᵖ] functions whose gaps [Fₖ₊₁ - Fₖ] have norms [eₖ], with the
    tails [Σ_{j ≥ k} eⱼ] bounded by [Bₖ], has a limit [G] in [Lᵖ] with
    [‖G - Fₖ‖ₚ ≤ Bₖ]. The partial sums [Tₖ,K = Σ_{j < K} |Fⱼ₊ₖ₊₁ -
    Fⱼ₊ₖ|] have [∫ Tₖ,Kᵖ ≤ Bₖᵖ] by Minkowski's inequality, so by
    monotone convergence the integral of [sup_K Tₖ,Kᵖ] in [[0, ∞]] is at
    most [Bₖᵖ]. For [k = 0] that makes [sup_K T₀,K] finite almost
    everywhere, so [Fₖ x] is Cauchy there and [G] is its limit almost
    everywhere; [|G - Fₖ| ≤ sup_K Tₖ,K] off the null set bounds the
    integral of [|G - Fₖ|ᵖ].

    Re-proved from FormalML ProbTheory/RandomVariableLpR
    ([islp_Rbar_lim_telescope_abs], [cauchy_filter_sum_abs],
    [cauchy_filter_Rbar_rvlim1]; the module names no author; IBM's
    FormalML project); Folland, *Real Analysis*, Theorem 6.6, for the
    argument.
    Changes: sequences in place of Cauchy filters; the telescoping
    bound by monotone convergence rather than Fatou's lemma; the limit
    through [AELimit].

    Contents:
    1. Telescoping sequences
    2. The limit of a telescoping sequence

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR
    (`islp_Rbar_lim_telescope_abs`, `cauchy_filter_sum_abs`,
    `cauchy_filter_Rbar_rvlim1`, lines 1540-1930 and 2470-3100 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower Sequences CauchyComplete LimitAlgebra LimitOrder
  AbsoluteSeries MonotoneConvergence.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries ExtendedSup Measure MeasurableReal MeasurableExtended
  Integral Integrable DominatedConvergence LpIntegrable Minkowski AlmostEverywhere
  IntegralAE AELimit LpSums.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section LpTelescope.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (p : R)
    (hp : 1 ≤ p).

  Let hp0 `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < p.
  Proof. pose proof Rlt_0_1. linarith. Qed.

  (** * 1. Telescoping sequences *)

  Section Telescope.

    Context (F : nat -> X -> R).

    Definition gap (k : nat) (x : X) : R := F (S k) x - F k x.

    Example gap_at (k : nat) (x : X) : gap k x = F (S k) x - F k x := idpath.

    Definition tail `{lem : ExcludedMiddle} `{ua : Univalence}
        (k K : nat) : X -> R := abs_sum (fun j => gap (j + k)%nat) K.

    Example tail_zero `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) (x : X) : tail k 0 x = 0 := idpath.

    Lemma tail_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (k K : nat) (x : X) : Rabs (F (K + k)%nat x - F k x) ≤ tail k K x.
    Proof.
      induction K as [| K IH].
      - assert (e : F k x - F k x = 0) by cring_paths. rewrite e, Rabs_R0. exact (Rle_refl 0).
      - change (Rabs (F (S (K + k)) x - F k x) ≤ tail k K x + Rabs (gap (K + k) x)).
        assert (e : F (S (K + k)) x - F k x = gap (K + k) x + (F (K + k)%nat x - F k x)).
        { unfold gap. cring_paths. }
        rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). linarith.
    Qed.

    Lemma tail_split `{lem : ExcludedMiddle} `{ua : Univalence}
        (n K : nat) (x : X) : tail 0 (K + n) x = tail 0 n x + tail n K x.
    Proof.
      induction K as [| K IH].
      - change (tail 0 n x = tail 0 n x + 0). cring_paths.
      - change (tail 0 (K + n) x + Rabs (gap (K + n + 0) x)
                = tail 0 n x + (tail n K x + Rabs (gap (K + n) x))).
        rewrite IH, (nat_add_zero_r (K + n)). cring_paths.
    Qed.

    Lemma tail_dist `{lem : ExcludedMiddle} `{ua : Univalence}
        (n m : nat) (x : X) : Rdist (F n x) (F m x) ≤ Rdist (tail 0 n x) (tail 0 m x).
    Proof.
      assert (side : forall n K, Rdist (F n x) (F (K + n)%nat x)
                                 ≤ Rdist (tail 0 n x) (tail 0 (K + n)%nat x)).
      { intros n' K. unfold Rdist.
        rewrite (Rabs_minus_sym (F n' x)), (Rabs_minus_sym (tail 0 n' x)), tail_split.
        assert (e : tail 0 n' x + tail n' K x - tail 0 n' x = tail n' K x) by cring_paths.
        rewrite e, (Rabs_pos_eq _ (abs_sum_nonneg _ _ _)). exact (tail_bound n' K x). }
      destruct (leq_dichotomy n m) as [l | l].
      - rewrite <- (nat_add_sub_l_cancel l). exact (side n (m - n)%nat).
      - rewrite (Rdist_sym (F n x)), (Rdist_sym (tail 0 n x)).
        rewrite <- (nat_add_sub_l_cancel (leq_succ_l l)). exact (side m (n - m)%nat).
    Qed.

  End Telescope.

  (** * 2. The limit of a telescoping sequence *)

  Section Limit.

    Context (F : nat -> X -> R) (e B : nat -> R)
      (hB : forall k K, sum_range (fun j => e (j + k)%nat) K ≤ B k).

    Let hgap `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLp mu p (F n)} (k : nat) : IsLp mu p (gap F k) := islp_minus mu p hp (F (S k)) (F k).

    Let mF `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
        `{hF : forall n, IsLp mu p (F n)} (n : nat) : IsMeasurableMap (F n) := _.

    Lemma B_nonneg (k : nat) : 0 ≤ B k.
    Proof. exact (hB k 0%nat). Qed.

    Lemma tail_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k) (k K : nat)
      : IsMeasurableMap (tail F k K)
        * (lintegral mu (fun x => of_real (power (Rabs (tail F k K x)) p))
           ≤ of_real (power (B k) p)).
    Proof.
      destruct (abs_sum_lintegral mu p hp (fun j => gap F (j + k)) (fun j => hgap (j + k)) K) as [m l].
      split; [exact m |]. refine (transitivity l _).
      apply of_real_le. apply power_le_base; [linarith |].
      exact (Rle_trans _ _ _ (sum_range_le _ _ K (fun j _ => he (j + k)%nat)) (hB k K)).
    Qed.

    Definition tail_pow `{lem : ExcludedMiddle} `{ua : Univalence} (k K : nat) (x : X) : ennreal
      := of_real (power (Rabs (tail F k K x)) p).

    Definition tail_sup `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) (x : X) : ennreal := sup_seq (fun K => tail_pow k K x).

    Example tail_sup_at `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (x : X)
      : tail_sup k x = sup_seq (fun K => of_real (power (Rabs (tail F k K x)) p)) := idpath.

    Lemma measurable_tail_pow `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k) (k K : nat) : IsMeasurableMap (tail_pow k K).
    Proof.
      pose proof (fst (tail_lintegral he k K)). pose proof (measurable_power p hp0 (tail F k K)).
      exact _.
    Qed.

    Lemma tail_pow_mono `{lem : ExcludedMiddle} `{ua : Univalence}
        (k K : nat) (x : X) : tail_pow k K x ≤ tail_pow k (S K) x.
    Proof.
      apply of_real_le. apply power_le_base; [linarith |].
      rewrite !(Rabs_pos_eq _ (abs_sum_nonneg _ _ _)). exact (abs_sum_le_succ _ K x).
    Qed.

    Lemma lintegral_tail_sup `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k)
        (k : nat) : lintegral mu (tail_sup k) ≤ of_real (power (B k) p).
    Proof.
      unfold tail_sup.
      rewrite (lintegral_sup_seq mu (fun K => tail_pow k K) (measurable_tail_pow he k) (tail_pow_mono k)).
      apply sup_seq_le. intros K. exact (snd (tail_lintegral he k K)).
    Qed.

    Lemma ae_tail_finite `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k) : ae mu (fun x => tail_sup 0 x <> infty).
    Proof.
      pose proof (measurable_sup_seq (fun K => tail_pow 0 K) (measurable_tail_pow he 0)).
      refine (ae_finite_of_lintegral mu (tail_sup 0) _). intros q.
      pose proof (lintegral_tail_sup he 0) as l. rewrite q in l.
      rewrite (of_real_fin _ (power_nonneg (B 0) p)) in l. exact l.
    Qed.

    (** Where [sup_K T₀,Kᵖ] is finite, the partial sums [T₀,K x] are
        bounded and increasing, so they converge, and [Fₙ x] is Cauchy. *)
    Lemma cauchy_of_tail_finite `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) (h : tail_sup 0 x <> infty) : Cauchy_crit (fun n => F n x).
    Proof.
      assert (b : {s : R & forall K, tail F 0 K x ≤ s}).
      { revert h. unfold tail_sup. generalize (le_sup_seq (fun K => tail_pow 0 K x)).
        destruct (sup_seq (fun K => tail_pow 0 K x)) as [[s hs] | []]; intros le h;
          [| destruct (h idpath)].
        refine (s + 1; fun K => _).
        pose proof (fst (of_real_le_iff _ (s; hs)) (le K)) as w. cbn in w.
        rewrite (Rabs_pos_eq _ (abs_sum_nonneg _ _ _)) in w. change (power (tail F 0 K x) p ≤ s) in w.
        clear le h hB hgap mF. pose proof Rlt_0_1.
        destruct (Rle_lt_dec (tail F 0 K x) 1) as [l1 | l1]; [linarith |].
        pose proof (power_ge_self (tail F 0 K x) p (Rlt_le_incl _ _ l1) hp). linarith. }
      destruct b as [s hs].
      assert (ub : bound (EUn (fun K => tail F 0 K x))).
      { refine (tr (s; _)). intros y w. strip_truncations. destruct w as [n q].
        rewrite q. exact (hs n). }
      destruct (growing_cv (fun K => tail F 0 K x) (fun K => abs_sum_le_succ _ K x) ub) as [l cv].
      exact (cauchy_compare _ _ (fun n m => tail_dist F n m x) (cv_cauchy _ _ cv)).
    Qed.

    Definition ae_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k)
        : ae mu (fun x => Cauchy_crit (fun n => F n x))
      := ae_mono mu _ _ cauchy_of_tail_finite (ae_tail_finite he).

    Definition tlim `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k) : X -> R := ae_lim mu F (ae_cauchy he).

    Example tlim_def `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k)
        : tlim he = ae_lim mu F (ae_cauchy he) := idpath.

    Lemma tlim_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k)
        (k : nat) (x : X) (nx : ~ ae_null (ae_cauchy he) x)
      : of_real (power (Rabs (tlim he x - F k x)) p) ≤ tail_sup k x.
    Proof.
      pose proof (ae_lim_cv mu F (ae_cauchy he) x nx) as cv.
      unfold tail_sup. generalize (le_sup_seq (fun K => tail_pow k K x)).
      destruct (sup_seq (fun K => tail_pow k K x)) as [[s hs] | []]; intros le;
        [| exact (le_infty _)].
      apply (snd (of_real_le_iff _ (s; hs))). cbn.
      assert (ht : forall K, Rabs (F (K + k)%nat x - F k x) ≤ power s (/ p)).
      { intros K. refine (Rle_trans _ _ _ (tail_bound F k K x) _).
        apply (power_le_base_inv _ _ p (power_nonneg _ _) hp0).
        rewrite (power_cancel_inv s p hs hp0).
        pose proof (fst (of_real_le_iff _ (s; hs)) (le K)) as w. cbn in w.
        rewrite (Rabs_pos_eq _ (abs_sum_nonneg _ _ _)) in w. exact w. }
      assert (cvk : Un_cv (fun K => Rabs (F (K + k)%nat x - F k x)) (Rabs (tlim he x - F k x))).
      { exact (cv_cvabs _ _ (CV_minus _ _ _ _ (Un_cv_shift _ _ k cv) (Un_cv_const (F k x)))). }
      pose proof (Un_cv_le_const _ _ _ cvk ht) as w.
      refine (Rle_trans _ _ _ (power_le_base _ _ p (Rlt_le_incl _ _ hp0) w) _).
      rewrite (power_cancel_inv s p hs hp0). exact (Rle_refl s).
    Qed.

    Lemma tlim_minus `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k) (k : nat)
      : {_ : IsLp mu p (fun x => (tlim he) x - F k x) & lp_norm mu p (fun x => (tlim he) x - F k x) ≤ B k}.
    Proof.
      refine (lp_norm_le_of_lintegral mu p hp _ _ (B_nonneg k) _).
      refine (transitivity (lintegral_ae_le mu _ (tail_sup k) _) (lintegral_tail_sup he k)).
      exact (Build_ae mu (ae_null (ae_cauchy he)) (ae_measurable (ae_cauchy he)) (ae_zero (ae_cauchy he))
               (tlim_bound he k)).
    Qed.

    (** The Riesz-Fischer theorem for a telescoping sequence. *)
    Theorem lp_telescope_limit `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{hF : forall n, IsLp mu p (F n)}
        (he : forall k, lp_norm mu p (gap F k) ≤ e k)
      : {G : X -> R & {_ : IsLp mu p G & forall k, lp_norm mu p (fun x => G x - F k x) ≤ B k}}.
    Proof.
      refine (tlim (IsMeasure0 := IsMeasure0) (hF := hF) he; (_; fun k => (tlim_minus he k).2)).
      pose proof (tlim_minus he 0).1.
      pose proof (islp_plus mu p hp (fun x => (tlim he) x - F 0%nat x) (F 0%nat)) as i.
      refine (islp_ext mu p _ _ _ (IsLp0 := i)). intros x. cring_paths.
    Qed.

  End Limit.

End LpTelescope.
