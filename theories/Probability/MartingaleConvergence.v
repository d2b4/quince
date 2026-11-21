(** The martingale convergence theorem. A submartingale [Y] whose
    absolute integrals are bounded by [K] converges almost everywhere,
    and its limit is integrable with absolute integral at most [K].

    For grid points [a < b] of Measure/RealDense, Doob's upcrossing
    inequality bounds the integral of the count [U_n] by
    [(K + ∫ |a|) / (b - a)]; the counts increase, so by monotone
    convergence their supremum has finite integral and is finite almost
    everywhere, and off a null set [Y] crosses no grid interval often.
    Fatou's lemma bounds the integral of [lim inf |Y_n|] by [K], so off a
    null set [Y] is infinitely often bounded. Probability/Oscillation then
    makes [Y] Cauchy there, and the limit is Measure/AELimit's [ae_lim];
    Fatou again bounds its absolute integral.

    Re-proved from FormalML ProbTheory/MartingaleConvergence
    ([upcrossing_var_lim_isfe], [martingale_convergence]; the module
    names no author; IBM's FormalML project).
    Changes: the hypothesis a bound on the absolute integrals rather than
    the upper limit of the integrals of the positive parts; the limit a
    real function off a null set, not an extended one; rational endpoints
    replaced by grid points; on a measure with every set of finite
    measure. Durrett, Probability: Theory and Examples, 5th edition
    (version of January 11, 2019), Theorem 4.2.11, p. 221, for the
    proof shape.

    Contents:
    1. Integrals of non-negative functions
    2. Finitely many upcrossings
    3. The lower limit of [|Y|]
    4. Convergence

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleConvergence
    (`upcrossing_var_lim_isfe`, `martingale_convergence`, lines 2517-2530 and
    2850-2880 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 3763
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Sequences CauchyComplete AbsoluteSeries LimitAlgebra.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import InfinitelyOften.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSup ExtendedSupSet ExtendedSeries Measure MeasurableExtended
  Integral IntegralAdditive IntegralAE IntegralScaling Integrable IntegralLinear
  AlmostEverywhere AELimit ExtendedLimits RealDense.
From Quince.Probability Require Import Filtration Martingale Upcrossings UpcrossingStates
  UpcrossingInequality Oscillation UpcrossingCount.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section MartingaleConvergence.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (hfin : forall U, mu U <> infty) (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
    (Y : nat -> X -> R) (K : R).

  (** * 1. Integrals of non-negative functions *)

  Lemma lintegral_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      (n : nat) : lintegral mu (fun x => of_real (Rabs (Y n x))) ≤ of_real K.
  Proof.
    rewrite (lintegral_integral mu _ (fun x => Rabs_pos _)). exact (of_real_le _ _ (hK n)).
  Qed.

  (** * 2. Finitely many upcrossings *)

  Section Count.

    Context (a b : R) (hab : a < b).

    Let U `{lem : ExcludedMiddle} `{ua : Univalence} := upc_U a b Y.

    Local Instance integrable_U `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
        (n : nat) : IsIntegrable mu (U n)
      := integrable_upc_U mu hfin F a b Y (process_adapted mu F (Y := Y)) n.

    Lemma upc_U_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
        (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K) (n : nat)
      : (b - a) * integral mu (U n) ≤ K + integral mu (fun _ => Rabs a).
    Proof.
      pose proof (upcrossing_inequality mu hfin F a b Y n) as u.
      pose proof (integrable_const_fin mu hfin (Rabs a)).
      pose proof (issubmartingale_zpart mu hfin F a Y).
      pose proof (integral_nonneg mu (zpart a Y O) (fun x => upc_z_nonneg a _ O)).
      assert (z : integral mu (zpart a Y n)
                  ≤ integral mu (fun x => Rabs (Y n x) + Rabs a)).
      { refine (integral_mono mu _ _ _). intros x. unfold zpart, upc_z.
        pose proof (Rle_abs (Y n x)). pose proof (Rle_abs (- a)) as q. rewrite Rabs_Ropp in q.
        pose proof (Rabs_pos (Y n x)). pose proof (Rabs_pos a).
        apply MinMax.Rmax_lub; linarith. }
      rewrite (integral_plus mu _ _) in z. pose proof (hK n). unfold U. linarith.
    Qed.

    Definition upc_sup `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : ennreal := sup_seq (fun n => of_real (U n x)).

    Lemma upc_sup_finite `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
        (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K) : lintegral mu upc_sup <> infty.
    Proof.
      pose (C := (K + integral mu (fun _ => Rabs a)) * / (b - a)).
      assert (pba : 0 < b - a) by linarith.
      refine (finite_le _ (of_real C) _ (of_real_ne_infty C)).
      unfold upc_sup. rewrite (lintegral_sup_seq mu _ (fun n => _)
                                 (fun n x => of_real_le _ _ (upc_count_succ a b _ n))).
      apply sup_seq_le. intros n.
      rewrite (lintegral_integral mu (U n) (fun x => upc_count_nonneg a b _ n)).
      apply of_real_le. pose proof (upc_U_bound hK n) as l. unfold C.
      refine (Rle_trans _ _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pba)) l)).
      refine (Rle_rewrite_l _ (Rle_refl _)).
      transitivity (integral mu (U n) * ((b - a) / (b - a))); [cring_paths |].
      rewrite (Rinv_l (b - a) (fun e => Rlt_irrefl 0 (Rlt_rewrite_r e pba))). cring_paths.
    Qed.

    Example upc_sup_at `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : upc_sup x = sup_seq (fun n => of_real (U n x)) := idpath.

    Local Instance measurable_upc_sup `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
        : IsMeasurableMap upc_sup.
    Proof.
      exact (measurable_sup_seq (fun n x => of_real (U n x)) (fun n => measurable_of_real (U n))).
    Qed.

    Lemma ae_upc_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
        (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
        : ae mu (fun x => merely {c : R & forall n, U n x ≤ c}).
    Proof.
      refine (ae_mono mu _ _ _ (ae_finite_of_lintegral mu upc_sup (upc_sup_finite hK))).
      intros x h. revert h. pose proof (fun n => le_sup_seq (fun n => of_real (U n x)) n) as l.
      change (forall n, of_real (U n x) ≤ upc_sup x) in l. revert l.
      destruct (upc_sup x) as [t | []]; intros l h; [| destruct (h idpath)].
      apply tr. exists t.1. intros n. exact (fst (of_real_le_iff _ t) (l n)).
    Qed.

  End Count.

  Lemma ae_no_grid_crossing `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : ae mu (fun x => no_grid_crossing (fun n => Y n x)).
  Proof.
    refine (ae_countable mu (fun i x => forall j, grid_point i < grid_point j
                               -> ~ crosses_often (fun n => Y n x) (grid_point i) (grid_point j))
              (fun i => ae_countable mu _ (fun j => _))).
    destruct (Rle_lt_dec (grid_point j) (grid_point i)) as [l | l].
    - refine (ae_of_all mu _ _). intros x p. apply Empty_rec. linarith.
    - refine (ae_mono mu _ _ _ (ae_upc_bounded _ _ l hK)). intros x t _ co.
      strip_truncations. destruct t as [c hc].
      exact (not_crosses_often _ _ l (fun k => Y k x) c hc co).
  Qed.

  (** * 3. The lower limit of [|Y|] *)

  Definition abs_liminf `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : ennreal := liminf_e (fun n => of_real (Rabs (Y n x))).

  Example abs_liminf_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : abs_liminf x = sup_seq (fun N => inf_e (fun k => of_real (Rabs (Y (k + N)%nat x))))
    := idpath.

  Global Instance measurable_abs_liminf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsSubMartingale0 : !IsSubMartingale mu F Y} : IsMeasurableMap abs_liminf.
  Proof.
    unfold abs_liminf, liminf_e.
    exact (measurable_sup_seq _ (fun N => measurable_inf_e (fun k x => of_real (Rabs (Y (k + N)%nat x)))
                                            (fun k => measurable_of_real _))).
  Qed.

  Lemma lintegral_abs_liminf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : lintegral mu abs_liminf ≤ of_real K.
  Proof.
    refine (transitivity (fatou mu (fun n x => of_real (Rabs (Y n x))) (fun n => _)) _).
    unfold liminf_e. apply sup_seq_le. intros N.
    exact (transitivity (inf_e_le _ O) (lintegral_abs_le hK (O + N))).
  Qed.

  Lemma ae_often_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : ae mu (fun x => merely {M : R & infinitely (fun n => Rabs (Y n x) ≤ M)}).
  Proof.
    refine (ae_mono mu _ _ _ (ae_finite_of_lintegral mu abs_liminf
                                (finite_le _ _ (lintegral_abs_liminf hK) (of_real_ne_infty K)))).
    intros x h. revert h. pose proof (fun N => le_sup_seq
      (fun N => inf_e (fun k => of_real (Rabs (Y (k + N)%nat x)))) N) as l.
    change (forall N, inf_e (fun k => of_real (Rabs (Y (k + N)%nat x))) ≤ abs_liminf x) in l.
    revert l. destruct (abs_liminf x) as [t | []]; intros l h; [| destruct (h idpath)].
    apply tr. exists (t.1 + 1). intros N.
    destruct (LEM (merely {n : nat & prod (N <= n)%nat (Rabs (Y n x) ≤ t.1 + 1)}) _)
      as [w | ne]; [exact w |].
    apply Empty_rec.
    assert (g : of_real (t.1 + 1) ≤ inl t).
    { refine (transitivity _ (l N)). apply le_inf_e. intros k. apply of_real_le.
      destruct (Rle_lt_dec (Rabs (Y (k + N)%nat x)) (t.1 + 1)) as [q | q].
      - destruct (ne (tr (k + N; (leq_add_l N k, q)))%nat).
      - exact (Rlt_le_incl _ _ q). }
    pose proof (fst (of_real_le_iff _ t) g). linarith.
  Qed.

  (** * 4. Convergence *)

  Lemma ae_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : ae mu (fun x => Cauchy_crit (fun n => Y n x)).
  Proof.
    refine (ae_mono mu _ _ _ (ae_and mu _ _ (ae_no_grid_crossing hK) (ae_often_bounded hK))).
    intros x [h t]. apply cauchy_merely. refine (Trunc_functor (-1) _ t). intros [M hM].
    exact (cauchy_of_no_crossing _ h M hM).
  Qed.

  Definition mart_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : X -> R := ae_lim mu Y (ae_cauchy hK).

  Example mart_lim_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      (x : X) : mart_lim hK x = ae_lim mu Y (ae_cauchy hK) x := idpath.

  Theorem mart_lim_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : ae mu (fun x => Un_cv (fun n => Y n x) (mart_lim hK x)).
  Proof.
    exact (Build_ae mu (ae_null (ae_cauchy hK)) (ae_measurable (ae_cauchy hK)) (ae_zero (ae_cauchy hK))
             (ae_lim_cv mu Y (ae_cauchy hK))).
  Qed.

  Lemma lintegral_mart_lim_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : lintegral mu (fun x => of_real (Rabs (mart_lim hK x))) ≤ of_real K.
  Proof.
    refine (transitivity (lintegral_ae_le mu _ abs_liminf _) (lintegral_abs_liminf hK)).
    refine (ae_mono mu _ _ _ (mart_lim_cv hK)). intros x c.
    exact (of_real_le_liminf_cv _ _ (cv_cvabs _ _ c)).
  Qed.

  Global Instance integrable_mart_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K) : IsIntegrable mu (mart_lim hK).
  Proof.
    split; [exact _ |]. exact (finite_le _ _ (lintegral_mart_lim_le hK) (of_real_ne_infty K)).
  Qed.

  Theorem integral_abs_mart_lim_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
      : integral mu (fun x => Rabs (mart_lim hK x)) ≤ K.
  Proof.
    pose proof (hK O). pose proof (integral_nonneg mu _ (fun x => Rabs_pos (Y O x))).
    rewrite (integral_nonneg_eq mu _ (fun x => Rabs_pos _)).
    rewrite <- (to_real_of_real K ltac:(linarith)).
    exact (to_real_mono _ _ (lintegral_mart_lim_le hK) (of_real_ne_infty K)).
  Qed.

  Theorem martingale_convergence `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsSubMartingale0 : !IsSubMartingale mu F Y}
      (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
    : {L : X -> R & (IsIntegrable mu L * ae mu (fun x => Un_cv (fun n => Y n x) (L x)))%type}.
  Proof. exact (mart_lim hK; (_, (mart_lim_cv hK))). Qed.

End MartingaleConvergence.
