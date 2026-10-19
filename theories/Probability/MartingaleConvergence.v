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
    measure. Durrett, Theorem 4.2.11, for the proof shape.

    Contents:
    1. Integrals of non-negative functions
    2. Finitely many upcrossings
    3. The lower limit of [|Y|]
    4. Convergence

    Layer: Probability.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Abs; Analysis
    Sequences, CauchyComplete, AbsoluteSeries, LimitAlgebra; Numbers
    Linarith; Measure SigmaAlgebra, MeasurableMap, Borel, ExtendedReal,
    ExtendedSup, ExtendedSupSet, ExtendedSeries, Measure, MeasurableExtended, Integral,
    IntegralAdditive, IntegralAE, IntegralScaling, Integrable,
    IntegralLinear, AlmostEverywhere, AELimit, ExtendedLimits,
    LebesgueHalfLine, RealDense; Probability Filtration, Martingale,
    Upcrossings, UpcrossingStates, UpcrossingInequality, Oscillation,
    UpcrossingCount; Hierarchy Operations, Notations, Orders,
    OrderedRing, HPropLattice, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Analysis Require Import Sequences CauchyComplete AbsoluteSeries LimitAlgebra.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSupSet ExtendedSeries Measure MeasurableExtended Integral IntegralAdditive IntegralAE IntegralScaling
  Integrable IntegralLinear AlmostEverywhere AELimit ExtendedLimits LebesgueHalfLine RealDense.
From Quince.Probability Require Import Filtration Martingale Upcrossings UpcrossingStates
  UpcrossingInequality Oscillation UpcrossingCount.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section MartingaleConvergence.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : forall U, mu U <> infty)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
    (Y : nat -> X -> R) `{!IsSubMartingale mu F Y}
    (K : R) (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K).

  (** * 1. Integrals of non-negative functions *)

  Lemma of_real_finite (y : R) : of_real y <> infty.
  Proof. unfold of_real. destruct (Rle_lt_dec y 0); intros q; exact (inl_ne_inr _ _ q). Qed.

  Lemma lintegral_of_integral (f : X -> R) `{!IsIntegrable mu f} (h : forall x, 0 ≤ f x)
    : lintegral mu (fun x => of_real (f x)) = of_real (integral mu f).
  Proof. rewrite (integral_nonneg_eq mu f h). exact (of_real_to_real _ (integrable_pos mu f))^. Qed.

  Lemma lintegral_abs_le (n : nat) : lintegral mu (fun x => of_real (Rabs (Y n x))) ≤ of_real K.
  Proof.
    rewrite (lintegral_of_integral _ (fun x => Rabs_pos _)). exact (of_real_le _ _ (hK n)).
  Qed.

  (** * 2. Finitely many upcrossings *)

  Section Count.

    Context (a b : R) (hab : a < b).

    Let U := upc_U a b Y.

    Local Instance integrable_U (n : nat) : IsIntegrable mu (U n)
      := integrable_upc_U mu hfin F a b Y (process_adapted mu F (Y := Y)) n.

    Lemma upc_U_bound (n : nat)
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

    Definition upc_sup (x : X) : ennreal := sup_seq (fun n => of_real (U n x)).

    Lemma upc_sup_finite : lintegral mu upc_sup <> infty.
    Proof.
      pose (C := (K + integral mu (fun _ => Rabs a)) * / (b - a)).
      assert (pba : 0 < b - a) by linarith.
      refine (finite_le _ (of_real C) _ (of_real_finite C)).
      unfold upc_sup. rewrite (lintegral_sup_seq mu _ (fun n => _)
                                 (fun n x => of_real_le _ _ (upc_count_succ a b _ n))).
      apply sup_seq_le. intros n.
      rewrite (lintegral_of_integral (U n) (fun x => upc_count_nonneg a b _ n)).
      apply of_real_le. pose proof (upc_U_bound n) as l. unfold C.
      refine (Rle_trans _ _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pba)) l)).
      refine (Rle_rewrite_l _ (Rle_refl _)).
      transitivity (integral mu (U n) * ((b - a) / (b - a))); [ring_paths |].
      rewrite (Rinv_l (b - a) (fun e => Rlt_irrefl 0 (Rlt_rewrite_r e pba))). ring_paths.
    Qed.

    Example upc_sup_at (x : X) : upc_sup x = sup_seq (fun n => of_real (U n x)) := idpath.

    Local Instance measurable_upc_sup : IsMeasurableMap upc_sup.
    Proof.
      exact (measurable_sup_seq (fun n x => of_real (U n x)) (fun n => measurable_of_real (U n))).
    Qed.

    Lemma ae_upc_bounded : ae mu (fun x => merely {c : R & forall n, U n x ≤ c}).
    Proof.
      refine (ae_mono mu _ _ _ (ae_finite_of_lintegral mu upc_sup upc_sup_finite)).
      intros x h. revert h. pose proof (fun n => le_sup_seq (fun n => of_real (U n x)) n) as l.
      change (forall n, of_real (U n x) ≤ upc_sup x) in l. revert l.
      destruct (upc_sup x) as [t | []]; intros l h; [| destruct (h idpath)].
      apply tr. exists t.1. intros n. exact (fst (of_real_le_iff _ t) (l n)).
    Qed.

  End Count.

  Lemma ae_no_grid_crossing : ae mu (fun x => no_grid_crossing (fun n => Y n x)).
  Proof.
    refine (ae_countable mu (fun i x => forall j, grid_point i < grid_point j
                               -> ~ crosses_often (fun n => Y n x) (grid_point i) (grid_point j))
              (fun i => ae_countable mu _ (fun j => _))).
    destruct (Rle_lt_dec (grid_point j) (grid_point i)) as [l | l].
    - refine (ae_of_all mu _ _). intros x p. apply Empty_rec. linarith.
    - refine (ae_mono mu _ _ _ (ae_upc_bounded _ _ l)). intros x t _ co.
      strip_truncations. destruct t as [c hc].
      exact (not_crosses_often _ _ l (fun k => Y k x) c hc co).
  Qed.

  (** * 3. The lower limit of [|Y|] *)

  Definition abs_liminf (x : X) : ennreal := liminf_e (fun n => of_real (Rabs (Y n x))).

  Example abs_liminf_at (x : X)
    : abs_liminf x = sup_seq (fun N => inf_e (fun k => of_real (Rabs (Y (k + N)%nat x))))
    := idpath.

  Global Instance measurable_abs_liminf : IsMeasurableMap abs_liminf.
  Proof.
    unfold abs_liminf, liminf_e.
    exact (measurable_sup_seq _ (fun N => measurable_inf_e (fun k x => of_real (Rabs (Y (k + N)%nat x)))
                                            (fun k => measurable_of_real _))).
  Qed.

  Lemma lintegral_abs_liminf : lintegral mu abs_liminf ≤ of_real K.
  Proof.
    refine (transitivity (fatou mu (fun n x => of_real (Rabs (Y n x))) (fun n => _)) _).
    unfold liminf_e. apply sup_seq_le. intros N.
    exact (transitivity (inf_e_le _ O) (lintegral_abs_le (O + N))).
  Qed.

  Lemma ae_often_bounded : ae mu (fun x => merely {M : R & often (fun n => Rabs (Y n x) ≤ M)}).
  Proof.
    refine (ae_mono mu _ _ _ (ae_finite_of_lintegral mu abs_liminf
                                (finite_le _ _ lintegral_abs_liminf (of_real_finite K)))).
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

  Lemma ae_cauchy : ae mu (fun x => Cauchy_crit (fun n => Y n x)).
  Proof.
    refine (ae_mono mu _ _ _ (ae_and mu _ _ ae_no_grid_crossing ae_often_bounded)).
    intros x [h t]. apply cauchy_merely. refine (Trunc_functor (-1) _ t). intros [M hM].
    exact (cauchy_of_no_crossing _ h M hM).
  Qed.

  Definition mart_lim : X -> R := ae_lim mu Y ae_cauchy.

  Example mart_lim_at (x : X) : mart_lim x = ae_lim mu Y ae_cauchy x := idpath.

  Theorem mart_lim_cv : ae mu (fun x => Un_cv (fun n => Y n x) (mart_lim x)).
  Proof.
    exact (Build_ae mu (ae_null ae_cauchy) (ae_measurable ae_cauchy) (ae_zero ae_cauchy)
             (ae_lim_cv mu Y ae_cauchy)).
  Qed.

  Lemma lintegral_mart_lim_le : lintegral mu (fun x => of_real (Rabs (mart_lim x))) ≤ of_real K.
  Proof.
    refine (transitivity (lintegral_ae_le mu _ abs_liminf _) lintegral_abs_liminf).
    refine (ae_mono mu _ _ _ mart_lim_cv). intros x c.
    exact (of_real_le_liminf_cv _ _ (cv_cvabs _ _ c)).
  Qed.

  Global Instance integrable_mart_lim : IsIntegrable mu mart_lim.
  Proof.
    split; [exact _ |]. exact (finite_le _ _ lintegral_mart_lim_le (of_real_finite K)).
  Qed.

  Theorem integral_abs_mart_lim_le : integral mu (fun x => Rabs (mart_lim x)) ≤ K.
  Proof.
    pose proof (hK O). pose proof (integral_nonneg mu _ (fun x => Rabs_pos (Y O x))).
    rewrite (integral_nonneg_eq mu _ (fun x => Rabs_pos _)).
    rewrite <- (to_real_of_real K ltac:(linarith)).
    exact (to_real_mono _ _ lintegral_mart_lim_le (of_real_finite K)).
  Qed.

  Theorem martingale_convergence
    : {L : X -> R & (IsIntegrable mu L * ae mu (fun x => Un_cv (fun n => Y n x) (L x)))%type}.
  Proof. exact (mart_lim; (_, mart_lim_cv)). Defined.

End MartingaleConvergence.
