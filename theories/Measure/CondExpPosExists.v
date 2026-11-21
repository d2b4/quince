(** The conditional expectation of a non-negative [[0, ∞]]-valued
    function exists. Over a measure with every set of finite measure,
    the simple approximations [uₙ] of a measurable [f : X → [0, ∞]] are
    bounded, so integrable, and have integrable [G]-measurable
    conditional expectations [gₙ] (CondExpL1Exists), picked by countable
    choice. They increase almost everywhere, as the [uₙ] increase, so
    their running maxima [hₙ] increase everywhere and agree with them
    almost everywhere. The supremum of the [hₙ] is [G]-measurable, and
    by monotone convergence its integral over a set [A] of [G] is the
    supremum of those of the [uₙ], the integral of [f] over [A].

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([NonNegCondexp], [NonNegCondexp_cond_exp],
    [NonNegCondexp_direct_almost_increasing]; the module names no
    author; IBM's FormalML project).
    Changes: for [[0, ∞]]-valued [f], not only real ones; the running
    maxima of the conditional expectations of the simple approximations
    rather than the almost everywhere increasing sequence itself;
    stated as mere existence, the representatives picked by
    [HasTrChoice 0 nat].

    Contents:
    1. Integrals of non-negative real functions over sets
    2. The simple approximations
    3. Existence

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`NonNegCondexp_direct`, `NonNegCondexp_direct_almost_increasing`,
    `NonNegCondexp`, `NonNegCondexp_cond_exp`, lines 4845-4867 and 5325-5358
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSup ExtendedSeries Measure MeasurableReal MeasurableExtended
  SimpleFunction SimpleIntegral SimpleRep ExtendedScaling ExtendedToReal Integral
  IntegralAdditive IntegralScaling LpSums L2Inner Integrable IntegralLinear LpIntegrable
  IndicatorReal AlmostEverywhere IntegralAE CondExpSets IntegrableSets
  DominatedConvergence SimpleApproximation CondExpL1Exists ExtendedSets.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section CondExpPosExists.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
    (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  (** * 1. Integrals of non-negative real functions over sets *)

  Lemma lintegral_of_real_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsIntegrable mu f} (h : ae mu (fun x => 0 ≤ f x))
    : lintegral mu (fun x => of_real (f x)) = of_real (integral mu f).
  Proof.
    assert (z : forall x, 0 ≤ f x -> of_real (- f x) = 0)
      by (intros x l; apply of_real_nonpos; linarith).
    unfold integral. rewrite (lintegral_ae_eq mu (fun x => of_real (- f x)) (fun _ => 0) (ae_mono mu _ _ z h)).
    rewrite (lintegral_zero mu), to_real_zero.
    assert (e : forall a : R, a - 0 = a) by (intros a; cring_paths). rewrite e.
    refine (of_real_to_real _ _)^. intros q.
    pose proof (lintegral_mono mu (fun x => of_real (f x)) (fun x => of_real (Rabs (f x)))
                  (fun x => of_real_le _ _ (Rle_abs _))) as l.
    rewrite q in l. apply (integrable_finite mu).
    exact (antisymmetry (≤) _ _ (le_infty _) l).
  Qed.

  Lemma of_real_mult_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (A : X -> HProp) (x : X)
    : of_real y * indicator A x = of_real (y * rind A x).
  Proof.
    rewrite <- of_real_rind, ennreal_mult_comm, (of_real_mult_nonneg _ _ (rind_nonneg A x)).
    apply ap. cring_paths.
  Qed.

  (** A [G]-measurable conditional expectation [g] of a non-negative integrable [f] has the
      integrals of [f] over the sets of [G] in [[0, ∞]] too. *)
  Lemma lset_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : X -> R) `{!IsIntegrable mu f} `{!IsIntegrable mu g}
    (hf : forall x, 0 ≤ f x) (mg : @IsMeasurableMap X R G _ g)
    (p : forall A (gA : G A), integral mu (fun x => g x * rind A x) = integral mu (fun x => f x * rind A x))
    (A : X -> HProp) (gA : G A)
    : lintegral mu (fun x => of_real (g x) * indicator A x)
      = lintegral mu (fun x => of_real (f x) * indicator A x).
  Proof.
    assert (ng : ae mu (fun x => 0 ≤ g x)).
    { refine (ae_nonneg_of_sets mu G sG sub g mg (fun B gB => _)). rewrite (p B gB).
      exact (integral_nonneg mu _ (fun x => Rmult_le_pos _ _ (hf x) (rind_nonneg B x))). }
    pose proof (integrable_mult_rind mu f A (sub A gA)). pose proof (integrable_mult_rind mu g A (sub A gA)).
    rewrite !(lintegral_ext mu _ _ (fun x => of_real_mult_indicator _ A x)).
    rewrite (lintegral_of_real_ae (fun x => f x * rind A x)
               (ae_of_all mu _ (fun x => Rmult_le_pos _ _ (hf x) (rind_nonneg A x)))).
    rewrite (lintegral_of_real_ae (fun x => g x * rind A x)
               (ae_mono mu _ _ (fun x l => Rmult_le_pos _ _ l (rind_nonneg A x)) ng)).
    exact (ap of_real (p A gA)).
  Qed.

  (** * 2. The simple approximations *)

  Fixpoint approx_cap `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R
    := match n with O => grid_level 0 | S n => Rmax (approx_cap n) (grid_level (S n)) end.

  Example approx_cap_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : approx_cap 0 = grid_level 0 := idpath.

  Lemma approx_le_cap `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : ennreal) (n : nat) : approx a n ≤ approx_cap n.
  Proof.
    assert (st : forall i, step (grid_level i) a ≤ grid_level i).
    { intros i. destruct (step_cases (grid_level i) a) as [e | e]; rewrite e;
        [exact (Rle_refl _) | exact (grid_level_nonneg i)]. }
    induction n as [| n IH]; [exact (st 0%nat) |].
    exact (Rmax_lub _ _ _ (Rle_trans _ _ _ IH (Rmax_l _ _)) (Rle_trans _ _ _ (st _) (Rmax_r _ _))).
  Qed.

  Lemma islp_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsMeasurableMap f} (c : R) (c0 : 0 ≤ c)
    (b : forall x, Rabs (f x) ≤ c) : IsLp mu 2 f.
  Proof.
    pose proof (integrable_square_l2 mu (fun _ : X => c) (IsLp0 := islp_const mu hfin c)).
    apply islp_two_of_square; [exact _ |].
    refine (integrable_dominated mu _ (fun _ => c * c) _). intros x.
    rewrite (Rabs_pos_eq (c * c) (Rmult_le_pos _ _ c0 c0)), Rabs_mult.
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) (b x))
             (Rmult_le_compat_r _ _ _ c0 (b x))).
  Qed.

  Global Instance islp_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> ennreal) `{!IsMeasurableMap f} (n : nat)
    : IsLp mu 2 (fun x => approx (f x) n).
  Proof.
    refine (islp_bounded _ (approx_cap n) (Rle_trans _ _ _ (approx_nonneg 0 n) (approx_le_cap 0 n)) _).
    intros x. rewrite (Rabs_pos_eq _ (approx_nonneg _ _)). exact (approx_le_cap _ _).
  Qed.

  Lemma sup_seq_mult_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) (A : X -> HProp) (x : X)
    : sup_seq (fun n => u n * indicator A x) = sup_seq u * indicator A x.
  Proof.
    destruct (LEM (A x) _) as [a | a].
    - rewrite (indicator_in A x a), ennreal_mult_one_r.
      exact (ap sup_seq (path_forall _ _ (fun n => ennreal_mult_one_r (u n)))).
    - rewrite (indicator_out A x a), ennreal_mult_zero_r.
      rewrite (path_forall _ _ (fun n => ennreal_mult_zero_r (u n))). exact (sup_seq_const 0).
  Qed.

  (** * 3. Existence *)

  Fixpoint run_max `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : nat -> X -> R) (n : nat) (x : X) : R
    := match n with O => g 0%nat x | S n => Rmax (run_max g n x) (g (S n) x) end.

  Example run_max_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : nat -> X -> R) (x : X) : run_max g 0 x = g 0%nat x := idpath.

  Lemma measurable_run_max `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : nat -> X -> R) (mg : forall n, @IsMeasurableMap X R G _ (g n))
    (n : nat) : @IsMeasurableMap X R G _ (run_max g n).
  Proof.
    induction n as [| n IH]; [exact (mg 0%nat) |].
    exact (@measurable_real_max X G sG _ _ (run_max g n) (g (S n)) IH (mg (S n))).
  Qed.

  Lemma run_max_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (g : nat -> X -> R) (inc : forall n, ae mu (fun x => g n x ≤ g (S n) x)) (n : nat)
    : ae mu (fun x => run_max g n x = g n x).
  Proof.
    induction n as [| n IH]; [exact (ae_of_all mu _ (fun x => idpath)) |].
    refine (ae_mono mu _ _ _ (ae_and mu _ _ IH (inc n))). intros x [e l]. cbn. rewrite e.
    exact (Rmax_right _ _ l).
  Qed.

  Theorem cond_exp_pos_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> ennreal) `{!IsMeasurableMap f}
    : merely {g : X -> ennreal & prod (@IsMeasurableMap X ennreal G _ g)
               (forall A (gA : G A), lintegral mu (fun x => g x * indicator A x)
                                     = lintegral mu (fun x => f x * indicator A x))}.
  Proof.
    pose (u := fun n x => approx (f x) n).
    pose proof (fun n => integrable_l2 mu hfin (u n) : IsIntegrable mu (u n)) as iu.
    pose (B := fun n => {g : X -> R & prod (@IsMeasurableMap X R G _ g) (prod (IsIntegrable mu g)
                 (forall A (gA : G A),
                    integral mu (fun x => g x * rind A x) = integral mu (fun x => u n x * rind A x)))}).
    assert (hB : forall n, IsHSet (B n)).
    { intros n. pose proof (ishprop_ismeasurablemap (H := G) (Y := R)). unfold B. exact _. }
    refine (Trunc_rec (fun r : forall n, B n => _)
              (hasochoice B hB (fun n => cond_exp_l1_exists mu hfin G sG sub (u n)))).
    pose (g := fun n => (r n).1).
    pose proof (fun n => fst (r n).2 : @IsMeasurableMap X R G _ (g n)) as mg.
    pose proof (fun n => fst (snd (r n).2) : IsIntegrable mu (g n)) as ig.
    pose proof (fun n => snd (snd (r n).2)) as pg. cbn beta in pg. change (forall n A (gA : G A),
      integral mu (fun x => g n x * rind A x) = integral mu (fun x => u n x * rind A x)) in pg.
    assert (inc : forall n, ae mu (fun x => g n x ≤ g (S n) x)).
    { intros n.
      assert (mD : @IsMeasurableMap X R G _ (fun x => g (S n) x - g n x))
        by exact (@measurable_real_plus X G sG _ _ (g (S n)) (fun x => - g n x) (mg (S n))
                    (@measurable_real_opp X G sG _ _ (g n) (mg n))).
      refine (ae_mono mu _ _ _ (ae_nonneg_of_sets mu G sG sub (fun x => g (S n) x - g n x) mD _)).
      - intros x l. cbn in l. linarith.
      - intros A gA. pose proof (integrable_mult_rind mu (g n) A (sub A gA)).
        pose proof (integrable_mult_rind mu (g (S n)) A (sub A gA)).
        rewrite (path_forall _ _ (fun x => (ltac:(cring_paths)
                   : (g (S n) x - g n x) * rind A x = g (S n) x * rind A x - g n x * rind A x))).
        rewrite (integral_minus mu (fun x => g (S n) x * rind A x) (fun x => g n x * rind A x)).
        rewrite (pg (S n) A gA), (pg n A gA).
        pose proof (integrable_mult_rind mu (u n) A (sub A gA)).
        pose proof (integrable_mult_rind mu (u (S n)) A (sub A gA)).
        assert (l : integral mu (fun x => u n x * rind A x) ≤ integral mu (fun x => u (S n) x * rind A x)).
        { apply integral_mono; [exact _ | exact _ | exact _ |]. intros x.
          exact (Rmult_le_compat_r _ _ _ (rind_nonneg A x) (approx_succ _ _)). }
        linarith. }
    pose (h := run_max g). pose proof (measurable_run_max g mg) as mh.
    pose (gs := fun x => sup_seq (fun n => of_real (h n x))).
    pose proof (@measurable_sup_seq X G sG _ _ (fun n x => of_real (h n x))
                  (fun n => @measurable_of_real X G sG _ _ (h n) (mh n))) as mgs.
    refine (tr (gs; (mgs, fun A gA => _))). pose proof (sub A gA) as mA.
    assert (amb : forall n, IsMeasurableMap (h n)) by (intros n V mV; exact (sub _ (mh n V mV))).
    assert (mhA : forall n, IsMeasurableMap (fun x => of_real (h n x) * indicator A x))
      by (intros n; pose proof (amb n); exact (measurable_mult_indicator _ A mA)).
    assert (muA : forall n, IsMeasurableMap (fun x => of_real (u n x) * indicator A x))
      by (intros n; exact (measurable_mult_indicator _ A mA)).
    assert (e : forall n, lintegral mu (fun x => of_real (h n x) * indicator A x)
                          = lintegral mu (fun x => of_real (u n x) * indicator A x)).
    { intros n.
      rewrite (lintegral_ae_eq mu _ (fun x => of_real (g n x) * indicator A x)
                 (ae_mono mu _ _ (fun x e => ap (fun t => of_real t * indicator A x) e)
                    (run_max_ae g inc n))).
      exact (lset_of_real (u n) (g n) (fun x => approx_nonneg _ _) (mg n) (pg n) A gA). }
    refine (lintegral_ext mu _ _ (fun x => (sup_seq_mult_indicator (fun n => of_real (h n x)) A x)^) @ _).
    refine (lintegral_sup_seq mu (fun n x => of_real (h n x) * indicator A x) mhA
              (fun n x => ennreal_mult_le_compat_r _ _ _ (of_real_le _ _ (Rmax_l _ _))) @ _).
    refine (ap sup_seq (path_forall _ _ e) @ _).
    refine ((lintegral_sup_seq mu (fun n x => of_real (u n x) * indicator A x) muA
               (fun n x => ennreal_mult_le_compat_r _ _ _ (approx_succ_e _ _)))^ @ _).
    apply lintegral_ext. intros x. rewrite (sup_seq_mult_indicator (fun n => of_real (u n x)) A x).
    exact (ap (fun t => t * indicator A x) (sup_seq_approx (f x))).
  Qed.

End CondExpPosExists.
