(** The conditional expectation of an integrable function exists. Over
    a measure with every set of finite measure, the truncations [fₙ] of
    an integrable [f] are in [L²] (IntegrableTruncation), so they have
    conditional expectations, with [G]-measurable representatives [gₙ]
    picked by countable choice. As the conditional expectation does
    not increase the [L¹] norm (CondExpSets), the [gₙ] are Cauchy in
    [L¹] over [G], so they converge in [L¹] to a [G]-measurable [g]
    (LpComplete). For [A] in [G], [∫ gₙ 1_A = ∫ fₙ 1_A], and the two
    sides converge to [∫ g 1_A] and [∫ f 1_A] (IntegrableSets), which are
    therefore equal.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([NonNegCondexp], [ConditionalExpectation], [Condexp_cond_exp]; the
    module names no author; IBM's FormalML project).
    Changes: the [L¹] limit of the conditional expectations of the
    truncations, rather than the monotone limits of those of the
    positive and negative parts; stated as mere existence, the
    representatives picked by [HasTrChoice 0 nat].

    Contents:
    1. The conditional expectations of the truncations
    2. Existence

    Layer: Measure.
    Dependencies: IntegrableTruncation, IntegrableSets, CondExpSets,
    CondExpOrder, CondExpL2, L2Sub, L2Hilbert, L2Inner, SubSigma,
    LpSpaceComplete, LpComplete, LpSpace, LpIntegrable, IndicatorReal,
    IntegralLinear, Integrable, MeasurableReal, Measure, Borel,
    MeasurableMap, SigmaAlgebra, ExtendedReal; Analysis Sequences;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    Dist; Algebra Module; Hierarchy Operations, Notations, Orders; HoTT
  Basics, Types, Truncations, ExcludedMiddle, Hierarchy/Projective,
    Spaces.Nat.Core.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LpIntegrable IndicatorReal LpSpace LpComplete LpSpaceComplete SubSigma
  L2Inner L2Hilbert L2Sub CondExpL2 CondExpOrder CondExpSets IntegrableSets IntegrableTruncation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpL1Exists.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (hfin : forall U, mu U <> infty)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation E := (cond_exp mu G sG sub).

  (** * 1. The conditional expectations of the truncations *)

  Definition lpf_trunc (f : X -> R) `{!IsIntegrable mu f} (n : nat) : LpFun mu 2
    := Build_LpFun mu 2 (trunc f n) (islp_trunc mu f hfin n).

  Example lpf_trunc_at (f : X -> R) `{!IsIntegrable mu f} (n : nat) (x : X)
    : lpf_trunc f n x = f x * rind (trunc_set f n) x := idpath.

  (** For representatives of the conditional expectations of two classes, [∫ |g - g'|]
      is at most [∫ |f - f'|]. *)
  Lemma cond_exp_l1_dist (f f' g g' : LpFun mu 2)
    (hg : lp_class mu 2 g = E (lp_class mu 2 f)) (hg' : lp_class mu 2 g' = E (lp_class mu 2 f'))
    : integral mu (fun x => Rabs (g x - g' x)) ≤ integral mu (fun x => Rabs (f x - f' x)).
  Proof.
    pose (D := lpf_plus mu 2 one_le_two f (lpf_scal mu 2 (- (1 : R)) f')).
    pose (D' := lpf_plus mu 2 one_le_two g (lpf_scal mu 2 (- (1 : R)) g')).
    assert (hD : lp_class mu 2 D' = E (lp_class mu 2 D)).
    { change (lp_class mu 2 g + scalar (- (1 : R)) (lp_class mu 2 g')
              = E (lp_class mu 2 f + scalar (- (1 : R)) (lp_class mu 2 f'))).
      rewrite (cond_exp_plus mu G sG sub), (cond_exp_scalar mu G sG sub), hg, hg'. reflexivity. }
    pose proof (cond_exp_l1 mu hfin G sG sub D D' hD) as l.
    assert (e : forall a b : X -> R,
               (fun x => Rabs (a x + - (1 : R) * b x)) = fun x => Rabs (a x - b x)).
    { intros a b. apply path_forall. intros x. apply ap. ring_paths. }
    change (integral mu (fun x => Rabs (g x + - (1 : R) * g' x))
            ≤ integral mu (fun x => Rabs (f x + - (1 : R) * f' x))) in l.
    rewrite !e in l. exact l.
  Qed.

  (** * 2. Existence *)

  Theorem cond_exp_l1_exists (f : X -> R) `{!IsIntegrable mu f}
    : merely {g : X -> R & prod (@IsMeasurableMap X R G _ g) (prod (IsIntegrable mu g)
               (forall A (gA : G A),
                  integral mu (fun x => g x * rind A x) = integral mu (fun x => f x * rind A x)))}.
  Proof.
    pose (B := fun n => {g : LpFun mu 2 & (@IsMeasurableMap X R G _ g
                         * (lp_class mu 2 g = E (lp_class mu 2 (lpf_trunc f n))))%type}).
    assert (hB : forall n, IsHSet (B n)).
    { intros n. pose proof (ishprop_ismeasurablemap (H := G) (Y := R)).
      pose proof (ishset_lpfun mu 2). unfold B. exact _. }
    refine (Trunc_rec (fun r : forall n, B n => _)
              (hasochoice B hB (fun n => fst (l2_sub_iff mu G _) (cond_exp_mem mu G sG sub _)))).
    pose (F := fun n => lp_fun mu 2 (r n).1).
    pose proof (fun n => fst (r n).2) as mF. pose proof (fun n => snd (r n).2) as eF.
    pose proof (fun n => lp_fun_islp mu 2 (r n).1) as lF.
    assert (iA : forall n, IsIntegrable mu (F n))
      by (intros n; exact (integrable_l2 mu hfin (F n) (IsLp0 := lF n))).
    assert (iF : forall n, @IsLp _ _ X G mu 1 (F n)).
    { intros n. exact (islp_of_sub (H1 := G) _ _ sub mu _ 1 Rlt_0_1 (F n) (IsMeasurableMap0 := mF n)
                         (islp_one_of_integrable mu (F n) (IsIntegrable0 := iA n))). }
    assert (mD : forall a b : X -> R, @IsMeasurableMap X R G _ a -> @IsMeasurableMap X R G _ b
                 -> @IsMeasurableMap X R G _ (fun x => a x - b x)).
    { intros a b ma mb. exact (measurable_real_plus (H1 := G) a (fun x => - b x)
                                 (IsMeasurableMap1 := measurable_real_opp (H1 := G) b)). }
    assert (nD : forall a b : X -> R, @IsMeasurableMap X R G _ a -> @IsMeasurableMap X R G _ b
               -> @lp_norm _ _ X G mu 1 (fun x => a x - b x) = integral mu (fun x => Rabs (a x - b x))).
    { intros a b ma mb.
      rewrite <- (lp_norm_sub (H1 := G) _ _ sub mu _ 1 Rlt_0_1 _ (IsMeasurableMap0 := mD _ _ ma mb)).
      exact (lp_norm_one mu _). }
    assert (cF : @IsLpCauchy _ _ X G mu 1 F).
    { intros e he. pose proof (trunc_cauchy mu f e he) as c. strip_truncations. destruct c as [N hN].
      refine (tr (N; fun m n hm hn => _)). rewrite (nD _ _ (mF m) (mF n)).
      exact (Rle_lt_trans _ _ _ (cond_exp_l1_dist (lpf_trunc f m) (lpf_trunc f n) (r m).1 (r n).1
                                   (eF m) (eF n)) (hN m n hm hn)). }
    pose proof (ismeasure_sub (H1 := G) _ sub mu _) as muG.
    destruct (lp_cauchy_limit (H1 := G) (IsMeasure0 := muG) mu 1 (Rle_refl 1) F cF (hF := iF))
      as [g [ig lg]].
    assert (mg : @IsMeasurableMap X R G _ g) by (destruct ig as [a b]; exact a).
    pose proof (integrable_of_islp_one mu g (IsLp0 := islp_sub (H1 := G) _ _ sub mu _ 1 g (IsLp0 := ig)))
      as iga.
    refine (tr (g; (mg, (iga, fun A gA => _)))).
    assert (cvF : Un_cv (fun n => integral mu (fun x => Rabs (F n x - g x))) 0).
    { intros e he. pose proof (lg e he) as l. strip_truncations. destruct l as [N hN].
      refine (tr (N; fun n hn => _)). pose proof (hN n hn) as q. rewrite (nD _ _ mg (mF n)) in q.
      rewrite (path_forall _ _ (fun x => Rabs_minus_sym (g x) (F n x))) in q. unfold Rdist.
      assert (z : integral mu (fun x => Rabs (F n x - g x)) - 0
                  = integral mu (fun x => Rabs (F n x - g x))) by ring_paths.
      rewrite z, (Rabs_pos_eq _ (integral_nonneg mu _ (fun x => Rabs_pos _))). exact q. }
    pose proof (set_integral_cv mu F g cvF A (sub A gA)) as c1.
    pose proof (set_integral_cv mu (trunc f) f (trunc_cv mu f) A (sub A gA)) as c2.
    assert (e : (fun n => integral mu (fun x => F n x * rind A x))
                = (fun n => integral mu (fun x => trunc f n x * rind A x))).
    { apply path_forall. intros n.
      pose proof (cond_exp_set mu hfin G sG sub (lp_class mu 2 (lpf_trunc f n)) A gA) as q.
      rewrite <- (eF n) in q. exact q. }
    rewrite e in c1. exact (UL_sequence _ _ _ c1 c2).
  Qed.

End CondExpL1Exists.
