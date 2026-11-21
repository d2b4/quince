(** The conditional expectation in [L²] over a finite measure, by its
    integrals over sets. When every set has finite measure, indicators
    and constants are in [L²], and so is every [L²] function in [L¹].
    The conditional expectation [E u] then has the integrals of [u] over
    the sets of [G], [∫_A E u = ∫_A u], and it is the only [G]-measurable
    class that does: a [G]-measurable [h] with [∫_A h = 0] for every [A]
    in [G] vanishes almost everywhere, as the sets where it is positive
    and where it is negative are in [G]. It fixes constants, keeps the
    integral, and does not increase the [L¹] norm.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([conditional_expectation_L2fun_eq3],
    [conditional_expectation_L2fun_unique2],
    [conditional_expectation_L2fun_const], [Condexp_Expectation]; the
    module names no author; IBM's FormalML project).
    Changes: over any measure whose sets all have finite measure, rather
    than a probability space; uniqueness from the integrals over the sets
    where the difference is positive and where it is negative.

    Contents:
    1. Indicators and constants in [L²]
    2. The integrals over the sets of [G]
    3. Constants, the integral and the [L¹] norm

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`conditional_expectation_L2fun_eq3`,
    `conditional_expectation_L2fun_unique2`,
    `conditional_expectation_L2fun_const`, `Condexp_Expectation`, lines 25-48,
    4527-4610 and 5718-5728 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid OrderedRing HPropLattice
  Subsets Group Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Subgroup Module Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable IntegralLinear IntegralAE HolderLinf IndicatorReal
  LpIntegrable LpSpace L2Inner L2Hilbert L2Sub CondExpL2 CondExpOrder.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpSets.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
    (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation E := (cond_exp mu G sG sub).

  (** * 1. Indicators and constants in [L²] *)

  Definition lpf_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A) : LpFun mu 2
    := Build_LpFun mu 2 (rind A) (islp_rind mu A mA (hfin A)).

  Example lpf_rind_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A) (x : X)
    : lpf_rind A mA x = rind A x := idpath.

  Lemma rind_top `{lem : ExcludedMiddle} (x : X) : rind ⊤ x = 1.
  Proof.
    exact (rind_in ⊤ x tt).
  Qed.

  Global Instance integrable_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsLp mu 2 f} : IsIntegrable mu f.
  Proof.
    pose proof (islp_rind mu ⊤ measurable_top (hfin ⊤)).
    refine (integrable_ext mu (fun x => f x * rind ⊤ x) f _). intros x. rewrite rind_top. cring_paths.
  Qed.

  Global Instance islp_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (c : R) : IsLp mu 2 (fun _ : X => c).
  Proof.
    pose proof (islp_rind mu ⊤ measurable_top (hfin ⊤)).
    apply islp_two_of_square; [exact _ |].
    refine (integrable_ext mu (fun x => c * c * rind ⊤ x) _ _). intros x. rewrite rind_top. cring_paths.
  Qed.

  Definition lpf_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (c : R) : LpFun mu 2 := Build_LpFun mu 2 (fun _ => c) _.

  Example lpf_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (c : R) (x : X) : lpf_const c x = c := idpath.

  (** * 2. The integrals over the sets of [G] *)

  Lemma l2_sub_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (A : X -> HProp) (gA : G A) : l2_sub mu G (lp_class mu 2 (lpf_rind A (sub A gA))).
  Proof.
    apply (snd (l2_sub_iff mu G _)).
    exact (tr (lpf_rind A (sub A gA); (measurable_rind (H := G) A gA, idpath))).
  Qed.

  Theorem cond_exp_set `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 2) (A : X -> HProp) (gA : G A)
    : l2_qinner mu (E u) (lp_class mu 2 (lpf_rind A (sub A gA)))
      = l2_qinner mu u (lp_class mu 2 (lpf_rind A (sub A gA))).
  Proof.
    exact (cond_exp_inner mu G sG sub u _ (l2_sub_rind A gA))^.
  Qed.

  Lemma ae_nonpos_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (h : LpFun mu 2) (mh : @IsMeasurableMap X R G _ h)
    (p : forall A (gA : G A), l2_qinner mu (lp_class mu 2 h) (lp_class mu 2 (lpf_rind A (sub A gA))) = 0)
    : ae mu (fun x => h x ≤ 0).
  Proof.
    pose (A := level_gt h 0). pose (gA := @measurable_real_gt X G sG h _ _ mh 0 : G A).
    pose proof (p A gA) as q. change (integral mu (fun x => h x * rind A x) = 0) in q.
    pose proof (islp_rind mu A (sub A gA) (hfin A)).
    assert (nn : forall x, 0 ≤ h x * rind A x).
    { intros x. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). assert (e : h x * 1 = h x) by cring_paths. rewrite e.
        exact (Rlt_le_incl _ _ a).
      - rewrite (rind_out A x n). assert (e : h x * 0 = 0) by cring_paths. rewrite e.
        exact (Rle_refl 0). }
    assert (z : lp_integral mu 1 (fun x => h x * rind A x) = 0).
    { rewrite lp_integral_one, <- q. apply ap. apply path_forall. intros x.
      exact (Rabs_pos_eq _ (nn x)). }
    refine (ae_mono mu _ _ _ (ae_zero_of_lp_integral mu 1 Rlt_0_1 _ z)). intros x e.
    destruct (Rle_lt_dec (h x) 0) as [l | l]; [exact l |].
    rewrite (rind_in A x l) in e. assert (e1 : h x * 1 = h x) by cring_paths. rewrite e1 in e.
    rewrite e in l. destruct (Rlt_irrefl _ l).
  Qed.

  Theorem l2_zero_of_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (d : Lp mu 2) (hd : l2_sub mu G d)
    (p : forall A (gA : G A), l2_qinner mu d (lp_class mu 2 (lpf_rind A (sub A gA))) = 0)
    : d = 0.
  Proof.
    apply (fst (l2_sub_iff mu G _)) in hd. strip_truncations. destruct hd as [h [mh eh]]. destruct eh.
    pose proof (ae_nonpos_of_sets h mh p) as a.
    assert (p1 : forall A (gA : G A),
               l2_qinner mu (lp_class mu 2 (lpf_neg mu 2 h)) (lp_class mu 2 (lpf_rind A (sub A gA))) = 0).
    { intros A gA. change (l2_qinner mu (- lp_class mu 2 h) (lp_class mu 2 (lpf_rind A (sub A gA))) = 0).
      rewrite (inner_neg_l (l2_qinner mu)), p. cring_paths. }
    assert (mn : @IsMeasurableMap X R G _ (lpf_neg mu 2 h)) by exact (measurable_real_opp (H := G) h).
    pose proof (ae_nonpos_of_sets _ mn p1) as b.
    refine (lp_class_eq mu 2 h (lpf_zero mu 2) (ae_mono mu _ _ _ (ae_and mu _ _ a b))).
    intros x [l l1]. cbn in l1. change (h x = 0). apply Rle_antisym; [exact l | linarith].
  Qed.

  Theorem cond_exp_unique_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 2) (hv : l2_sub mu G v)
    (p : forall A (gA : G A), l2_qinner mu v (lp_class mu 2 (lpf_rind A (sub A gA)))
                              = l2_qinner mu u (lp_class mu 2 (lpf_rind A (sub A gA))))
    : E u = v.
  Proof.
    refine (group_eq_of_op_inv (op := plus) (E u) v _). apply l2_zero_of_sets.
    - exact (subgroup_op_inv (l2_sub mu G) _ _ (cond_exp_mem mu G sG sub u) hv).
    - intros A gA. rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)), p.
      rewrite <- (cond_exp_inner mu G sG sub u _ (l2_sub_rind A gA)). exact (Rplus_opp_r _).
  Qed.

  (** * 3. Constants, the integral and the [L¹] norm *)

  Theorem cond_exp_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (c : R) : E (lp_class mu 2 (lpf_const c)) = lp_class mu 2 (lpf_const c).
  Proof.
    exact (cond_exp_of_mem mu G sG sub _
             (l2_sub_class mu G (lpf_const c) (measurable_real_const (H := G) c))).
  Qed.

  Theorem cond_exp_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : LpFun mu 2) (hg : lp_class mu 2 g = E (lp_class mu 2 f))
    : integral mu g = integral mu f.
  Proof.
    pose (gT := @measurable_top X G sG : G ⊤).
    pose proof (cond_exp_set (lp_class mu 2 f) ⊤ gT) as q. rewrite <- hg in q.
    change (integral mu (fun x => g x * rind ⊤ x) = integral mu (fun x => f x * rind ⊤ x)) in q.
    assert (e : forall k : X -> R, (fun x => k x * rind ⊤ x) = k).
    { intros k. apply path_forall. intros x. rewrite rind_top. cring_paths. }
    rewrite !e in q. exact q.
  Qed.

  Theorem cond_exp_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : LpFun mu 2) (hg : lp_class mu 2 g = E (lp_class mu 2 f))
    : integral mu (fun x => Rabs (g x)) ≤ integral mu (fun x => Rabs (f x)).
  Proof.
    assert (ex : forall w : Lp mu 2, w = E (lp_class mu 2 (lpf_abs mu f))
                 -> integral mu (fun x => Rabs (g x)) ≤ integral mu (fun x => Rabs (f x))).
    { srapply Quotient_ind_hprop. intros k hk.
      pose proof (cond_exp_abs mu G sG sub f g k hg hk) as a.
      refine (Rle_trans _ _ _ (integral_mono_ae mu _ _ a) _).
      rewrite (cond_exp_integral (lpf_abs mu f) k hk). exact (Rle_refl _). }
    exact (ex _ idpath).
  Qed.

End CondExpSets.
