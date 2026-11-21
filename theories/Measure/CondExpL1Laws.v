(** The laws of the conditional expectation on [L¹]. Each follows from
    the uniqueness of [cond_exp1] (CondExpL1) and the integrals over the
    sets of [G]: it is linear; it keeps non-negativity, so it is
    monotone; it keeps the integral, the integral over the whole space;
    it does not increase the [L¹] norm, as [∫ |E u|] is the integral of
    [E u] against [1 - 2 · 1_A] for the set [A] in [G] where a
    representative of [E u] is negative, which is the integral of [u]
    against the same function, at most [∫ |u|]; it fixes constants; and
    for [K ⊆ G] conditioning on [G] then on [K] is conditioning on [K].

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([Condexp_plus], [Condexp_scale], [Condexp_opp], [Condexp_ale],
    [Condexp_Expectation], [Condexp_const],
    [is_conditional_expectation_tower], [is_cond_rle_abs]; the module
    names no author; IBM's FormalML project).
    Changes: stated on the quotient [L¹], non-negativity as a
    proposition on classes; the [L¹] bound from one set of [G] rather
    than from conditional Jensen for [|·|]. Of [is_cond_rle_abs], only
    its integrated form [∫ |E u| ≤ ∫ |u|]: the pointwise
    [|E u| ≤ E |u|] almost everywhere is not stated on [L¹].

    Contents:
    1. Linearity
    2. Non-negativity and monotonicity
    3. The integral and the [L¹] norm
    4. Constants and the tower law

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`Condexp_plus`, `Condexp_scale`, `Condexp_opp`, `Condexp_ale`,
    `Condexp_Expectation`, `Condexp_const`,
    `is_conditional_expectation_tower`, lines 5680-5690, 5718-5728, 5806-5900
    and 4199-4220 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable IntegralLinear IntegralAE HolderLinf LpIntegrable
  IndicatorReal DominatedConvergence LpSpace CondExpSets IntegrableSets CondExpL1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpL1Laws.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
    (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation E := (cond_exp1 mu hfin G sG sub).
  Local Notation lplus := (lp_plus mu 1 (Rle_refl 1)).

  (** * 1. Linearity *)

  Lemma set_int_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A) (u v : Lp mu 1)
    : set_int mu A (lplus u v) = set_int mu A u + set_int mu A v.
  Proof.
    revert u v. srapply Quotient_ind2_hprop. intros f g.
    change (integral mu (fun x => (f x + g x) * rind A x)
            = integral mu (fun x => f x * rind A x) + integral mu (fun x => g x * rind A x)).
    pose proof (integrable_of_islp_one mu f). pose proof (integrable_of_islp_one mu g).
    pose proof (integrable_mult_rind mu f A mA). pose proof (integrable_mult_rind mu g A mA).
    rewrite <- (integral_plus mu (fun x => f x * rind A x) (fun x => g x * rind A x)).
    apply ap. apply path_forall. intros x. cring_paths.
  Qed.

  Lemma set_int_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A) (c : R) (u : Lp mu 1)
    : set_int mu A (lp_scal mu 1 c u) = c * set_int mu A u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f.
    change (integral mu (fun x => c * f x * rind A x) = c * integral mu (fun x => f x * rind A x)).
    pose proof (integrable_of_islp_one mu f). pose proof (integrable_mult_rind mu f A mA).
    rewrite <- (integral_scal mu c (fun x => f x * rind A x)).
    apply ap. apply path_forall. intros x. cring_paths.
  Qed.

  Lemma set_int_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (A : X -> HProp) (u : Lp mu 1) : set_int mu A (lp_neg mu 1 u) = - set_int mu A u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f.
    change (integral mu (fun x => - f x * rind A x) = - integral mu (fun x => f x * rind A x)).
    rewrite <- (integral_opp mu (fun x => f x * rind A x)).
    apply ap. apply path_forall. intros x. cring_paths.
  Qed.

  Lemma l1_sub_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 1) (hu : l1_sub mu G u) (hv : l1_sub mu G v)
    : l1_sub mu G (lplus u v).
  Proof.
    strip_truncations. destruct hu as [f [mf ef]], hv as [g [mg eg]]. destruct ef, eg.
    exact (tr (lpf_plus mu 1 (Rle_refl 1) f g; (measurable_real_plus (H := G) f g, idpath))).
  Qed.

  Lemma l1_sub_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (c : R) (u : Lp mu 1) (hu : l1_sub mu G u) : l1_sub mu G (lp_scal mu 1 c u).
  Proof.
    strip_truncations. destruct hu as [f [mf ef]]. destruct ef.
    exact (tr (lpf_scal mu 1 c f; (measurable_real_scal (H := G) c f, idpath))).
  Qed.

  Lemma l1_sub_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : Lp mu 1) (hu : l1_sub mu G u) : l1_sub mu G (lp_neg mu 1 u).
  Proof.
    strip_truncations. destruct hu as [f [mf ef]]. destruct ef.
    exact (tr (lpf_neg mu 1 f; (measurable_real_opp (H := G) f, idpath))).
  Qed.

  Theorem cond_exp1_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 1) : E (lplus u v) = lplus (E u) (E v).
  Proof.
    pose proof (cond_exp1_spec mu hfin G sG sub u) as [su pu].
    pose proof (cond_exp1_spec mu hfin G sG sub v) as [sv pv].
    apply cond_exp1_unique. split; [exact (l1_sub_plus _ _ su sv) |]. intros A gA.
    rewrite !(set_int_plus A (sub A gA)), (pu A gA), (pv A gA). reflexivity.
  Qed.

  Theorem cond_exp1_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (c : R) (u : Lp mu 1) : E (lp_scal mu 1 c u) = lp_scal mu 1 c (E u).
  Proof.
    pose proof (cond_exp1_spec mu hfin G sG sub u) as [su pu].
    apply cond_exp1_unique. split; [exact (l1_sub_scal _ _ su) |]. intros A gA.
    rewrite !(set_int_scal A (sub A gA)), (pu A gA). reflexivity.
  Qed.

  Theorem cond_exp1_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : E (lp_neg mu 1 u) = lp_neg mu 1 (E u).
  Proof.
    pose proof (cond_exp1_spec mu hfin G sG sub u) as [su pu].
    apply cond_exp1_unique. split; [exact (l1_sub_neg _ su) |]. intros A gA.
    rewrite !set_int_neg, (pu A gA). reflexivity.
  Qed.

  (** * 2. Non-negativity and monotonicity *)

  Definition l1_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (u : Lp mu 1) : HProp
    := Build_HProp (merely {f : LpFun mu 1 & (ae mu (fun x => 0 ≤ f x) * (lp_class mu 1 f = u))%type}).

  Example l1_nonneg_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (f : LpFun mu 1) (h : forall x, 0 ≤ f x) : l1_nonneg (lp_class mu 1 f)
    := tr (f; (ae_of_all mu _ h, idpath)).

  Theorem cond_exp1_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) (h : l1_nonneg u) : l1_nonneg (E u).
  Proof.
    strip_truncations. destruct h as [f [hf ef]]. destruct ef.
    pose proof (cond_exp1_spec mu hfin G sG sub (lp_class mu 1 f)) as [su pu].
    strip_truncations. destruct su as [k [mk ek]]. refine (tr (k; (_, ek))).
    pose proof (integrable_of_islp_one mu f). pose proof (integrable_of_islp_one mu k).
    refine (ae_nonneg_of_sets mu G sG sub k mk _). intros A gA.
    pose proof (pu A gA) as q. rewrite <- ek in q.
    change (integral mu (fun x => k x * rind A x) = integral mu (fun x => f x * rind A x)) in q.
    rewrite q, <- (integral_zero mu). pose proof (integrable_mult_rind mu f A (sub A gA)).
    refine (integral_mono_ae mu _ _ (ae_mono mu _ _ _ hf)). intros x l.
    exact (Rmult_le_pos _ _ l (rind_nonneg A x)).
  Qed.

  Theorem cond_exp1_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 1) (h : l1_nonneg (lplus v (lp_neg mu 1 u)))
    : l1_nonneg (lplus (E v) (lp_neg mu 1 (E u))).
  Proof.
    rewrite <- cond_exp1_neg, <- cond_exp1_plus. exact (cond_exp1_nonneg _ h).
  Qed.

  (** * 3. The integral and the [L¹] norm *)

  Theorem cond_exp1_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : LpFun mu 1) (hg : lp_class mu 1 g = E (lp_class mu 1 f))
    : integral mu g = integral mu f.
  Proof.
    pose proof (cond_exp1_spec mu hfin G sG sub (lp_class mu 1 f)) as [su pu].
    pose proof (pu ⊤ (@measurable_top X G sG)) as q. rewrite <- hg in q.
    change (integral mu (fun x => g x * rind ⊤ x) = integral mu (fun x => f x * rind ⊤ x)) in q.
    assert (et : forall h : X -> R, (fun x => h x * rind ⊤ x) = h).
    { intros h. apply path_forall. intros x. rewrite rind_top. cring_paths. }
    rewrite !et in q. exact q.
  Qed.

  Theorem cond_exp1_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : lp_qnorm mu 1 (E u) ≤ lp_qnorm mu 1 u.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f.
    pose proof (cond_exp1_spec mu hfin G sG sub (lp_class mu 1 f)) as [su pu].
    strip_truncations. destruct su as [k [mk ek]]. rewrite <- ek.
    change (lp_norm mu 1 k ≤ lp_norm mu 1 f). rewrite (lp_norm_one mu k), (lp_norm_one mu f).
    pose (A := level_lt k 0). pose (gA := @measurable_real_lt X G sG k _ _ mk 0 : G A).
    pose proof (integrable_of_islp_one mu f). pose proof (integrable_of_islp_one mu k).
    pose proof (integrable_mult_rind mu f A (sub A gA)). pose proof (integrable_mult_rind mu k A (sub A gA)).
    assert (lin : forall h : X -> R, IsIntegrable mu h -> IsIntegrable mu (fun x => h x * rind A x)
              -> integral mu (fun x => h x - 2 * (h x * rind A x))
                 = integral mu h - 2 * integral mu (fun x => h x * rind A x)).
    { intros h ih ihA. rewrite (integral_minus mu h (fun x => 2 * (h x * rind A x))),
        (integral_scal mu 2 (fun x => h x * rind A x)). reflexivity. }
    assert (ek1 : (fun x => Rabs (k x)) = (fun x => k x - 2 * (k x * rind A x))).
    { apply path_forall. intros x. destruct (LEM (A x) _) as [a | n].
      - change (k x < 0) in a. rewrite (rind_in A x a), (Rabs_left _ a). cring_paths.
      - assert (l : 0 ≤ k x)
          by (destruct (Rle_lt_dec 0 (k x)) as [l | l]; [exact l | destruct (n l)]).
        rewrite (rind_out A x n), (Rabs_pos_eq _ l). cring_paths. }
    assert (fl : integral mu (fun x => f x - 2 * (f x * rind A x)) ≤ integral mu (fun x => Rabs (f x))).
    { apply integral_mono; [exact _ | exact _ | exact _ |]. intros x. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). pose proof (Rle_abs (- f x)) as r. rewrite Rabs_Ropp in r.
        assert (e : f x - 2 * (f x * 1) = - f x) by cring_paths. rewrite e. exact r.
      - rewrite (rind_out A x n). assert (e : f x - 2 * (f x * 0) = f x) by cring_paths. rewrite e.
        exact (Rle_abs _). }
    rewrite ek1, (lin k _ _). rewrite (lin f _ _) in fl.
    pose proof (pu A gA) as qA. pose proof (pu ⊤ (@measurable_top X G sG)) as qT. rewrite <- ek in qA, qT.
    change (integral mu (fun x => k x * rind A x) = integral mu (fun x => f x * rind A x)) in qA.
    change (integral mu (fun x => k x * rind ⊤ x) = integral mu (fun x => f x * rind ⊤ x)) in qT.
    assert (et : forall h : X -> R, (fun x => h x * rind ⊤ x) = h).
    { intros h. apply path_forall. intros x. rewrite rind_top. cring_paths. }
    rewrite !et in qT. rewrite qT, qA. exact fl.
  Qed.

  (** * 4. Constants and the tower law *)

  Theorem cond_exp1_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (c : R)
    : E (lp_class mu 1 (lpf_l1 mu hfin (lpf_const mu hfin c)))
      = lp_class mu 1 (lpf_l1 mu hfin (lpf_const mu hfin c)).
  Proof.
    apply cond_exp1_of_sub.
    exact (tr (lpf_l1 mu hfin (lpf_const mu hfin c); (measurable_real_const (H := G) c, idpath))).
  Qed.

  Context (K : (X -> HProp) -> Type) (sK : @IsSigmaAlgebra X K) (subK : forall U, K U -> is_measurable U)
    (KG : forall U, K U -> G U).

  Theorem cond_exp1_tower `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1)
    : cond_exp1 mu hfin K sK subK (E u) = cond_exp1 mu hfin K sK subK u.
  Proof.
    pose proof (cond_exp1_spec mu hfin K sK subK u) as [sk pk].
    pose proof (cond_exp1_spec mu hfin G sG sub u) as [sg pg].
    apply cond_exp1_unique. split; [exact sk |]. intros A kA. exact (pk A kA @ (pg A (KG A kA))^).
  Qed.

  Theorem cond_exp1_tower_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1)
    : E (cond_exp1 mu hfin K sK subK u) = cond_exp1 mu hfin K sK subK u.
  Proof.
    apply cond_exp1_of_sub. pose proof (fst (cond_exp1_spec mu hfin K sK subK u)) as s.
    strip_truncations. destruct s as [f [mf ef]]. exact (tr (f; ((fun V mV => KG _ (mf V mV)), ef))).
  Qed.

End CondExpL1Laws.
