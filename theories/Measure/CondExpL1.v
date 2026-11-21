(** The conditional expectation on [L¹]. Over a measure with every set
    of finite measure, and a σ-algebra [G] inside the ambient one, a
    class [v] of [L¹] is a conditional expectation of [u] when it has a
    [G]-measurable representative and the same integrals as [u] over
    the sets of [G]. There is at most one (IntegrableSets), and there is
    one (CondExpL1Exists), so the classes with the property form a
    proposition with an element, which defines [cond_exp1 u] by unique
    choice. It fixes the [G]-measurable classes, and on [L²] it is the
    conditional expectation of CondExpL2.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([is_conditional_expectation], [is_conditional_expectation_unique],
    [ConditionalExpectation], [Condexp_cond_exp], [Condexp_id],
    [Condexp_L2]; the module names no author; IBM's FormalML project).
    Changes: on the quotient [L¹] rather than on functions up to almost
    everywhere equality; defined by unique choice from mere existence
    rather than by a description axiom; real-valued, the integrable case
    only.

    Contents:
    1. Integrals over sets on [L¹]
    2. The conditional expectation
    3. On [G]-measurable classes and on [L²]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`is_conditional_expectation`, `ConditionalExpectation`, `Condexp_id`,
    `Condexp_L2`, lines 25-48, 5492-5500, 5665-5680 and 6060-6074 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable IntegralAE LpIntegrable IndicatorReal LpSpace
  L2Inner L2Hilbert L2Sub CondExpL2 CondExpOrder CondExpSets IntegrableSets CondExpL1Exists.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpL1.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
    (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  (** * 1. Integrals over sets on [L¹] *)

  Definition l1_sub `{lem : ExcludedMiddle} `{ua : Univalence} (u : Lp mu 1) : HProp
    := Build_HProp (merely {f : LpFun mu 1
                            & (@IsMeasurableMap X R G _ f * (lp_class mu 1 f = u))%type}).

  Example l1_sub_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : LpFun mu 1) (m : @IsMeasurableMap X R G _ f)
    : l1_sub (lp_class mu 1 f) := tr (f; (m, idpath)).

  Definition set_int `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) : Lp mu 1 -> R
    := Quotient_rec (lp_rel mu 1) R (fun f => integral mu (fun x => f x * rind A x))
         (fun f f' e => integral_ae_eq mu _ _ (ae_mono mu _ _ (fun x q => ap (fun t => t * rind A x) q) e)).

  Example set_int_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (f : LpFun mu 1)
    : set_int A (lp_class mu 1 f) = integral mu (fun x => f x * rind A x) := idpath.

  Definition is_cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 1) : Type
    := l1_sub v * forall A, G A -> set_int A v = set_int A u.

  Global Instance ishprop_is_cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 1) : IsHProp (is_cond_exp1 u v).
  Proof. unfold is_cond_exp1. exact _. Qed.

  (** * 2. The conditional expectation *)

  Theorem is_cond_exp1_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (u v w : Lp mu 1) (hv : is_cond_exp1 u v) (hw : is_cond_exp1 u w)
    : v = w.
  Proof.
    destruct hv as [sv pv], hw as [sw pw]. strip_truncations.
    destruct sv as [f [mf ef]], sw as [g [mg eg]]. destruct ef, eg. apply lp_class_eq.
    pose proof (integrable_of_islp_one mu f). pose proof (integrable_of_islp_one mu g).
    exact (ae_eq_of_sets mu G sG sub f g mf mg (fun A gA => pv A gA @ (pw A gA)^)).
  Qed.

  Theorem is_cond_exp1_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : merely {v : Lp mu 1 & is_cond_exp1 u v}.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f. pose proof (integrable_of_islp_one mu f).
    pose proof (cond_exp_l1_exists mu hfin G sG sub f) as c. strip_truncations.
    destruct c as [g [mg [ig pg]]].
    pose (g1 := Build_LpFun mu 1 g (islp_one_of_integrable mu g)).
    exact (tr (lp_class mu 1 g1; (tr (g1; (mg, idpath)), pg))).
  Qed.

  Global Instance ishprop_cond_exp1_sig `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : IsHProp {v : Lp mu 1 & is_cond_exp1 u v}.
  Proof.
    apply hprop_allpath. intros [v hv] [w hw]. apply path_sigma_hprop.
    exact (is_cond_exp1_unique u v w hv hw).
  Defined. (* data: an instance whose fields are computed with *)

  Definition cond_exp1_sig `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : {v : Lp mu 1 & is_cond_exp1 u v}
    := Trunc_rec idmap (is_cond_exp1_exists u).

  Definition cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : Lp mu 1 := (cond_exp1_sig u).1.

  Example cond_exp1_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : cond_exp1 u = (cond_exp1_sig u).1 := idpath.

  Theorem cond_exp1_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) : is_cond_exp1 u (cond_exp1 u).
  Proof. exact (cond_exp1_sig u).2. Qed.

  Theorem cond_exp1_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u v : Lp mu 1) (h : is_cond_exp1 u v) : cond_exp1 u = v.
  Proof. exact (is_cond_exp1_unique u _ v (cond_exp1_spec u) h). Qed.

  (** * 3. On [G]-measurable classes and on [L²] *)

  Theorem cond_exp1_of_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 1) (h : l1_sub u) : cond_exp1 u = u.
  Proof.
    exact (cond_exp1_unique u u (h, fun A gA => idpath)).
  Qed.

  Definition lpf_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : LpFun mu 2) : LpFun mu 1
    := Build_LpFun mu 1 f (islp_one_of_integrable mu f (IsIntegrable0 := integrable_l2 mu hfin f)).

  Example lpf_l1_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : LpFun mu 2) (x : X) : lpf_l1 f x = f x := idpath.

  Theorem cond_exp1_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f g : LpFun mu 2)
    (hg : lp_class mu 2 g = cond_exp mu G sG sub (lp_class mu 2 f))
    : cond_exp1 (lp_class mu 1 (lpf_l1 f)) = lp_class mu 1 (lpf_l1 g).
  Proof.
    apply cond_exp1_unique. split.
    - assert (hm : l2_sub mu G (lp_class mu 2 g)) by (rewrite hg; exact (cond_exp_mem mu G sG sub _)).
      apply (fst (l2_sub_iff mu G _)) in hm. strip_truncations. destruct hm as [h [mh eh]].
      exact (tr (lpf_l1 h; (mh, lp_class_eq mu 1 (lpf_l1 h) (lpf_l1 g)
                                  (ae_eq_of_lp_class mu 2 one_le_two h g eh)))).
    - intros A gA. pose proof (cond_exp_set mu hfin G sG sub (lp_class mu 2 f) A gA) as q.
      rewrite <- hg in q. exact q.
  Qed.

End CondExpL1.
