(** The [L²] classes measurable for a sub-σ-algebra. For a σ-algebra
    [G] whose measurable sets are measurable for the ambient one, the
    classes of [L²] with a [G]-measurable representative form a
    subspace, [l2_sub]. It is closed: representatives of a convergent
    sequence of its classes, picked by countable choice, are Cauchy for
    the [L²] norm over [G] as over the ambient σ-algebra (SubSigma), so
    they have a [G]-measurable limit in [L²] over [G] (LpComplete),
    whose class is the limit of the sequence.

    Re-proved from FormalML ProbTheory/OrthoProject ([ortho_phi],
    [ortho_phi_compatible_m], [ortho_phi_closed],
    [ortho_phi_complete]; the module names no author; IBM's FormalML
    project).
    Changes: over any [[0, ∞]]-valued measure; closedness from section
    12's [closed_of_lim] and sequences rather than Cauchy filters; the
    limit over [G] from [lp_cauchy_limit] rather than a lifted
    probability space.

    Contents:
    1. The subspace
    2. It is closed

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/OrthoProject (`ortho_phi`,
    `ortho_phi_compatible_m`, `ortho_phi_closed`, `ortho_phi_complete`, lines
    1-600 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 669 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Projective.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Compact Metric
  MetricLimit CompleteMetric ClosedLimit InnerNorm NearestExists DistSet.
From Quince.Algebra Require Import Submodule.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal LpIntegrable LpSpace LpComplete LpSpaceComplete L2Hilbert SubSigma.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section L2Sub.

  (** [G] is given at the type [Measurable X] unfolds to, so that it is not an instance:
      unannotated terms below are over the ambient σ-algebra. *)

  (** * 1. The subspace *)

  (** The proposition is resized ([resize_hprop]) to the lowest universe: the completeness
      of [L²] fixes the universe of the predicates its projections are taken onto. *)
  Definition l2_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (u : Lp mu 2) : HProp
    := resize_hprop (Build_HProp (merely {f : LpFun mu 2
                                          & (@IsMeasurableMap X R G _ f * (lp_class mu 2 f = u))%type})).

  Lemma l2_sub_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (u : Lp mu 2)
    : l2_sub mu G u <-> merely {f : LpFun mu 2 & (@IsMeasurableMap X R G _ f * (lp_class mu 2 f = u))%type}.
  Proof. exact (resize_hprop_iff _). Qed.

  Example l2_sub_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (f : LpFun mu 2) (m : @IsMeasurableMap X R G _ f)
    : l2_sub mu G (lp_class mu 2 f) := snd (l2_sub_iff mu G _) (tr (f; (m, idpath))).

  Global Instance issubmodule_l2_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) : IsSubmodule (R := R) (l2_sub mu G).
  Proof.
    refine (issubmodule_criterion (R := R) _ _ _ _).
    - exact (l2_sub_class mu G (lpf_zero mu 2) (measurable_real_const (H := G) 0)).
    - intros u v a b. apply (snd (l2_sub_iff mu G _)).
      apply (fst (l2_sub_iff mu G _)) in a. apply (fst (l2_sub_iff mu G _)) in b. strip_truncations. destruct a as [f [mf ef]], b as [g [mg eg]].
      refine (tr (lpf_plus mu 2 one_le_two f g; (measurable_real_plus (H := G) f g, _))).
      rewrite <- ef, <- eg. reflexivity.
    - intros r v a. apply (snd (l2_sub_iff mu G _)). apply (fst (l2_sub_iff mu G _)) in a.
      strip_truncations. destruct a as [f [mf ef]].
      refine (tr (lpf_scal mu 2 r f; (measurable_real_scal (H := G) r f, _))).
      rewrite <- ef. reflexivity.
  Qed.

  (** * 2. It is closed *)

  #[local] Instance open_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : Open (Lp mu 2) := open_metric (inner_dist (l2_qinner mu)).


  Theorem closed_l2_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      `{HasTrChoice 0 nat} : closed (l2_sub mu G).
  Proof.
    pose proof Rlt_0_2 as h2.
    assert (mD : forall f g : X -> R, @IsMeasurableMap X R G _ f -> @IsMeasurableMap X R G _ g
                 -> @IsMeasurableMap X R G _ (fun x => f x - g x)).
    { intros f g a b.
      exact (measurable_real_plus (H := G) f (fun x => - g x)
               (IsMeasurableMap1 := measurable_real_opp (H := G) g)). }
    apply (closed_of_lim (inner_dist (l2_qinner mu))). intros u y hu ly.
    pose (B := fun n => {f : LpFun mu 2 & (@IsMeasurableMap X R G _ f
                                           * (lp_class mu 2 f = u n))%type}).
    assert (hB : forall n, IsHSet (B n)).
    { intros n. pose proof (ishprop_ismeasurablemap (H := G) (Y := R)). exact _. }
    refine (Trunc_rec (fun r : forall n, B n => _) (hasochoice B hB (fun n => fst (l2_sub_iff mu G _) (hu n)))).
    pose (F := fun n => lp_fun mu 2 (r n).1).
    pose proof (fun n => fst (r n).2) as mF.
    assert (iF : forall n, @IsLp X G mu _ _ 2 (F n)).
    { intros n. exact (islp_of_sub (H := G) _ _ sub mu _ 2 h2 (F n) (IsMeasurableMap0 := mF n)
                         (lp_fun_islp mu 2 (r n).1)). }
    assert (eD : forall m n, inner_dist (l2_qinner mu) (u m) (u n)
                             = @lp_norm X G mu _ _ 2 (fun x => F m x - F n x)).
    { intros m n. rewrite <- (snd (r m).2), <- (snd (r n).2), l2_inner_dist.
      exact (lp_norm_sub (H := G) _ _ sub mu _ 2 h2 _ (IsMeasurableMap0 := mD _ _ (mF m) (mF n))). }
    assert (cF : @IsLpCauchy _ _ X G mu 2 F).
    { intros e he. pose proof (cauchy_of_lim (inner_dist (l2_qinner mu)) u y ly e he) as c.
      strip_truncations. destruct c as [N hN]. refine (tr (N; fun m n hm hn => _)).
      rewrite <- eD. exact (hN m n hm hn). }
    pose proof (ismeasure_of_sub_sigma (H := G) _ sub mu _) as muG.
    destruct (lp_cauchy_limit (H := G) (IsMeasure0 := muG) mu 2 one_le_two F cF (hF := iF))
      as [g [ig lg]].
    assert (mg : @IsMeasurableMap X R G _ g) by (destruct ig as [a b]; exact a).
    pose (gF := Build_LpFun mu 2 g (islp_sub (H := G) _ _ sub mu _ 2 g (IsLp0 := ig))).
    assert (lv : is_lim u eventually (lp_class mu 2 gF)).
    { apply (snd (is_lim_sequence_metric_iff (inner_dist (l2_qinner mu)) u _)). intros e he.
      pose proof (lg e he) as l. strip_truncations. destruct l as [N hN].
      refine (tr (N; fun n hn => _)). rewrite <- (snd (r n).2), l2_inner_dist.
      change (lp_norm mu 2 (fun x => g x - F n x) < e).
      rewrite (lp_norm_sub (H := G) _ _ sub mu _ 2 h2 _ (IsMeasurableMap0 := mD _ _ mg (mF n))).
      exact (hN n hn). }
    rewrite (lim_unique (inner_dist (l2_qinner mu)) u y _ ly lv).
    exact (l2_sub_class mu G gF mg).
  Qed.

End L2Sub.
