(** The conditional expectation of a non-negative [[0, ∞]]-valued
    function. For a σ-algebra [G] inside the ambient one, a
    [G]-measurable [g : X → [0, ∞]] is a conditional expectation of a
    measurable [f : X → [0, ∞]] when [∫ g 1_A = ∫ f 1_A] for every [A]
    in [G]. Over a measure with every set of finite measure one exists
    (CondExpPosExists), and any two agree almost everywhere
    (ExtendedSets). The relation is monotone and additive, keeps the
    integral, satisfies the tower law, and on non-negative integrable
    functions agrees with the conditional expectation on [L¹].

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([is_conditional_expectation], [NonNegCondexp_cond_exp],
    [is_conditional_expectation_nneg_unique], [NonNegCondexp_ale],
    [NonNegCondexp_plus], [is_conditional_expectation_tower]; the
    module names no author; IBM's FormalML project).
    Changes: a relation, with mere existence and uniqueness almost
    everywhere, rather than a function chosen by a description axiom;
    for [[0, ∞]]-valued [f], not only real ones.

    Contents:
    1. The relation
    2. Existence and uniqueness
    3. Laws
    4. The tower law
    5. Agreement with the conditional expectation on [L¹]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`is_conditional_expectation`, `NonNegCondexp_plus`, `NonNegCondexp_ale`,
    `is_conditional_expectation_tower`, lines 36-60, 5467-5490, 6499-6520 and
    4199-4218 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal Measure MeasurableExtended ExtendedSeries SimpleFunction SimpleIntegral
  SimpleApproximation Integral IntegralAdditive Integrable IndicatorReal LpIntegrable
  LpSpace AlmostEverywhere CondExpL1 ExtendedSets CondExpPosExists.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section CondExpPos.

  (** * 1. The relation *)

  Definition is_cond_exp_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (G : (X -> HProp) -> Type) (f g : X -> ennreal) : Type
    := prod (@IsMeasurableMap X ennreal G _ g)
         (forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                           = lintegral mu (fun x => f x * indicator A x)).

  Example is_cond_exp_pos_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (G : (X -> HProp) -> Type) (f g : X -> ennreal)
    : is_cond_exp_pos mu G f g
      = prod (@IsMeasurableMap X ennreal G _ g)
          (forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                            = lintegral mu (fun x => f x * indicator A x))
    := idpath.

  Global Instance ishprop_is_cond_exp_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
    (f g : X -> ennreal) : IsHProp (is_cond_exp_pos mu G f g).
  Proof.
    pose proof (ishprop_ismeasurablemap (H := G) (IsSigmaAlgebra0 := sG) (Y := ennreal)). unfold is_cond_exp_pos. exact _.
  Qed.

  Lemma measurable_of_sub
      {X : Type} `{H : Measurable X} (G : (X -> HProp) -> Type)
      (sub : forall U, G U -> is_measurable U)
      {Y : Type} `{Measurable Y} (g : X -> Y) (mg : @IsMeasurableMap X Y G _ g)
    : IsMeasurableMap g.
  Proof. intros V mV. exact (sub _ (mg V mV)). Qed.

  (** * 2. Existence and uniqueness *)

  Theorem cond_exp_pos_ex `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      `{HasTrChoice 0 nat} (hfin : forall U, mu U <> infty)
    (f : X -> ennreal) `{!IsMeasurableMap f} : merely {g : X -> ennreal & (is_cond_exp_pos mu) G f g}.
  Proof. exact (cond_exp_pos_exists mu hfin G sG sub f). Qed.

  Theorem cond_exp_pos_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (hfin : forall U, mu U <> infty) (f g g' : X -> ennreal)
    (hg : is_cond_exp_pos mu G f g) (hg' : is_cond_exp_pos mu G f g') : ae mu (fun x => g x = g' x).
  Proof.
    destruct hg as [mg pg], hg' as [mg' pg'].
    exact (ae_eq_of_lsets mu hfin G sG sub g g' mg mg' (fun A gA => pg A gA @ (pg' A gA)^)).
  Qed.

  (** * 3. Laws *)

  Theorem cond_exp_pos_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (hfin : forall U, mu U <> infty) (f f' g g' : X -> ennreal)
    (l : ae mu (fun x => f x ≤ f' x)) (hg : is_cond_exp_pos mu G f g) (hg' : is_cond_exp_pos mu G f' g')
    : ae mu (fun x => g x ≤ g' x).
  Proof.
    destruct hg as [mg pg], hg' as [mg' pg'].
    refine (ae_le_of_lsets mu hfin G sG sub g g' mg mg' (fun A gA => _)).
    rewrite (pg A gA), (pg' A gA). refine (lintegral_ae_le mu _ _ _).
    exact (ae_mono mu _ _ (fun x q => ennreal_mult_le_compat_r _ _ _ q) l).
  Qed.

  Theorem cond_exp_pos_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (f f' g g' : X -> ennreal) `{!IsMeasurableMap f} `{!IsMeasurableMap f'}
    (hg : is_cond_exp_pos mu G f g) (hg' : is_cond_exp_pos mu G f' g')
    : is_cond_exp_pos mu G (fun x => f x + f' x) (fun x => g x + g' x).
  Proof.
    destruct hg as [mg pg], hg' as [mg' pg'].
    refine (@measurable_ennreal_plus _ _ X G sG g g' mg mg', fun A gA => _).
    pose proof (measurable_of_sub G sub g mg). pose proof (measurable_of_sub G sub g' mg').
    pose proof (sub A gA) as mA.
    assert (d : forall a b : X -> ennreal,
               (fun x => (a x + b x) * indicator A x) = fun x => a x * indicator A x + b x * indicator A x).
    { intros a b. apply path_forall. intros x.
      rewrite !(ennreal_mult_comm _ (indicator A x)). exact (ennreal_mult_plus_distr_l _ _ _). }
    rewrite !d.
    pose proof (measurable_mult_indicator g A mA). pose proof (measurable_mult_indicator g' A mA).
    pose proof (measurable_mult_indicator f A mA). pose proof (measurable_mult_indicator f' A mA).
    rewrite (lintegral_plus mu (fun x => g x * indicator A x) (fun x => g' x * indicator A x)).
    rewrite (lintegral_plus mu (fun x => f x * indicator A x) (fun x => f' x * indicator A x)).
    rewrite (pg A gA), (pg' A gA). reflexivity.
  Qed.

  Theorem cond_exp_pos_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (f g : X -> ennreal) (hg : is_cond_exp_pos mu G f g)
    : lintegral mu g = lintegral mu f.
  Proof.
    destruct hg as [mg pg]. pose proof (pg ⊤ (@measurable_top X G sG)) as q.
    rewrite !(lintegral_ext mu _ _ (fun x => ap (fun t => _ * t) (indicator_in ⊤ x tt)
                                             @ ennreal_mult_one_r _)) in q.
    exact q.
  Qed.

  Theorem cond_exp_pos_of_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (f : X -> ennreal) (mf : @IsMeasurableMap X ennreal G _ f)
    : is_cond_exp_pos mu G f f.
  Proof. exact (mf, fun A gA => idpath). Qed.

  (** * 4. The tower law *)

  Theorem cond_exp_pos_tower `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (K : (X -> HProp) -> Type) (KG : forall U, K U -> G U)
    (f g k : X -> ennreal) (hg : is_cond_exp_pos mu G f g) (hk : is_cond_exp_pos mu K g k)
    : is_cond_exp_pos mu K f k.
  Proof.
    destruct hg as [mg pg], hk as [mk pk]. exact (mk, fun A kA => pk A kA @ pg A (KG A kA)).
  Qed.

  (** * 5. Agreement with the conditional expectation on [L¹] *)

  Theorem cond_exp_pos_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      `{HasTrChoice 0 nat} (hfin : forall U, mu U <> infty)
    (f g : LpFun mu 1) (hf : forall x, 0 ≤ f x) (mg : @IsMeasurableMap X R G _ g)
    (e : lp_class mu 1 g = cond_exp1 mu hfin G sG sub (lp_class mu 1 f))
    : is_cond_exp_pos mu G (fun x => of_real (f x)) (fun x => of_real (g x)).
  Proof.
    pose proof (integrable_of_islp_one mu f). pose proof (integrable_of_islp_one mu g).
    refine (@measurable_of_real X G sG _ _ g mg, fun A gA => _).
    refine (lset_of_real mu G sG sub f g hf mg (fun B gB => _) A gA).
    pose proof (snd (cond_exp1_spec mu hfin G sG sub (lp_class mu 1 f)) B gB) as q.
    rewrite <- e in q. exact q.
  Qed.

End CondExpPos.
