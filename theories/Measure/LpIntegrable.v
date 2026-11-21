(** [Lᵖ] functions and their norms. For a measure [mu] and an
    exponent [p], a measurable [f : X -> R] is in [Lᵖ] ([IsLp]) when
    [|f|ᵖ] is integrable, a proposition; [lp_integral p f] is [∫ |f|ᵖ] and
    [lp_norm p f] its [p]-th root. [Lᵖ] contains [0] and is closed under
    negation, absolute value and scaling, and for [1 ≤ p] under sums,
    since [|f + g|ᵖ ≤ 2ᵖ (|f|ᵖ + |g|ᵖ)]. The norm is absolutely
    homogeneous. [L¹] is the integrable functions, with the integral of
    [|f|] as its norm. Hölder's and Minkowski's inequalities are in
    Holder and Minkowski.

    Re-proved from FormalML ProbTheory/RandomVariableLpR ([IsLp],
    [IsLp_scale], [IsLp_opp], [IsLp_const], [IsLp_abs], [IsLp_plus],
    [IsL1_Finite], [Finite_abs_IsL1]; the module names no author; IBM's
    FormalML project).
    Changes: over any [[0, ∞]]-valued measure rather than a probability
    space, with section 13's integral in place of FormalML's
    expectation; [IsLp] a class over the integrability of [|f|ᵖ] rather
    than over a finite expectation; the norm a real number; the
    quotient by almost-everywhere equality is left to a later file.
    Closed under sums for [1 ≤ p] only, where [IsLp_plus] takes every
    [p ≥ 0]; of the constants only [0], where [IsLp_const] takes any
    constant on a probability space.

    Contents:
    1. Powers of measurable functions
    2. [Lᵖ] functions
    3. The norm
    4. [L¹]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLpR (`IsLp` and its
    closure instances, `IsL1_Finite`, lines 1-470 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4680 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity RealPower PowerContinuity Young.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure MeasurableReal
  IntegralScaling Integrable IntegralLinear.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Lp.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Powers of measurable functions *)

  Lemma measurable_power `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp : 0 < p) (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => power (Rabs (f x)) p).
  Proof.
    pose proof (iscontinuous_of_pt (fun y => power y p) (continuity_power p hp)).
    exact (measurable_real_continuous (fun x => Rabs (f x)) (fun y => power y p)).
  Qed.

  Lemma integrable_ext `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : X -> R) (h : forall x, f x = g x) `{!IsIntegrable mu f}
    : IsIntegrable mu g.
  Proof. exact (transport (IsIntegrable mu) (path_forall _ _ h) _). Qed.

  Lemma power_abs_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    (c y p : R) : power (Rabs (c * y)) p = power (Rabs c) p * power (Rabs y) p.
  Proof. rewrite Rabs_mult. exact (power_mult_distr _ _ p (Rabs_pos c) (Rabs_pos y)). Qed.

  (** * 2. [Lᵖ] functions *)

  Class IsLp `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (f : X -> R) := {
    lp_measurable :: IsMeasurableMap f ;
    lp_integrable :: IsIntegrable mu (fun x => power (Rabs (f x)) p) }.

  Global Instance ishprop_islp `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : IsHProp (IsLp p f).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> IsLp p f)). Qed.

  Global Instance islp_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) : IsLp p (fun _ => 0).
  Proof.
    split; [exact _ |]. refine (integrable_ext (fun _ => 0) _ _). intros x.
    rewrite Rabs_R0. exact (power_nonpos_base 0 p (Rle_refl 0))^.
  Qed.

  Example islp_zero_two `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    : IsLp 2 (fun _ => 0) := _.

  Global Instance islp_opp `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) `{!IsLp p f} : IsLp p (fun x => - f x).
  Proof.
    split; [exact _ |]. refine (integrable_ext (fun x => power (Rabs (f x)) p) _ _).
    intros x. rewrite Rabs_Ropp. reflexivity.
  Qed.

  Global Instance islp_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) `{!IsLp p f} : IsLp p (fun x => Rabs (f x)).
  Proof.
    split; [exact _ |]. refine (integrable_ext (fun x => power (Rabs (f x)) p) _ _).
    intros x. rewrite Rabs_Rabsolu. reflexivity.
  Qed.

  Global Instance islp_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p c : R) (f : X -> R) `{!IsLp p f} : IsLp p (fun x => c * f x).
  Proof.
    split; [exact _ |].
    refine (integrable_ext (fun x => power (Rabs c) p * power (Rabs (f x)) p) _ _).
    intros x. exact (power_abs_mult c (f x) p)^.
  Qed.

  Lemma islp_plus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 1 ≤ p) (f g : X -> R) `{!IsLp p f} `{!IsLp p g}
    : IsLp p (fun x => f x + g x).
  Proof.
    assert (hp0 : 0 < p) by (pose proof Rlt_0_1; linarith).
    split; [exact _ |].
    pose proof (measurable_power p hp0 (fun x => f x + g x)).
    refine (integrable_dominated mu _
              (fun x => power 2 p * (power (Rabs (f x)) p + power (Rabs (g x)) p)) _).
    intros x. rewrite (Rabs_pos_eq (power _ p) (power_nonneg _ _)).
    pose proof (power_nonneg (Rabs (f x)) p). pose proof (power_nonneg (Rabs (g x)) p).
    rewrite (Rabs_pos_eq (power 2 p * _)).
    - refine (Rle_trans _ _ _ (power_le_base _ _ p (Rlt_le_incl _ _ hp0) (Rabs_triang (f x) (g x)))
                _).
      exact (power_sum_le _ _ p (Rabs_pos _) (Rabs_pos _) hp).
    - apply Rmult_le_pos; [exact (power_nonneg 2 p) | linarith].
  Qed.

  Lemma islp_minus `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 1 ≤ p) (f g : X -> R) `{!IsLp p f} `{!IsLp p g}
    : IsLp p (fun x => f x - g x).
  Proof. exact (islp_plus p hp f (fun x => - g x)). Qed.

  (** * 3. The norm *)

  Definition lp_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : R := integral mu (fun x => power (Rabs (f x)) p).

  Definition lp_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : R := power (lp_integral p f) (/ p).

  Example lp_norm_at `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (f : X -> R)
    : lp_norm p f = power (integral mu (fun x => power (Rabs (f x)) p)) (/ p) := idpath.

  Lemma lp_integral_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (f : X -> R) : 0 ≤ lp_integral p f.
  Proof. exact (integral_nonneg mu _ (fun x => power_nonneg _ _)). Qed.

  Lemma lp_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : 0 ≤ lp_norm p f.
  Proof. exact (power_nonneg _ _). Qed.

  Lemma lp_norm_power `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (f : X -> R) : power (lp_norm p f) p = lp_integral p f.
  Proof. exact (power_cancel_inv _ p (lp_integral_nonneg p f) hp). Qed.

  Lemma lp_integral_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) : lp_integral p (fun _ => 0) = 0.
  Proof.
    unfold lp_integral. rewrite Rabs_R0, (power_nonpos_base 0 p (Rle_refl 0)).
    exact (integral_zero mu).
  Qed.

  Example lp_norm_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) : lp_norm p (fun _ => 0) = 0.
  Proof.
    unfold lp_norm. rewrite lp_integral_zero. exact (power_nonpos_base 0 _ (Rle_refl 0)).
  Qed.

  Lemma lp_integral_opp `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : lp_integral p (fun x => - f x) = lp_integral p f.
  Proof.
    unfold lp_integral. refine (ap (integral mu) (path_forall _ _ _)). intros x.
    rewrite Rabs_Ropp. reflexivity.
  Qed.

  Lemma lp_norm_opp `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : lp_norm p (fun x => - f x) = lp_norm p f.
  Proof. unfold lp_norm. rewrite lp_integral_opp. reflexivity. Qed.

  Lemma lp_integral_abs `{lem : ExcludedMiddle} `{ua : Univalence} (p : R) (f : X -> R)
    : lp_integral p (fun x => Rabs (f x)) = lp_integral p f.
  Proof.
    unfold lp_integral. refine (ap (integral mu) (path_forall _ _ _)). intros x.
    rewrite Rabs_Rabsolu. reflexivity.
  Qed.

  Lemma lp_norm_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (f : X -> R) : lp_norm p (fun x => Rabs (f x)) = lp_norm p f.
  Proof. unfold lp_norm. rewrite lp_integral_abs. reflexivity. Qed.

  Lemma lp_integral_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p c : R) (f : X -> R) `{!IsLp p f}
    : lp_integral p (fun x => c * f x) = power (Rabs c) p * lp_integral p f.
  Proof.
    unfold lp_integral.
    rewrite (ap (integral mu) (path_forall _ _ (fun x => power_abs_mult c (f x) p))).
    exact (integral_scal mu _ _).
  Qed.

  Theorem lp_norm_scal `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (p : R) (hp : 0 < p) (c : R) (f : X -> R) `{!IsLp p f}
    : lp_norm p (fun x => c * f x) = Rabs c * lp_norm p f.
  Proof.
    unfold lp_norm. rewrite (lp_integral_scal p c f).
    rewrite (power_mult_distr _ _ _ (power_nonneg _ _) (lp_integral_nonneg p f)).
    rewrite (power_inv_cancel _ p (Rabs_pos c) hp). reflexivity.
  Qed.

  (** * 4. [L¹] *)

  Lemma integrable_of_islp_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLp 1 f} : IsIntegrable mu f.
  Proof.
    refine (integrable_dominated mu f (fun x => power (Rabs (f x)) 1) _). intros x.
    rewrite (power_one _ (Rabs_pos _)), Rabs_Rabsolu. exact (Rle_refl _).
  Qed.

  Global Instance islp_one_of_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsIntegrable mu f} : IsLp 1 f.
  Proof.
    split; [exact _ |]. refine (integrable_ext (fun x => Rabs (f x)) _ _). intros x.
    exact (power_one _ (Rabs_pos _))^.
  Qed.

  Lemma lp_integral_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) : lp_integral 1 f = integral mu (fun x => Rabs (f x)).
  Proof.
    unfold lp_integral. refine (ap (integral mu) (path_forall _ _ _)). intros x.
    exact (power_one _ (Rabs_pos _)).
  Qed.

  Theorem lp_norm_one `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) : lp_norm 1 f = integral mu (fun x => Rabs (f x)).
  Proof.
    unfold lp_norm. pose proof Rlt_0_1. assert (q : / 1 = (1 : R)) by cfield_lra.
    rewrite q, (power_one _ (lp_integral_nonneg 1 f)). exact (lp_integral_one f).
  Qed.

End Lp.
