(** [L²] functions and their inner product. For a measure [mu], a
    function is in [L²] exactly when it is measurable and its square is
    integrable, since [|y|²] is [y y]. The product of two [L²]
    functions is integrable, being dominated by [f² + g²]; its integral
    [l2_inner f g = ∫ f g] is symmetric, additive and homogeneous in the
    first argument, non-negative on the diagonal, where it is
    [lp_integral 2 f], and it respects almost-everywhere equality. The
    indicator of a set of finite measure is in [L²], being its own
    square.

    Re-proved from FormalML ProbTheory/RandomVariableL2
    ([isfe_sqr_islp2], [islp2_isfe_sqr], [is_L2_mult_finite],
    [L2RRVinner], [L2RRV_inner_proper], [L2RRV_inner_comm],
    [L2RRV_inner_pos], [L2RRV_inner_scal], [L2RRV_inner_plus]; the
    module names no author; IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure, with section 13's
    integral in place of FormalML's expectation; the product dominated
    by [f² + g²] rather than bounded through Hölder's inequality; the
    indicators in [L²] are original.

    Contents:
    1. Squares
    2. Products of [L²] functions
    3. The inner product

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableL2
    (`isfe_sqr_islp2`, `islp2_isfe_sqr`, `is_L2_mult_finite`, `L2RRVinner` and
    its laws, lines 1-310 and 560-600 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 890 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure MeasurableReal
  AlmostEverywhere Integrable IntegralLinear IntegralAE LpIntegrable IndicatorReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Squares *)

Lemma power_two `{lem : ExcludedMiddle} `{ua : Univalence} (b : R) (hb : 0 ≤ b) : power b 2 = b * b.
Proof.
  destruct hb as [l | e].
  - rewrite (power_pred b 2 l). assert (e : 2 - 1 = 1) by cring_paths.
    rewrite e, (power_one b (Rlt_le_incl _ _ l)). reflexivity.
  - destruct e. rewrite (power_nonpos_base 0 2 (Rle_refl 0)). cring_paths.
Qed.

Lemma power_abs_two `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : power (Rabs y) 2 = y * y.
Proof. rewrite (power_two _ (Rabs_pos y)). exact (Rabs_square y). Qed.

Section L2.

  Global Instance integrable_square_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (f : X -> R) `{!IsLp mu 2 f}
    : IsIntegrable mu (fun x => f x * f x).
  Proof.
    exact (integrable_ext mu (fun x => power (Rabs (f x)) 2) _ (fun x => power_abs_two (f x))).
  Qed.

  Lemma islp_two_of_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable mu (fun x => f x * f x)}
    : IsLp mu 2 f.
  Proof.
    split; [exact _ |].
    exact (integrable_ext mu (fun x => f x * f x) _ (fun x => (power_abs_two (f x))^)).
  Qed.

  Example islp_two_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : IsLp mu 2 (fun _ : X => 0) := _.

  Lemma islp_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (A : X -> HProp) (mA : is_measurable A) (h : mu A <> infty)
    : IsLp mu 2 (rind A).
  Proof.
    pose proof (measurable_rind A mA). pose proof (integrable_rind mu A mA h).
    apply (islp_two_of_square mu); [exact _ |].
    exact (integrable_ext mu (rind A) _ (fun x => (rind_square A x)^)).
  Qed.

  (** * 2. Products of [L²] functions *)

  Global Instance integrable_mult_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsLp mu 2 f} `{!IsLp mu 2 g}
    : IsIntegrable mu (fun x => f x * g x).
  Proof.
    refine (integrable_dominated mu _ (fun x => f x * f x + g x * g x) _).
    intros x. refine (Rle_trans _ _ _ (abs_mult_le_squares (f x) (g x)) (Rle_abs _)).
  Qed.

  (** * 3. The inner product *)

  Definition l2_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f g : X -> R) : R := integral mu (fun x => f x * g x).

  Example l2_inner_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f g : X -> R) : l2_inner mu f g = integral mu (fun x => f x * g x)
    := idpath.

  Lemma l2_inner_sym `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f g : X -> R) : l2_inner mu f g = (l2_inner mu) g f.
  Proof.
    unfold l2_inner. apply ap, path_forall. intros x. exact (Rmult_comm _ _).
  Qed.

  Lemma l2_inner_plus_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g h : X -> R) `{!IsLp mu 2 f} `{!IsLp mu 2 g} `{!IsLp mu 2 h}
    : l2_inner mu (fun x => f x + g x) h = (l2_inner mu) f h + (l2_inner mu) g h.
  Proof.
    unfold l2_inner. rewrite <- (integral_plus mu (fun x => f x * h x) (fun x => g x * h x)).
    apply ap, path_forall. intros x. cring_paths.
  Qed.

  Lemma l2_inner_scal_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : R) (f g : X -> R) `{!IsLp mu 2 f} `{!IsLp mu 2 g}
    : l2_inner mu (fun x => c * f x) g = c * (l2_inner mu) f g.
  Proof.
    unfold l2_inner. rewrite <- (integral_scal mu c (fun x => f x * g x)).
    apply ap, path_forall. intros x. cring_paths.
  Qed.

  Lemma l2_inner_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (f : X -> R) : l2_inner mu f f = lp_integral mu 2 f.
  Proof.
    unfold l2_inner, lp_integral. apply ap, path_forall. intros x. exact (power_abs_two (f x))^.
  Qed.

  Lemma lp_norm_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (h : X -> R)
    : lp_norm mu 2 h * lp_norm mu 2 h = (l2_inner mu) h h.
  Proof.
    pose proof Rlt_0_2. pose proof Rlt_0_1.
    assert (hp : 0 < 2) by linarith.
    rewrite (l2_inner_self mu), <- (lp_norm_power mu 2 hp h).
    exact (power_two _ (lp_norm_nonneg mu 2 h))^.
  Qed.

  Lemma l2_inner_self_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) : 0 ≤ (l2_inner mu) f f.
  Proof. rewrite (l2_inner_self mu). exact (lp_integral_nonneg mu 2 f). Qed.

  Lemma l2_inner_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f f' g g' : X -> R) (a : ae_eq mu f f') (b : ae_eq mu g g')
    : l2_inner mu f g = (l2_inner mu) f' g'.
  Proof.
    refine (integral_ae_eq mu _ _ (ae_mono mu _ _ _ (ae_and mu _ _ a b))).
    intros x [e e']. exact (ap011 (fun s t => s * t) e e').
  Qed.

End L2.
