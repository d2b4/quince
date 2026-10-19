(** [L²] functions and their inner product. For a measure [mu], a
    function is in [L²] exactly when it is measurable and its square is
    integrable, since [|y|²] is [y y]. The product of two [L²]
    functions is integrable, being dominated by [f² + g²]; its integral
    [l2_inner f g = ∫ f g] is symmetric, additive and homogeneous in the
    first argument, non-negative on the diagonal, where it is
    [lp_integral 2 f], and it respects almost-everywhere equality.

    Re-proved from FormalML ProbTheory/RandomVariableL2
    ([isfe_sqr_islp2], [islp2_isfe_sqr], [is_L2_mult_finite],
    [L2RRVinner], [L2RRV_inner_proper], [L2RRV_inner_comm],
    [L2RRV_inner_pos], [L2RRV_inner_scal], [L2RRV_inner_plus]; the
    module names no author; IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure, with section 13's
    integral in place of FormalML's expectation; the product dominated
    by [f² + g²] rather than bounded through Hölder's inequality.

    Contents:
    1. Squares
    2. Products of [L²] functions
    3. The inner product

    Layer: Measure.
    Dependencies: IntegralAE, IntegralLinear, Integrable, LpIntegrable,
    AlmostEverywhere, MeasurableReal, Measure, Borel, MeasurableMap,
    SigmaAlgebra, ExtendedReal; Topology InnerNorm; Analysis RealPower;
    Numbers Linarith;
    Reals Axioms, Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy
    Operations, Notations, Orders, OrderedRing; HoTT Basics, Types,
    ExcludedMiddle.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure MeasurableReal
  AlmostEverywhere Integrable IntegralLinear IntegralAE LpIntegrable.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Squares *)

Lemma power_two (b : R) (hb : 0 ≤ b) : power b 2 = b * b.
Proof.
  destruct hb as [l | e].
  - rewrite (power_pred b 2 l). assert (e : 2 - 1 = 1) by ring_paths.
    rewrite e, (power_one b (Rlt_le_incl _ _ l)). reflexivity.
  - destruct e. rewrite (power_nonpos_base 0 2 (Rle_refl 0)). ring_paths.
Qed.

Lemma power_abs_two (y : R) : power (Rabs y) 2 = y * y.
Proof. rewrite (power_two _ (Rabs_pos y)). exact (Rabs_square y). Qed.

Lemma abs_mult_le_squares (a b : R) : Rabs (a * b) ≤ a * a + b * b.
Proof.
  rewrite Rabs_mult, <- (Rabs_square a), <- (Rabs_square b).
  pose proof (Rabs_pos a). pose proof (Rabs_pos b).
  pose proof (Rmult_le_pos _ _ (Rabs_pos a) (Rabs_pos b)).
  assert (q : 0 ≤ (Rabs a - Rabs b) * (Rabs a - Rabs b)).
  { destruct (Rle_lt_dec 0 (Rabs a - Rabs b)) as [l | l].
    - exact (Rmult_le_pos _ _ l l).
    - assert (l' : 0 ≤ - (Rabs a - Rabs b)) by linarith.
      pose proof (Rmult_le_pos _ _ l' l') as r.
      assert (e : - (Rabs a - Rabs b) * - (Rabs a - Rabs b)
                  = (Rabs a - Rabs b) * (Rabs a - Rabs b)) by ring_paths.
      rewrite e in r. exact r. }
  assert (e : (Rabs a - Rabs b) * (Rabs a - Rabs b)
              = Rabs a * Rabs a + Rabs b * Rabs b - 2 * (Rabs a * Rabs b)) by ring_paths.
  rewrite e in q. linarith.
Qed.

Section L2.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  Global Instance integrable_square_l2 (f : X -> R) `{!IsLp mu 2 f}
    : IsIntegrable mu (fun x => f x * f x).
  Proof.
    exact (integrable_ext mu (fun x => power (Rabs (f x)) 2) _ (fun x => power_abs_two (f x))).
  Qed.

  Lemma islp_two_of_square (f : X -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable mu (fun x => f x * f x)}
    : IsLp mu 2 f.
  Proof.
    split; [exact _ |].
    exact (integrable_ext mu (fun x => f x * f x) _ (fun x => (power_abs_two (f x))^)).
  Qed.

  Example islp_two_zero : IsLp mu 2 (fun _ : X => 0) := _.

  (** * 2. Products of [L²] functions *)

  Global Instance integrable_mult_l2 (f g : X -> R) `{!IsLp mu 2 f} `{!IsLp mu 2 g}
    : IsIntegrable mu (fun x => f x * g x).
  Proof.
    refine (integrable_dominated mu _ (fun x => f x * f x + g x * g x) _).
    intros x. refine (Rle_trans _ _ _ (abs_mult_le_squares (f x) (g x)) (Rle_abs _)).
  Qed.

  (** * 3. The inner product *)

  Definition l2_inner (f g : X -> R) : R := integral mu (fun x => f x * g x).

  Example l2_inner_at (f g : X -> R) : l2_inner f g = integral mu (fun x => f x * g x)
    := idpath.

  Lemma l2_inner_sym (f g : X -> R) : l2_inner f g = l2_inner g f.
  Proof.
    unfold l2_inner. apply ap, path_forall. intros x. exact (Rmult_comm _ _).
  Qed.

  Lemma l2_inner_plus_l (f g h : X -> R) `{!IsLp mu 2 f} `{!IsLp mu 2 g} `{!IsLp mu 2 h}
    : l2_inner (fun x => f x + g x) h = l2_inner f h + l2_inner g h.
  Proof.
    unfold l2_inner. rewrite <- (integral_plus mu (fun x => f x * h x) (fun x => g x * h x)).
    apply ap, path_forall. intros x. ring_paths.
  Qed.

  Lemma l2_inner_scal_l (c : R) (f g : X -> R) `{!IsLp mu 2 f} `{!IsLp mu 2 g}
    : l2_inner (fun x => c * f x) g = c * l2_inner f g.
  Proof.
    unfold l2_inner. rewrite <- (integral_scal mu c (fun x => f x * g x)).
    apply ap, path_forall. intros x. ring_paths.
  Qed.

  Lemma l2_inner_self (f : X -> R) : l2_inner f f = lp_integral mu 2 f.
  Proof.
    unfold l2_inner, lp_integral. apply ap, path_forall. intros x. exact (power_abs_two (f x))^.
  Qed.

  Lemma l2_inner_self_nonneg (f : X -> R) : 0 ≤ l2_inner f f.
  Proof. rewrite l2_inner_self. exact (lp_integral_nonneg mu 2 f). Qed.

  Lemma l2_inner_ae_eq (f f' g g' : X -> R) (a : ae_eq mu f f') (b : ae_eq mu g g')
    : l2_inner f g = l2_inner f' g'.
  Proof.
    refine (integral_ae_eq mu _ _ (ae_mono mu _ _ _ (ae_and mu _ _ a b))).
    intros x [e e']. exact (ap011 (fun s t => s * t) e e').
  Qed.

End L2.
