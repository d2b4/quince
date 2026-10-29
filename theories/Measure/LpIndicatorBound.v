(** Functions bounded by a multiple of an indicator are in [Lᵖ]. For
    [B ≥ 0] and [0 < p], [(B χ_D)ᵖ = Bᵖ χ_D] ([power_rind_mult]); so a
    measurable [u] with [|u| ≤ M χ_K], for [K] of finite Lebesgue
    measure, has [|u|ᵖ] dominated by the integrable [Mᵖ χ_K] and is in
    [Lᵖ] of Lebesgue measure ([islp_of_rind_bound]). Also [(a + b)ᵖ ≤
    2ᵖ (aᵖ + bᵖ)] for [a, b ≥ 0] and [0 < p] ([power_plus_le]), by
    bounding [a + b] by twice the larger. Example: the indicator of
    [[a, c)] is in [Lᵖ].

    Original.

    Contents:
    1. Bounds by a multiple of an indicator
    2. Examples

    Layer: Measure.
    Dependencies: LpIntegrable, Integrable, IndicatorReal,
    LebesgueIntervals, LebesgueBorel, Measure, MeasurableMap, Borel,
    SigmaAlgebra, ExtendedReal; Analysis RealPower; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs; Hierarchy
    Operations, Notations, Orders, Subsets, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Measure Require Import ExtendedReal SigmaAlgebra MeasurableMap Borel Measure
  LebesgueBorel LebesgueIntervals IndicatorReal Integrable LpIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Bounds by a multiple of an indicator *)

Section Bounds.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma power_rind_mult (B p : R) (hB : 0 ≤ B) (hp : 0 < p) (D : R -> HProp) (x : R)
    : power (B * rind D x) p = power B p * rind D x.
  Proof.
    destruct (LEM (D x) _) as [d | d].
    - rewrite (rind_in D x d), !Rmult_1_r. reflexivity.
    - rewrite (rind_out D x d).
      assert (e1 : B * 0 = 0) by ring_paths. assert (e2 : power B p * 0 = 0) by ring_paths.
      rewrite e1, e2. exact (power_nonpos_base 0 p (Rle_refl 0)).
  Qed.

  (** [(a + b)ᵖ ≤ 2ᵖ (aᵖ + bᵖ)], for every [0 < p]. *)
  Lemma power_plus_le (a b p : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    : power (a + b) p ≤ power (1 + 1) p * (power a p + power b p).
  Proof.
    pose proof (power_nonneg a p). pose proof (power_nonneg b p).
    pose proof (power_nonneg (1 + 1) p).
    assert (two : (0 : R) ≤ 1 + 1) by (pose proof Rlt_0_1; linarith).
    destruct (Rle_lt_dec a b) as [l | l].
    - refine (Rle_trans _ _ _ (power_le_base (a + b) ((1 + 1) * b) p (Rlt_le_incl _ _ hp) _) _).
      1: assert (e : (1 + 1) * b = b + b) by ring_paths; rewrite e; linarith.
      rewrite (power_mult_distr _ _ _ two hb).
      apply Rmult_le_compat_l; [assumption | linarith].
    - refine (Rle_trans _ _ _ (power_le_base (a + b) ((1 + 1) * a) p (Rlt_le_incl _ _ hp) _) _).
      1: assert (e : (1 + 1) * a = a + a) by ring_paths; rewrite e; linarith.
      rewrite (power_mult_distr _ _ _ two ha).
      apply Rmult_le_compat_l; [assumption | linarith].
  Qed.

  (** A measurable [u] with [|u| ≤ M χ_K], for [K] of finite measure, is
      in [Lᵖ]. *)
  Lemma islp_of_rind_bound (p : R) (hp : 0 < p) (u : R -> R) `{!IsMeasurableMap u}
    (M : R) (hM : 0 ≤ M) (K : R -> HProp) (mK : is_measurable K) (fK : lebesgue K <> infty)
    (b : forall x, Rabs (u x) ≤ M * rind K x)
    : IsLp lebesgue p u.
  Proof.
    split; [exact _ |].
    pose proof (measurable_power p hp u).
    pose proof (integrable_rind lebesgue K mK fK).
    apply (integrable_dominated lebesgue _ (fun x => power M p * rind K x)).
    intros x. rewrite (Rabs_pos_eq _ (power_nonneg _ _)).
    rewrite (Rabs_pos_eq _ (Rmult_le_pos _ _ (power_nonneg _ _) (rind_nonneg K x))).
    rewrite <- (power_rind_mult M p hM hp K x).
    exact (power_le_base _ _ _ (Rlt_le_incl _ _ hp) (b x)).
  Qed.

End Bounds.

(** * 2. Examples *)

(** The indicator of [[a, c)], bounded by [1 χ_[a, c)]. *)
Example islp_rind_ico `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (p a c : R)
  (hp : 0 < p)
  : IsLp lebesgue p (rind (ico a c)).
Proof.
  pose proof (measurable_rind (ico a c) (measurable_ico a c)).
  refine (islp_of_rind_bound p hp _ 1 (Rlt_le_incl _ _ Rlt_0_1) (ico a c) (measurable_ico a c)
            (lebesgue_ico_finite a c) (fun x => _)).
  rewrite (Rabs_pos_eq _ (rind_nonneg _ x)), Rmult_1_l. exact (Rle_refl _).
Qed.
