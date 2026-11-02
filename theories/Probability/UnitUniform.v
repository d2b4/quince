(** The uniform law on [(0, 1)]: Lebesgue measure restricted to the
    open unit interval ([unit_uniform]), read as reals, is a probability
    measure ([isprobabilitymeasure_unit_uniform]). A set that holds
    [(0, c)] and, inside [(0, 1)], lies in [(0, c]] has measure [c]
    ([unit_uniform_squeeze]): Lebesgue measure is an outer measure, so
    monotone on every set, and squeezes it between [c] for [(0, c)] and
    [c] for [[0, c]]. So the distribution function is [c ↦ c] on
    [[0, 1]] ([unit_uniform_le]).

    Original; textbook statements.

    Contents:
    1. The uniform law
    2. Sets between two intervals
    3. Examples

    Layer: Probability.
    Dependencies: ProbabilityMeasure; Measure SigmaFinite, LebesgueBorel,
    ExtendedSup, ExtendedReal, ExtendedSeries, ExtendedToReal,
    IntegralScaling, IntervalLength, StepFunction, Borel, SigmaAlgebra;
    Topology CompactInterval; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities; Hierarchy Operations, Notations, Orders,
    BoundedLattice, HPropLattice, Subsets, Projective; HoTT Basics, Types,
    Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders BoundedLattice HPropLattice Subsets
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import CompactInterval.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal ExtendedSeries ExtendedSup
  ExtendedToReal IntegralScaling IntervalLength StepFunction LebesgueBorel SigmaFinite.
From Quince.Probability Require Import ProbabilityMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section UnitUniform.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The uniform law *)

  Definition unit_uniform (U : R -> HProp) : R
    := to_real (restrict lebesgue (open_interval 0 1) U).

  Lemma lebesgue_unit_interval : lebesgue (open_interval 0 1) = of_real 1.
  Proof.
    refine (lebesgue_open_interval 0 1 (Rlt_le_incl _ _ Rlt_0_1) @ ap of_real _). ring_paths.
  Qed.

  Lemma unit_uniform_finite (U : R -> HProp) : restrict lebesgue (open_interval 0 1) U <> infty.
  Proof.
    refine (finite_le _ _ _ (transport (fun t => t <> infty) lebesgue_unit_interval^
                              (of_real_ne_infty 1))).
    apply lebesgue_outer_mono. intros x h. exact (snd h).
  Qed.

  Global Instance isprobabilitymeasure_unit_uniform : IsProbabilityMeasure unit_uniform.
  Proof.
    pose proof (ismeasure_restrict lebesgue (open_interval 0 1) (measurable_open_interval 0 1)).
    snapply Build_IsProbabilityMeasure.
    - exact (isfinitemeasure_to_real _ unit_uniform_finite).
    - unfold unit_uniform, restrict. rewrite meet_top_l, lebesgue_unit_interval.
      exact (to_real_of_real _ (Rlt_le_incl _ _ Rlt_0_1)).
  Qed.

  (** * 2. Sets between two intervals *)

  Lemma unit_uniform_squeeze (S : R -> HProp) (c : R) (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (lo : forall u, 0 < u -> u < c -> S u) (hi : forall u, 0 < u -> u < 1 -> S u -> u ≤ c)
    : unit_uniform S = c.
  Proof.
    assert (e : restrict lebesgue (open_interval 0 1) S = of_real c).
    { assert (ec : of_real (c - 0) = of_real c) by (apply ap; ring_paths).
      refine (partial_order_antisymmetric _ _ _ _).
      - rewrite <- ec, <- (lebesgue_closed_interval 0 c h0).
        apply lebesgue_outer_mono. intros u [s [p q]]. exact (Rlt_le_incl _ _ p, hi u p q s).
      - rewrite <- ec, <- (lebesgue_open_interval 0 c h0).
        apply lebesgue_outer_mono. intros u [p q]. refine (lo u p q, (p, _)).
        exact (Rlt_le_trans _ _ _ q h1). }
    unfold unit_uniform. rewrite e. exact (to_real_of_real _ h0).
  Qed.

  (** * 3. Examples *)

  Example unit_uniform_at (U : R -> HProp)
    : unit_uniform U = to_real (lebesgue (U ⊓ open_interval 0 1))
    := idpath.

  (** The distribution function of the uniform law, on [[0, 1]]. *)
  Example unit_uniform_le (c : R) (h0 : 0 ≤ c) (h1 : c ≤ 1)
    : unit_uniform (fun u => Build_HProp (u ≤ c)) = c.
  Proof.
    apply unit_uniform_squeeze; try assumption.
    - intros u _ q. exact (Rlt_le_incl _ _ q).
    - intros u _ _ s. exact s.
  Qed.

End UnitUniform.
