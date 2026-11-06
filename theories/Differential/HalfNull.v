(** The boundary of the half-space, [x₀ = 0], is null for [lebesgue_vec]: it is a countable union of
    boxes with one side of length [0] ([hyperplane_null]). So an integral over a half-open set
    [A] is the integral over its part with [x₀ < 0] ([integral_half_interior]), which links
    [Differential/HalfChartIntegral], over that part, to [Differential/StokesHalfChart], over [A].

    Original. Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.11 (p. 129), takes
    this as read.

    Contents:
    1. The hyperplane is null
    2. An integral over a half-open set

    Layer: Differential.
    Dependencies: VecInsert, VecPrepend, HalfSpace, HalfInterior; Measure ExtendedArith, ExtendedReal,
    SigmaAlgebra, Measure, MeasureLimits, MeasurableMap, Borel, IndicatorReal, Integrable, IntegralAE,
    AlmostEverywhere, VecSigma, LebesgueVec; Topology CompactInterval, CompactBox; LinearAlgebra
    PermSum, DotProduct; Tensor WedgeOne; Algebra FreeModule; Numbers Linarith; Reals Axioms, Ring, Order, Derived,
    Inequalities; Hierarchy FinSets, Operations, Notations, Subsets, Orders, Projective; HoTT Basics,
    Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Orders Projective.
From Quince.Reals Require Import Axioms Ring Order Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import PermSum DotProduct.
From Quince.Tensor Require Import WedgeOne.
From Quince.Topology Require Import CompactInterval CompactBox.
From Quince.Measure Require Import ExtendedArith ExtendedReal ExtendedSeries SigmaAlgebra Measure
  MeasureLimits MeasurableMap Borel IndicatorReal Integrable AlmostEverywhere IntegralAE VecSigma
  LebesgueVec.
From Quince.Differential Require Import VecInsert VecPrepend HalfSpace HalfInterior.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HalfNull.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}.

  Local Notation vec := (fvec (R := R) n.+1).

  (** * 1. The hyperplane is null *)

  Definition hyperplane : vec -> HProp := fun x => closed_interval 0 0 (x fin_zero).

  Example hyperplane_at (x : vec) : hyperplane x = closed_interval 0 0 (x fin_zero) := idpath.

  Local Definition low (m : nat) : Fin n.+1 -> R := fprepend 0 (fun _ => - INR m).
  Local Definition high (m : nat) : Fin n.+1 -> R := fprepend 0 (fun _ => INR m).

  Local Lemma low_high (m : nat) (i : Fin n.+1) : low m i ≤ high m i.
  Proof.
    pose proof (INR_nonneg m) as h. revert i.
    refine (fskip_cases n fin_zero _ _ _).
    - unfold low, high. rewrite !fprepend_zero. exact (Rle_refl 0).
    - intro q. unfold low, high. rewrite !fprepend_skip. linarith.
  Qed.

  Local Lemma box_null (m : nat) : lebesgue_vec n.+1 (vec_box (low m) (high m)) = 0.
  Proof.
    rewrite (lebesgue_vec_box n.+1 _ _ (low_high m)).
    rewrite (prod_fin_zero n.+1 _ fin_zero).
    - exact of_real_zero.
    - unfold low, high. rewrite !fprepend_zero. ring_paths.
  Qed.

  Local Lemma hyperplane_in_box (x : vec) (hx : hyperplane x)
    : merely {m : nat & vec_box (low m) (high m) x}.
  Proof.
    pose (c := 1 + dot x x).
    refine (Trunc_functor (-1) _ (archimedes c)). intros [m hm]. exists m.
    intro i. revert i. refine (fskip_cases n fin_zero _ _ _).
    - unfold low, high. rewrite !fprepend_zero. exact hx.
    - intro q. unfold low, high. rewrite !fprepend_skip.
      set (t := x (fskip n fin_zero q)).
      assert (hc : t * t ≤ dot x x) by exact (coord_sq_le_dot x (fskip n fin_zero q)).
      assert (s0 : 0 ≤ (t - 1) * (t - 1)) by exact (Rle_0_sqr (t - 1)).
      assert (s1 : 0 ≤ (t + 1) * (t + 1)) by exact (Rle_0_sqr (t + 1)).
      assert (e0 : (t - 1) * (t - 1) = t * t - 2 * t + 1) by ring_paths.
      assert (e1 : (t + 1) * (t + 1) = t * t + 2 * t + 1) by ring_paths.
      rewrite e0 in s0. rewrite e1 in s1. unfold c in hm.
      split; linarith.
  Qed.

  Theorem measurable_hyperplane : is_measurable hyperplane.
  Proof.
    exact (measurable_vec_coord n.+1 fin_zero _ (borel_closed_interval 0 0)).
  Qed.

  Theorem hyperplane_null : lebesgue_vec n.+1 hyperplane = 0.
  Proof.
    set (U := fun m x => vec_box (low m) (high m) x).
    assert (mU : forall m, is_measurable (U m)) by exact (fun m => measurable_vec_box n.+1 _ _).
    apply le_zero_eq.
    refine (transitivity (emeasure_mono _ hyperplane (sup U) measurable_hyperplane
                            (measurable_sup U mU) _) _).
    - intros x hx. rewrite sup_subset_at. exact (hyperplane_in_box x hx).
    - refine (transitivity (emeasure_countable_subadditive _ U mU) _).
      assert (e : (fun m => lebesgue_vec n.+1 (U m)) = fun _ => 0).
      { apply path_forall; intro m. exact (box_null m). }
      rewrite e, esum_zero. exact (reflexivity _).
  Qed.

  (** * 2. An integral over a half-open set *)

  Theorem integral_half_interior (A : vec -> HProp) (hA : forall x, A x -> halfspace n x)
    (g : vec -> R)
    : integral (lebesgue_vec n.+1) (fun x => rind A x * g x)
      = integral (lebesgue_vec n.+1) (fun x => rind (half_interior A) x * g x).
  Proof.
    refine (integral_ae_eq _ _ _ _).
    refine (Build_ae (lebesgue_vec n.+1) hyperplane measurable_hyperplane hyperplane_null _).
    intros x nx.
    destruct (LEM (A x) _) as [ax | na].
    - assert (lt : x fin_zero < 0).
      { destruct (Rle_lt_dec 0 (x fin_zero)) as [p | p]; [| exact p].
        exact (Empty_rec (nx (p, hA x ax))). }
      rewrite (rind_in A x ax), (rind_in (half_interior A) x (ax, lt)). reflexivity.
    - rewrite (rind_out A x na), (rind_out (half_interior A) x (fun h => na (fst h))).
      reflexivity.
  Qed.

End HalfNull.
