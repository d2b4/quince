(** The maximum norm over [Fin n] and the inverse of a scale, for
    Tsitsiklis's theorem 1. [vmax_abs n v] is the largest [|vᵢ|], or 0
    when [n = 0], by recursion on [n]; it is measurable when its
    entries are. The inverse of a measurable map at least 1 is
    measurable, since it agrees there with [y ↦ 1/max(y, 1)], which is
    continuous ([Analysis/Pi]'s [inv_dist_le]).

    Re-proved from FormalML ([Rvector_max_abs] of utils/RealVectorHilbert
    as used by QLearn/Tsitsiklis, and the measurability of [rvinv (G t)]
    inside [Tsitsiklis1], lines 3560-3575 read; the module names no
    author; IBM's FormalML project).
    Changes: coordinates [Fin n] in place of vectors of length [n + 1],
    the maximum by recursion on [n]; the inverse measurable through
    continuity rather than through [rvpower].

    Contents:
    1. The maximum norm over [Fin n]
    2. The inverse of a map at least 1

    Layer: MDP.
    Dependencies: Measure MeasurableReal, Integrable, MeasurableMap, Borel,
    SigmaAlgebra; Topology Space, RealMetric; Analysis Continuity, Pi;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs,
    Dist, MinMax; Hierarchy Operations, Notations, Orders, OrderedRing;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Topology Require Import Space RealMetric.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Pi.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableMap MeasurableReal Integrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance open_R.

(** * 1. The maximum norm over [Fin n] *)

Fixpoint vmax_abs (n : nat) : (Fin n -> R) -> R
  := match n with
     | 0%nat => fun _ => 0
     | S n => fun v => Rmax (vmax_abs n (fun i => v (inl i))) (Rabs (v (inr tt)))
     end.

Lemma vmax_abs_nonneg (n : nat) (v : Fin n -> R) : 0 ≤ vmax_abs n v.
Proof.
  destruct n as [| n]; [exact (Rle_refl 0) |].
  exact (Rle_trans _ _ _ (Rabs_pos _) (Rmax_r _ _)).
Qed.

Lemma vmax_abs_ge (n : nat) (v : Fin n -> R) (i : Fin n) : Rabs (v i) ≤ vmax_abs n v.
Proof.
  induction n as [| n IH]; [destruct i |].
  destruct i as [i | []].
  - exact (Rle_trans _ _ _ (IH (fun j => v (inl j)) i) (Rmax_l _ _)).
  - exact (Rmax_r _ _).
Qed.

Lemma vmax_abs_le (n : nat) (v : Fin n -> R) (c : R) (hc : 0 ≤ c) (h : forall i, Rabs (v i) ≤ c)
  : vmax_abs n v ≤ c.
Proof.
  induction n as [| n IH]; [exact hc |].
  exact (Rmax_lub _ _ _ (IH (fun j => v (inl j)) (fun j => h (inl j))) (h (inr tt))).
Qed.

Example vmax_abs_two : vmax_abs 2 (fun i => match i with inl _ => 1 | inr _ => - (1 + 1) end) = 1 + 1.
Proof.
  change (Rmax (Rmax 0 (Rabs 1)) (Rabs (- (1 + 1))) = 1 + 1).
  rewrite Rabs_Ropp, (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)),
    (Rabs_pos_eq (1 + 1) (ltac:(linarith) : 0 ≤ 1 + 1)), (Rmax_right 0 1 (Rlt_le_incl _ _ Rlt_0_1)).
  exact (Rmax_right _ _ (ltac:(linarith) : 1 ≤ 1 + 1)).
Qed.

Section Measurable.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  Lemma measurable_vmax_abs (n : nat) (v : Fin n -> X -> R) (hv : forall i, IsMeasurableMap (v i))
    : IsMeasurableMap (fun z => vmax_abs n (fun i => v i z)).
  Proof.
    induction n as [| n IH]; [exact (measurable_real_const 0) |].
    pose proof (IH (fun i => v (inl i)) (fun i => hv (inl i))).
    pose proof (hv (inr tt)).
    exact (measurable_real_max _ _ (IsMeasurableMap1 := measurable_real_abs _)).
  Qed.

  (** * 2. The inverse of a map at least 1 *)

  Lemma Rmax_one_dist (a b : R) : Rdist (Rmax a 1) (Rmax b 1) ≤ Rdist a b.
  Proof.
    unfold Rdist. pose proof (Rle_abs (a - b)) as p1. pose proof (Rle_abs (- (a - b))) as p2.
    rewrite Rabs_Ropp in p2.
    destruct (Rle_lt_dec a 1) as [ha | ha], (Rle_lt_dec b 1) as [hb | hb].
    all: try rewrite (Rmax_right _ _ ha); try rewrite (Rmax_left _ _ (Rlt_le_incl _ _ ha)).
    all: try rewrite (Rmax_right _ _ hb); try rewrite (Rmax_left _ _ (Rlt_le_incl _ _ hb)).
    all: apply Rabs_le; linarith.
  Qed.

  Lemma continuous_inv_max_one : IsContinuous (fun y => / Rmax y 1).
  Proof.
    apply iscontinuous_of_pt. intros x0. apply continuity_pt_of_full. intros eps heps.
    refine (tr (eps; (heps, fun x hx => _))).
    refine (Rle_lt_trans _ _ _ (inv_dist_le _ _ (Rmax_r _ _) (Rmax_r _ _)) _).
    exact (Rle_lt_trans _ _ _ (Rmax_one_dist _ _) hx).
  Qed.

  Lemma measurable_inv_ge_one (g : X -> R) `{!IsMeasurableMap g} (h : forall z, 1 ≤ g z)
    : IsMeasurableMap (fun z => / g z).
  Proof.
    refine (transport IsMeasurableMap (path_forall _ _ (fun z => ap (fun t => / t) (Rmax_left _ _ (h z)))) _).
    exact (measurable_real_continuous g _ (IsContinuous0 := continuous_inv_max_one)).
  Qed.
End Measurable.

