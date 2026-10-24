(** The maximum norm over [Fin n] and the inverse of a scale, for
    Tsitsiklis's theorem 1. [vmax_abs n v] is the largest [|vᵢ|], or 0
    when [n = 0], by recursion on [n]: [Analysis/FiniteMax]'s [fmax] of
    the [|vᵢ|], monotone, homogeneous ([|a|] times the norm of [v] for
    [a v]) and with the triangle inequalities for a sum and a difference; it is measurable when its entries are. The inverse of a measurable map at least 1 is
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
    Dependencies: Measure MeasurableReal, Integrable, MeasurableMap,
    Borel, SigmaAlgebra; Topology Space, RealMetric; Analysis
    Continuity, Pi, FiniteMax; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Dist, MinMax; Hierarchy
    Operations, Notations, Orders, FinInduction, FinNat, FinSeq,
    FinSets; Combinatorics FiniteTypes; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Topology Require Import Space RealMetric.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Pi FiniteMax.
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

(** The maximum norm is [Analysis/FiniteMax]'s maximum of the [|vᵢ|]. *)
Lemma vmax_abs_scale (n : nat) (a : R) (v : Fin n -> R)
  : vmax_abs n (fun i => a * v i) = Rabs a * vmax_abs n v.
Proof.
  induction n as [| n IH]; [simpl; ring_paths |].
  simpl. rewrite (IH (fun i => v (inl i))), Rabs_mult.
  exact (Rmax_mult_l _ _ _ (Rabs_pos a)).
Qed.

Lemma vmax_abs_fmax (n : nat) (v : Fin n -> R) : vmax_abs n v = fmax (fun i => Rabs (v i)).
Proof.
  apply Rle_antisym.
  - exact (vmax_abs_le n v _ (fmax_nonneg _) (fmax_ge (fun i => Rabs (v i)))).
  - exact (fmax_le _ _ (vmax_abs_nonneg n v) (vmax_abs_ge n v)).
Qed.

(** A vector bounded coordinatewise by another has at most its norm. *)
Lemma vmax_abs_mono (n : nat) (u v : Fin n -> R) (h : forall j, Rabs (u j) ≤ v j)
  : vmax_abs n u ≤ vmax_abs n v.
Proof.
  rewrite !vmax_abs_fmax. apply fmax_mono. intros j.
  exact (Rle_trans _ _ _ (h j) (Rle_abs (v j))).
Qed.

(** [‖u + v‖ ≤ ‖u‖ + ‖v‖] in the maximum norm. *)
Lemma vmax_abs_add_le (n : nat) (u v : Fin n -> R)
  : vmax_abs n (fun j => u j + v j) ≤ vmax_abs n u + vmax_abs n v.
Proof.
  pose proof (vmax_abs_nonneg n u). pose proof (vmax_abs_nonneg n v).
  refine (vmax_abs_le n _ (vmax_abs n u + vmax_abs n v) (ltac:(linarith)) _). intros j.
  pose proof (Rabs_triang (u j) (v j)).
  pose proof (vmax_abs_ge n u j). pose proof (vmax_abs_ge n v j). linarith.
Qed.

(** [‖u - v‖ ≤ ‖u‖ + ‖v‖] in the maximum norm. *)
Lemma vmax_abs_sub_le (n : nat) (u v : Fin n -> R)
  : vmax_abs n (fun j => u j - v j) ≤ vmax_abs n u + vmax_abs n v.
Proof.
  pose proof (vmax_abs_nonneg n u). pose proof (vmax_abs_nonneg n v).
  refine (vmax_abs_le n _ (vmax_abs n u + vmax_abs n v) (ltac:(linarith)) _). intros j.
  pose proof (Rabs_triang (u j) (- v j)) as tr. rewrite Rabs_Ropp in tr.
  pose proof (vmax_abs_ge n u j). pose proof (vmax_abs_ge n v j). exact (ltac:(linarith)).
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

  Lemma continuous_inv_max_one : IsContinuous (fun y => / Rmax y 1).
  Proof.
    apply iscontinuous_of_pt. intros x0. apply continuity_pt_of_full. intros eps heps.
    refine (tr (eps; (heps, fun x hx => _))).
    refine (Rle_lt_trans _ _ _ (inv_dist_le _ _ (Rmax_r _ _) (Rmax_r _ _)) _).
    rewrite (Rmax_comm x 1), (Rmax_comm x0 1). exact (Rle_lt_trans _ _ _ (Rmax_dist 1 x x0) hx).
  Qed.

  Lemma measurable_inv_ge_one (g : X -> R) `{!IsMeasurableMap g} (h : forall z, 1 ≤ g z)
    : IsMeasurableMap (fun z => / g z).
  Proof.
    refine (transport IsMeasurableMap (path_forall _ _ (fun z => ap (fun t => / t) (Rmax_left _ _ (h z)))) _).
    exact (measurable_real_continuous g _ (IsContinuous0 := continuous_inv_max_one)).
  Qed.
End Measurable.

