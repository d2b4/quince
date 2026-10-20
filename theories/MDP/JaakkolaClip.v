(** Clipping a vector to the maximum-norm ball of radius [C], for
    Jaakkola, Jordan and Singh's lemmas 2 and 3. [clip n C v] scales [v]
    by [clip_factor n C v = / max(‖v‖/C, 1)], which is 1 when [‖v‖ ≤ C]
    and [C/‖v‖] when [C < ‖v‖], the two cases of the source's
    definition. The factor lies in [(0, 1]], so the clipped vector is a
    positive multiple of [v] of norm at most [C]; it is measurable when
    the entries of [v] are, since [y ↦ / max(y, 1)] is continuous.

    Re-proved from FormalML (QLearn/jaakkola_vector, [pos_to_nneg],
    [Rvector_clip], [Rvector_clip_le], [vecrvclip], [vecrvclip_alt],
    [Rvector_clip_scale], [vecrvclip_not_0], [vecrvclip_choice] and
    [vecrvclip_rv], lines 1-166 and 2236-2363 read; the module names no
    author; IBM's FormalML project).
    Changes: coordinates [Fin n] in place of vectors; the factor
    [/ max(‖v‖/C, 1)] in place of a case on [‖v‖ > C], so that the
    scale is one formula and measurability follows from continuity
    rather than from a measurable choice between two maps; [C] a real
    with [0 < C] as a hypothesis in place of a [posreal].

    Contents:
    1. The maximum norm of a multiple
    2. The clipping factor and the clipped vector
    3. Measurability

    Layer: MDP.
    Dependencies: MDP TsitsiklisNorm; Measure MeasurableReal,
    MeasurableMap, Borel, SigmaAlgebra; Topology Space, RealMetric;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle, Archimedean, MinMax; Hierarchy Operations, Notations,
    Orders, OrderedRing; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Archimedean MinMax.
From Quince.Topology Require Import Space RealMetric.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableMap MeasurableReal.
From Quince.MDP Require Import TsitsiklisNorm.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance open_R.

(** * 1. The maximum norm of a multiple *)

Lemma Rmax_mult_nonneg (a x y : R) (ha : 0 ≤ a) : Rmax (a * x) (a * y) = a * Rmax x y.
Proof.
  destruct (Rle_lt_dec x y) as [h | h].
  - rewrite (Rmax_right _ _ h). exact (Rmax_right _ _ (Rmult_le_compat_l _ _ _ ha h)).
  - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ h)).
    exact (Rmax_left _ _ (Rmult_le_compat_l _ _ _ ha (Rlt_le_incl _ _ h))).
Qed.

Lemma vmax_abs_scale (n : nat) (a : R) (v : Fin n -> R)
  : vmax_abs n (fun i => a * v i) = Rabs a * vmax_abs n v.
Proof.
  induction n as [| n IH]; [simpl; ring_paths |].
  simpl. rewrite (IH (fun i => v (inl i))), Rabs_mult.
  exact (Rmax_mult_nonneg _ _ _ (Rabs_pos a)).
Qed.

(** * 2. The clipping factor and the clipped vector *)

Definition clip_factor (n : nat) (C : R) (v : Fin n -> R) : R := / Rmax (/ C * vmax_abs n v) 1.

Definition clip (n : nat) (C : R) (v : Fin n -> R) : Fin n -> R := fun i => clip_factor n C v * v i.

Lemma Rinv_one : / (1 : R) = 1.
Proof. field_paths. exact Req_1_neq_0. Qed.

Lemma clip_factor_le_one (n : nat) (C : R) (v : Fin n -> R) : clip_factor n C v ≤ 1.
Proof.
  unfold clip_factor.
  exact (transport (fun t => _ ≤ t) Rinv_one (Rinv_le_contravar _ _ Rlt_0_1 (Rmax_r _ _))).
Qed.

Lemma clip_factor_pos (n : nat) (C : R) (v : Fin n -> R) : 0 < clip_factor n C v.
Proof. exact (Rinv_pos _ (Rlt_le_trans _ _ _ Rlt_0_1 (Rmax_r _ _))). Qed.

Section Clip.
  Context (n : nat) (C : R) (hC : 0 < C).

  Lemma clip_factor_of_le (v : Fin n -> R) (h : vmax_abs n v ≤ C) : clip_factor n C v = 1.
  Proof.
    unfold clip_factor. refine (ap (fun t => / t) (Rmax_right _ _ _) @ Rinv_one).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hC)) h) _).
    rewrite (Rinv_l_left C (fun e => Rlt_irrefl _ (transport (Rlt 0) e hC))). exact (Rle_refl 1).
  Qed.

  Lemma clip_factor_of_gt (v : Fin n -> R) (h : C < vmax_abs n v) : clip_factor n C v = C / vmax_abs n v.
  Proof.
    pose proof (Rlt_trans _ _ _ hC h) as hv.
    assert (h1 : 1 ≤ / C * vmax_abs n v).
    { refine (Rle_trans _ _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hC)) (Rlt_le_incl _ _ h))).
      rewrite (Rinv_l_left C (fun e => Rlt_irrefl _ (transport (Rlt 0) e hC))). exact (Rle_refl 1). }
    unfold clip_factor. rewrite (Rmax_left _ _ h1).
    field_paths. exact (Logic.conj (Rlt_Req_neq' _ hv) (Rlt_Req_neq' _ hC)).
  Qed.

  Lemma vmax_abs_clip (v : Fin n -> R) : vmax_abs n (clip n C v) = clip_factor n C v * vmax_abs n v.
  Proof.
    unfold clip. rewrite vmax_abs_scale.
    exact (ap (fun t => t * vmax_abs n v) (Rabs_pos_eq _ (Rlt_le_incl _ _ (clip_factor_pos n C v)))).
  Qed.

  Lemma clip_le (v : Fin n -> R) : vmax_abs n (clip n C v) ≤ C.
  Proof.
    rewrite vmax_abs_clip. destruct (Rle_lt_dec (vmax_abs n v) C) as [h | h].
    - rewrite (clip_factor_of_le v h). rewrite Rmult_1_l. exact h.
    - rewrite (clip_factor_of_gt v h).
      assert (e : C / vmax_abs n v * vmax_abs n v = C).
      { field_paths. exact (Rlt_Req_neq' _ (Rlt_trans _ _ _ hC h)). }
      rewrite e. exact (Rle_refl C).
  Qed.

  Lemma clip_of_le (v : Fin n -> R) (h : vmax_abs n v ≤ C) (i : Fin n) : clip n C v i = v i.
  Proof. unfold clip. rewrite (clip_factor_of_le v h). exact (Rmult_1_l _). Qed.

  Lemma clip_of_gt (v : Fin n -> R) (h : C < vmax_abs n v) (i : Fin n)
    : clip n C v i = C / vmax_abs n v * v i.
  Proof. unfold clip. rewrite (clip_factor_of_gt v h). reflexivity. Qed.

  Lemma vmax_abs_clip_of_gt (v : Fin n -> R) (h : C < vmax_abs n v) : vmax_abs n (clip n C v) = C.
  Proof.
    rewrite vmax_abs_clip, (clip_factor_of_gt v h).
    field_paths. exact (Rlt_Req_neq' _ (Rlt_trans _ _ _ hC h)).
  Qed.
End Clip.

Example clip_factor_two : clip_factor 2 1 (fun i => match i with inl _ => 1 | inr _ => - (1 + 1) end) = / (1 + 1).
Proof.
  rewrite (clip_factor_of_gt 2 1 Rlt_0_1 _ (transport (Rlt 1) vmax_abs_two^ (ltac:(linarith) : (1 : R) < 1 + 1))).
  rewrite vmax_abs_two. field_paths. exact (Rlt_Req_neq' _ (ltac:(linarith) : (0 : R) < 1 + 1)).
Qed.

Example clip_two : clip 2 1 (fun i => match i with inl _ => 1 | inr _ => - (1 + 1) end) (inr tt) = - (1 : R).
Proof.
  unfold clip. rewrite clip_factor_two. field_paths.
  exact (Rlt_Req_neq' _ (ltac:(linarith) : (0 : R) < 1 + 1)).
Qed.

(** * 3. Measurability *)

Section Measurable.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X} (n : nat) (C : R)
    (v : Fin n -> X -> R) (hv : forall i, IsMeasurableMap (v i)).

  Lemma measurable_clip_factor : IsMeasurableMap (fun z => clip_factor n C (fun i => v i z)).
  Proof.
    pose proof (measurable_vmax_abs n v hv).
    exact (measurable_real_continuous (fun z => / C * vmax_abs n (fun i => v i z)) _
             (IsContinuous0 := continuous_inv_max_one)).
  Qed.

  Lemma measurable_clip (i : Fin n) : IsMeasurableMap (fun z => clip n C (fun j => v j z) i).
  Proof.
    pose proof measurable_clip_factor. pose proof (hv i).
    exact (measurable_real_mult (fun z => clip_factor n C (fun j => v j z)) (v i)).
  Qed.
End Measurable.
