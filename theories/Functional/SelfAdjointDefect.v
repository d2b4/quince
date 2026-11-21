(** Unit vectors almost maximising [‖T v‖] for a bounded operator on a
    real inner product space ([unit_above], [unit_near]), and for a
    self-adjoint [T] the bound
    [‖T² v − ‖T‖² v‖² ≤ ‖T‖² (‖T‖² − ‖T v‖²)] at a unit [v]
    ([square_defect_le]), with its consequences for an almost
    maximising [v] ([square_defect_small], [square_defect_norm_lt]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), the proof of 10.96, p. 326, for [T* = T]: Axler
    bounds [‖T*T f‖²] by [‖T‖⁴], and here by [‖T‖² ‖T f‖²], which gives
    [‖T‖² (‖T‖² − ‖T f‖²)] in place of his [2‖T‖⁴ − 2‖T‖² ‖T f‖²]. The
    unit vectors with [‖T v‖ > t] for each [t < ‖T‖] come from
    [OperatorNorm.op_norm_least] and [BoundedLinear.bound_of_scaled] by
    excluded middle.

    Contents:
    1. Almost maximising vectors
    2. The defect of [T²]

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Parallelogram.
From Quince.Analysis Require Import Sequences.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import OperatorNorm.
From Quince.Functional Require Import SelfAdjoint.

Local Open Scope hierarchy_scope.

Section Defect.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. Almost maximising vectors *)

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T}.

  Local Notation a := (op_norm (inner_norm ip) (inner_norm ip) T).

  (** Below [‖T‖], some unit vector has a larger image. *)
  Lemma unit_above (t : R) (ht0 : 0 ≤ t) (ht : t < a)
    : merely {v : V & prod (inner_norm ip v = 1) (t < inner_norm ip (T v))}.
  Proof.
    destruct (LEM (merely {v : V & prod (inner_norm ip v = 1) (t < inner_norm ip (T v))}) _)
      as [p | np]; [exact p |].
    assert (h : forall v, inner_norm ip v = 1 -> inner_norm ip (T v) ≤ t).
    { intros v hv. destruct (ordered_field_trichotomy (inner_norm ip (T v)) t) as [[l | e] | g].
      - exact (Rlt_le_incl _ _ l).
      - exact (Rle_rewrite_l e^ (Rle_refl _)).
      - elim (np (tr (v; (hv, g)))). }
    pose proof (bound_of_scaled Rabs (inner_norm ip) (inner_norm ip) T 1 t Rlt_0_1 h) as b.
    assert (ht1 : 0 ≤ t / 1) by positivity.
    pose proof (op_norm_least (inner_norm ip) (inner_norm ip) T _ ht1 b) as c.
    assert (e : t / 1 = t) by cfield_paths. rewrite e in c.
    elim (Rlt_not_le _ _ ht c).
  Qed.

  (** For [‖T‖ > 0] and each [n], a unit vector [v] with
      [‖T‖ − ‖T v‖ < 1/(n+1)]. *)
  Lemma unit_near (ha : 0 < a) (n : nat)
    : merely {v : V & prod (inner_norm ip v = 1) (a - inner_norm ip (T v) < / INR (S n))}.
  Proof.
    pose proof (Rinv_pos _ (INR_S_pos n)) as hn.
    destruct (ordered_field_trichotomy (a - / INR (S n)) 0) as [[l | e] | g].
    - refine (Trunc_functor (-1) _ (unit_above 0 (Rle_refl 0) ha)). intros [v [hv h]].
      refine (v; (hv, _)). linarith.
    - refine (Trunc_functor (-1) _ (unit_above 0 (Rle_refl 0) ha)). intros [v [hv h]].
      refine (v; (hv, _)). linarith.
    - refine (Trunc_functor (-1) _ (unit_above (a - / INR (S n)) (Rlt_le_incl _ _ g) _)).
      + intros [v [hv h]]. refine (v; (hv, _)). linarith.
      + linarith.
  Qed.

  Context (sT : IsSelfAdjoint ip T).

  (** * 2. The defect of [T²] *)

  (** The estimate in the proof of Axler's 10.96, with [T* = T]. *)
  Lemma square_defect_le (v : V) (hv : inner_norm ip v = 1)
    : ip (T (T v) - scalar (a * a) v) (T (T v) - scalar (a * a) v)
      ≤ a * a * (a * a - inner_norm ip (T v) * inner_norm ip (T v)).
  Proof.
    assert (e1 : ip v v = 1) by (rewrite <- (inner_norm_square ip v), hv; cring_paths).
    assert (e2 : ip (T (T v)) v = inner_norm ip (T v) * inner_norm ip (T v)).
    { rewrite (sT (T v) v). exact (inner_norm_square ip (T v))^. }
    assert (e3 : ip (T (T v)) (T (T v)) = inner_norm ip (T (T v)) * inner_norm ip (T (T v)))
      by exact (inner_norm_square ip _)^.
    pose proof (op_norm_le Rabs (inner_norm ip) (inner_norm ip) T (T v)) as b.
    pose proof (inner_norm_nonneg ip (T (T v))) as b0.
    pose proof (mult_le_both _ _ _ _ b0 b0 b b) as b2.
    inner_expand ip. rewrite (inner_sym ip v (T (T v))), e1, e2, e3.
    refine (Rle_trans _ _ _ (Rplus_le_compat_r _ _ _ (Rplus_le_compat_r _ _ _ b2))
              (Rle_rewrite_l _ (Rle_refl _))).
    cring_paths.
  Qed.

  (** With [‖T‖ − ‖T v‖ < d], the defect is below [2 ‖T‖³ d]. *)
  Lemma square_defect_small (v : V) (hv : inner_norm ip v = 1) (d : R)
      (hd : a - inner_norm ip (T v) < d)
    : ip (T (T v) - scalar (a * a) v) (T (T v) - scalar (a * a) v) ≤ a * a * (2 * a * d).
  Proof.
    refine (Rle_trans _ _ _ (square_defect_le v hv) _).
    pose proof (op_norm_le Rabs (inner_norm ip) (inner_norm ip) T v) as b. rewrite hv in b.
    pose proof (inner_norm_nonneg ip (T v)) as b0.
    pose proof (op_norm_nonneg (inner_norm ip) (inner_norm ip) T) as ha.
    assert (hx : a - inner_norm ip (T v) ≤ d) by exact (Rlt_le_incl _ _ hd).
    assert (hy : a + inner_norm ip (T v) ≤ 2 * a) by (rewrite (Rmult_1_r a) in b; linarith).
    assert (h0 : 0 ≤ a - inner_norm ip (T v)) by (rewrite (Rmult_1_r a) in b; linarith).
    assert (h1 : 0 ≤ a + inner_norm ip (T v)) by linarith.
    pose proof (mult_le_both _ _ _ _ h0 h1 hx hy) as m.
    refine (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ ha ha) (Rle_rewrite_l _ (Rle_rewrite_r _ m))).
    - cring_paths.
    - cring_paths.
  Qed.

  (** The defect in norm, below [e / 2] once [1/(n+1)] is small. *)
  Lemma square_defect_norm_lt (ha : 0 < a) (v : V) (hv : inner_norm ip v = 1) (n : nat)
      (hd : a - inner_norm ip (T v) < / INR (S n)) (e : R) (he : 0 < e)
      (hn : / INR (S n) < e / 2 * (e / 2) / (a * a * (2 * a)))
    : inner_norm ip (T (T v) - scalar (a * a) v) < e / 2.
  Proof.
    pose proof (square_defect_small v hv _ hd) as d.
    assert (hp : 0 < a * a * (2 * a)) by positivity.
    pose proof (Rmult_lt_compat_l _ _ _ hp hn) as d'.
    assert (e1 : a * a * (2 * a) * (e / 2 * (e / 2) / (a * a * (2 * a))) = e / 2 * (e / 2)).
    { cfield_paths. split; positivity. }
    assert (e2 : a * a * (2 * a / INR (S n)) = a * a * (2 * a) * / INR (S n)) by cring_paths.
    rewrite e1 in d'. rewrite e2 in d.
    apply (lt_of_sqr_lt _ _ (Rhalf_pos e he)).
    rewrite (inner_norm_square ip). exact (Rle_lt_trans _ _ _ d d').
  Qed.

End Defect.
