(** The part of a closed ball on one side of a line: a closed convex set, which
    is how Goursat's theorem stays away from the exceptional point. Also the
    real arithmetic of three points: the parameter of a point on a line through
    two others, and the line [al x + ga y = 1] through two independent points.

    Original, written for Complex/CGoursatVertex.

    Contents:
    1. A ball on one side of a line
    2. Three points in the plane

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Complex ComplexModulus
  ComplexCauchy.
From Quince.Complex Require Import CSegment.
Local Open Scope hierarchy_scope.

(** * 1. A ball on one side of a line *)

Definition ball_side `{lem : ExcludedMiddle} `{ua : Univalence}
  (c0 p : C) (rho al ga ka : R) (z : C) : Type
  := prod (Cmod (z - c0) ≤ rho) (ka ≤ al * Re (z - p) + ga * Im (z - p)).

Example ball_side_center `{lem : ExcludedMiddle} `{ua : Univalence}
  (c0 : C) (rho : R) (h : 0 ≤ rho) : ball_side c0 c0 rho 0 0 0 c0.
Proof.
  split.
  - rewrite Cmod_sub_self. exact h.
  - apply Rle_of_eq. cring_paths.
Qed.

Lemma ball_side_convex `{lem : ExcludedMiddle} `{ua : Univalence}
  (c0 p : C) (rho al ga ka : R) (a b : C) (t : R)
  (ha : ball_side c0 p rho al ga ka a) (hb : ball_side c0 p rho al ga ka b)
  (t0 : 0 ≤ t) (t1 : t ≤ 1) : ball_side c0 p rho al ga ka (Csegment a b t).
Proof.
  destruct ha as [ha1 ha2]. destruct hb as [hb1 hb2].
  refine (Csegment_mod_le _ _ _ _ _ t0 t1 ha1 hb1, _).
  pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - t) ha2) as A.
  pose proof (Rmult_le_compat_l _ _ _ t0 hb2) as B.
  assert (e : al * Re (Csegment a b t - p) + ga * Im (Csegment a b t - p)
              = (1 - t) * (al * Re (a - p) + ga * Im (a - p))
                + t * (al * Re (b - p) + ga * Im (b - p))).
  { cbn. cring_paths. }
  assert (e1 : ka = (1 - t) * ka + t * ka) by cring_paths.
  rewrite e. rewrite e1. linarith.
Qed.

Lemma ball_side_closed `{lem : ExcludedMiddle} `{ua : Univalence}
  (c0 p : C) (rho al ga ka : R) (u : nat -> C) (l : C)
  (hu : forall n, ball_side c0 p rho al ga ka (u n)) (hl : C_cv u l)
  : ball_side c0 p rho al ga ka l.
Proof.
  split.
  - apply Rle_of_lt_plus. intros eps heps.
    refine (Trunc_rec _ (hl eps heps)). intros [N HN].
    pose proof (HN N (leq_refl N)) as A. pose proof (fst (hu N)) as B.
    assert (e : l - c0 = - (u N - l) + (u N - c0)) by cring_paths.
    rewrite e. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _).
    rewrite Cmod_neg. linarith.
  - pose proof (CV_plus _ _ _ _
                  (CV_scal al _ _ (CV_minus _ _ _ _ (C_cv_Re u l hl) (Un_cv_const (Re p))))
                  (CV_scal ga _ _ (CV_minus _ _ _ _ (C_cv_Im u l hl) (Un_cv_const (Im p))))) as L.
    exact (Un_cv_le _ _ _ _ (Un_cv_const ka) L (fun n => snd (hu n))).
Qed.

(** * 2. Three points in the plane *)

Lemma collinear_param `{lem : ExcludedMiddle} `{ua : Univalence}
  (bx by_ cx cy n : R) (pn : 0 < n) (en : n = bx * bx + by_ * by_)
  (cross : bx * cy - by_ * cx = 0)
  : prod ((bx * cx + by_ * cy) / n * bx = cx) ((bx * cx + by_ * cy) / n * by_ = cy).
Proof.
  assert (e1 : (bx * cx + by_ * cy) * bx = cx * n).
  { transitivity (cx * (bx * bx + by_ * by_) + by_ * (bx * cy - by_ * cx)); [cring_paths |].
    rewrite cross, en. cring_paths. }
  assert (e2 : (bx * cx + by_ * cy) * by_ = cy * n).
  { transitivity (cy * (bx * bx + by_ * by_) - bx * (bx * cy - by_ * cx)); [cring_paths |].
    rewrite cross, en. cring_paths. }
  split.
  - transitivity ((bx * cx + by_ * cy) * bx / n); [cring_paths | rewrite e1; cfield_lra].
  - transitivity ((bx * cx + by_ * cy) * by_ / n); [cring_paths | rewrite e2; cfield_lra].
Qed.

(** The line [al x + ga y = 1] through two independent points. *)
Lemma line_coeffs `{lem : ExcludedMiddle} `{ua : Univalence}
  (bx by_ cx cy k : R) (ek : k = bx * cy - by_ * cx) (nk : k <> 0)
  : prod ((cy - by_) / k * bx + (bx - cx) / k * by_ = 1)
      ((cy - by_) / k * cx + (bx - cx) / k * cy = 1).
Proof.
  split.
  - transitivity ((bx * cy - by_ * cx) * / k); [cring_paths |].
    rewrite <- ek. exact (Rinv_l k nk).
  - transitivity ((bx * cy - by_ * cx) * / k); [cring_paths |].
    rewrite <- ek. exact (Rinv_l k nk).
Qed.
