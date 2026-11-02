(** The reciprocal of a measurable real function is measurable. The
    reals' inverse is total, with [/ 0 = 0], and is not continuous at
    [0], so [measurable_real_continuous] does not apply. Instead
    [/ y] is the limit of [y / (y² + 1/(k+1))] for every [y]: at
    [y = 0] every term is [0], and elsewhere the denominators tend to
    [y² ≠ 0] ([inv_approx_cv]). Each approximant is continuous, so
    measurable after [f], and MeasurableLimit's [measurable_real_lim]
    gives [x ↦ / f x] measurable ([measurable_real_inv]).

    Original.

    Contents:
    1. The approximants
    2. The reciprocal
    3. Examples

    Layer: Measure.
    Dependencies: MeasurableLimit, MeasurableReal, Borel, MeasurableMap,
    SigmaAlgebra; Analysis Sequences, Continuity, LimitAlgebra,
    LimitOrder, Reciprocal; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy Operations, Notations,
    OrderedSquares; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Sequences Continuity LimitAlgebra LimitOrder Reciprocal.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableLimit.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The approximants *)

(** [y / (y² + c)], continuous for [c > 0]. *)
Definition inv_approx (c y : R) : R := y * / (y * y + c).

Lemma continuity_inv_approx (c : R) (hc : 0 < c) (y : R) : continuity_pt (inv_approx c) y.
Proof.
  assert (hd : 0 < y * y + c) by (pose proof (Rle_0_sqr y); linarith).
  unfold inv_approx. refine (continuity_pt_mult idmap (fun u => / (u * u + c)) y (continuity_pt_id y) _).
  refine (continuity_pt_inv (fun u => u * u + c) y _ _).
  - intro e. cbv beta in e. rewrite e in hd. exact (Rlt_irrefl 0 hd).
  - exact (continuity_pt_plus _ _ y (continuity_pt_mult idmap idmap y (continuity_pt_id y)
                                       (continuity_pt_id y)) (continuity_pt_const c y)).
Qed.

Lemma inv_approx_cv `{ExcludedMiddle} (y : R)
  : Un_cv (fun k => inv_approx (/ INR (S k)) y) (/ y).
Proof.
  unfold inv_approx. destruct (dec (y = 0)) as [z | z].
  - rewrite z, Rinv_0. refine (Un_cv_ext (fun _ => 0) _ _ _ (Un_cv_const 0)). intro k. ring_paths.
  - assert (cd : Un_cv (fun k => y * y + / INR (S k)) (y * y)).
    { pose proof (CV_plus _ _ _ _ (Un_cv_const (y * y)) Un_cv_inv_INR) as c.
      rewrite Rplus_0_r in c. exact c. }
    assert (nz : y * y <> 0) by (intro e; exact (z (square_zero y e))).
    pose proof (continuity_seq (fun u => / u) _ _ (continuity_pt_inv idmap _ nz (continuity_pt_id _)) cd)
      as ci.
    pose proof (CV_mult _ _ _ _ (Un_cv_const y) ci) as cm. cbv beta in cm.
    assert (e : y * / (y * y) = / y).
    { assert (e1 : y * / (y * y) = (y / y) * (y * / (y * y))) by (rewrite (Rinv_l y z); ring_paths).
      assert (e2 : (y / y) * (y * / (y * y)) = / y * ((y * y) / (y * y))) by ring_paths.
      rewrite e1, e2, (Rinv_l _ nz). ring_paths. }
    rewrite e in cm. exact cm.
Qed.

(** * 2. The reciprocal *)

Section Reciprocal.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  Lemma measurable_real_inv (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => / f x).
  Proof.
    pose proof (_ : IsMeasurableMap f) as mf.
    refine (measurable_real_lim (fun k x => inv_approx (/ INR (S k)) (f x)) _ (fun x => / f x)
              (fun x => inv_approx_cv (f x))).
    intro k. refine (measurable_real_continuous f (inv_approx (/ INR (S k))) (IsContinuous0 := _)).
    apply iscontinuous_of_pt. exact (continuity_inv_approx _ (Rinv_pos _ (INR_S_pos k))).
  Qed.

End Reciprocal.

(** * 3. Examples *)

(** At [0] every approximant is [0]. *)
Example inv_approx_zero (c : R) : inv_approx c 0 = 0.
Proof. unfold inv_approx. ring_paths. Qed.
