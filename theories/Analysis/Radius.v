(** The radius of convergence of a power series [sum a n x^n]. If the
    terms [|a n| r^n] are bounded, the series converges absolutely for
    every [|x| < r] (Abel's lemma), by comparison with a geometric
    series of ratio [|x| / r]; if the series converges at [x], its
    terms tend to zero, so [|a n| |x|^n] is bounded. The radius is the
    least upper bound of the [r ≥ 0] with bounded terms, which exists
    when that set is bounded; the series converges absolutely strictly
    inside it, under [ExcludedMiddle], and diverges strictly outside.

    Original; Rocq Stdlib's PSeries_reg.v and Alembert.v gave the
    statement list only.

    Contents:
    1. Bounded terms; Abel's lemma
    2. Convergence bounds the terms
    3. The radius

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum
  Completeness.
From Quince.Analysis Require Import Sequences LimitAlgebra CauchyComplete Series GeometricSeries
  IntervalCover AbsoluteSeries.
Local Open Scope hierarchy_scope.

(** * 1. Bounded terms; Abel's lemma *)

Definition ps_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (r : R) : Type
  := merely {M : R & forall n, Rabs (a n) * pow r n ≤ M}.

Definition radius_set `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (r : R) : HProp
  := Build_HProp ((0 ≤ r) * ps_bounded a r)%type.

Lemma Rabs_ps_term `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (x : R) (n : nat)
  : Rabs (a n * pow x n) = Rabs (a n) * pow (Rabs x) n.
Proof. rewrite Rabs_mult, pow_abs. reflexivity. Qed.

Lemma abel_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (r x : R) (hb : ps_bounded a r) (hx : Rabs x < r)
  : Cauchy_crit (fun n => sum_f_R0 (fun i => Rabs (a i * pow x i)) n).
Proof.
  apply cauchy_merely. refine (Trunc_functor (-1) _ hb). intros [M hM].
  pose proof (Rle_lt_trans _ _ _ (Rabs_pos x) hx) as r0.
  set (q := Rabs x / r).
  assert (q0 : 0 ≤ q).
  { exact (Rmult_le_pos _ _ (Rabs_pos x) (Rlt_le_incl _ _ (Rinv_pos _ r0))). }
  assert (q1 : Rabs q < 1).
  { rewrite (Rabs_pos_eq q q0).
    refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rmult_lt_compat_r (/ r) _ _ (Rinv_pos _ r0) hx))).
    - reflexivity.
    - cfield_paths. exact (Rlt_neq _ r0). }
  refine (sum_cauchy_compare _ (fun n => M * pow q n) (fun n => _) _
            (infinite_sum_scal M _ _ (GP_infinite q q1))).
  rewrite Rabs_Rabsolu, Rabs_ps_term.
  assert (e : Rabs x = r * q) by (unfold q; cfield_paths; exact (Rlt_neq _ r0)).
  rewrite e, pow_mult_distrib.
  refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (pow_le q n q0) (hM n))). cring_paths.
Qed.

(** Abel's lemma. *)
Theorem abel_lemma `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (r x : R) (hb : ps_bounded a r) (hx : Rabs x < r)
  : {s : R & infinite_sum (fun i => Rabs (a i * pow x i)) s}.
Proof. exact (R_complete _ (abel_cauchy a r x hb hx)). Qed.

Corollary abel_cv `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (r x : R) (hb : ps_bounded a r) (hx : Rabs x < r)
  : {s : R & infinite_sum (fun i => a i * pow x i) s}.
Proof. exact (sum_cv_abs _ _ (abel_lemma a r x hb hx).2). Qed.

(** * 2. Convergence bounds the terms *)

Lemma ps_cv_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (x s : R) (h : infinite_sum (fun i => a i * pow x i) s)
  : ps_bounded a (Rabs x).
Proof.
  refine (Trunc_functor (-1) _ (Un_cv_bounded _ _ (infinite_sum_cv_0 _ _ h))).
  intros [M [_ hM]]. exists M. intro n. rewrite <- Rabs_ps_term. exact (hM n).
Qed.

Lemma radius_set_0 `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) : radius_set a 0.
Proof.
  refine (Rle_refl 0, tr (Rabs (a O); fun n => _)).
  destruct n as [| n].
  - right. rewrite pow_0. cring_paths.
  - rewrite pow_S. refine (Rle_rewrite_l _ (Rabs_pos (a O))). cring_paths.
Qed.

(** * 3. The radius *)

Definition is_radius `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (rho : R) : Type := is_lub (radius_set a) rho.

Definition radius_exists `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (hb : bound (radius_set a))
  : {rho : R & is_radius a rho}
  := completeness (radius_set a) hb (tr ((0 : R); radius_set_0 a)).

Example radius_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (rho : R) (h : is_radius a rho) : 0 ≤ rho
  := fst h 0 (radius_set_0 a).

Theorem radius_outside `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (rho : R) (h : is_radius a rho) (x : R)
  (hx : rho < Rabs x) (s : R) : infinite_sum (fun i => a i * pow x i) s -> Empty.
Proof.
  intro hs. exact (Rlt_not_le _ _ hx (fst h _ (Rabs_pos x, ps_cv_bounded a x s hs))).
Qed.

Theorem radius_inside `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (rho : R) (h : is_radius a rho) (x : R)
  (hx : Rabs x < rho) : {s : R & infinite_sum (fun i => Rabs (a i * pow x i)) s}.
Proof.
  apply R_complete, cauchy_merely.
  refine (Trunc_functor (-1) _ (lub_approx _ rho (rho - Rabs x) h (Rlt_minus_pos _ _ hx))).
  intros [r [[_ hb] hr]].
  refine (abel_cauchy a r x hb (Rlt_rewrite_l _ hr)). cring_paths.
Qed.
