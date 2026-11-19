(** The tails of the Gaussian. From [1 + y² ≤ exp (y²)],
    [exp (- y²) (1 + y²) ≤ 1], so [|y| exp (- y²) ≤ 1 / |y|]: both
    [exp (- y²)] and [y exp (- y²)] vanish at infinity, with the
    explicit threshold [max 1 (2 / eps)].

    Original.

    Contents:
    1. The bound
    2. Vanishing at infinity

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax
  Archimedean.
From Quince.Analysis Require Import Exp IntermediateValue GaussianDerivative ImproperSubstitution.
Local Open Scope hierarchy_scope.

(** * 1. The bound *)

Lemma gauss_pos `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : 0 < gauss y.
Proof. exact (exp_pos _). Qed.

Lemma gauss_mul_le `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : gauss y * (1 + y * y) ≤ 1.
Proof.
  pose proof (Rlt_le_incl _ _ (gauss_pos y)) as g0.
  refine (Rle_trans _ (gauss y * exp (y * y)) _ (Rmult_le_compat_l _ _ _ g0 (exp_ineq1_le _)) _).
  right. unfold gauss. refine ((exp_plus _ _)^ @ ap exp _ @ exp_0). cring_paths.
Qed.

Lemma abs_gauss_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (hy : 0 < Rabs y) : Rabs y * gauss y ≤ / Rabs y.
Proof.
  pose proof (Rlt_le_incl _ _ (gauss_pos y)) as g0.
  assert (sq : Rabs y * Rabs y = y * y).
  { exact ((Rabs_mult y y)^ @ Rabs_pos_eq _ (Rle_0_sqr y)). }
  assert (h : Rabs y * gauss y * Rabs y ≤ 1).
  { refine (Rle_trans _ _ _ _ (gauss_mul_le y)).
    refine (Rle_rewrite_l (x := gauss y * (Rabs y * Rabs y)) _ _); [cring_paths |].
    rewrite sq. refine (Rmult_le_compat_l _ _ _ g0 _).
    exact (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg _ _ (Rlt_le_incl _ _ Rlt_0_1))). }
  refine (Rle_rewrite_l (x := Rabs y * gauss y * Rabs y * / Rabs y) _
            (Rle_rewrite_r (Rmult_1_l _)
               (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hy)) h))).
  cfield_paths. exact (Rlt_neq _ hy).
Qed.

Lemma abs_gauss_tail `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps y : R) (he : 0 < eps) (hy : Rmax 1 (2 / eps) ≤ Rabs y)
  : Rabs y * gauss y < eps.
Proof.
  pose proof (Rdiv_pos _ _ Rlt_0_2 he) as k0.
  pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (Rle_trans _ _ _ (Rmax_l _ _) hy)) as y0.
  refine (Rle_lt_trans _ _ _ (abs_gauss_bound y y0) _).
  refine (Rle_lt_trans _ _ _ (Rinv_le_contravar _ _ k0 (Rle_trans _ _ _ (Rmax_r _ _) hy)) _).
  refine (Rlt_rewrite_l (x := eps / 2) _ (Rhalf_lt_self _ he)).
  pose proof Rlt_0_2 as p2. cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.

(** * 2. Vanishing at infinity *)

Theorem id_gauss_vanishes `{lem : ExcludedMiddle} `{ua : Univalence}
  : vanishes (fun y => y * gauss y).
Proof.
  intros eps he. apply tr. exists (Rmax 1 (2 / eps)). intros y hy.
  rewrite Rabs_mult, (Rabs_pos_eq (gauss y) (Rlt_le_incl _ _ (gauss_pos y))).
  exact (abs_gauss_tail eps y he hy).
Qed.

Theorem gauss_vanishes `{lem : ExcludedMiddle} `{ua : Univalence} : vanishes gauss.
Proof.
  intros eps he. apply tr. exists (Rmax 1 (2 / eps)). intros y hy.
  pose proof (Rlt_le_incl _ _ (gauss_pos y)) as g0.
  rewrite (Rabs_pos_eq _ g0).
  refine (Rle_lt_trans _ _ _ _ (abs_gauss_tail eps y he hy)).
  refine (Rle_rewrite_l (Rmult_1_l _) (Rmult_le_compat_r _ _ _ g0 _)).
  exact (Rle_trans _ _ _ (Rmax_l _ _) hy).
Qed.

Example gauss_0 `{lem : ExcludedMiddle} `{ua : Univalence} : gauss 0 = 1.
Proof. unfold gauss. refine (ap exp _ @ exp_0). cring_paths. Qed.
