(** The pieces of a power series [sum a k x^k] needed for its
    continuity and derivative. Its partial sums are polynomials; the
    [S n]-th has derivative the [n]-th partial sum of the derived
    series, whose coefficients are [(k + 1) a (k + 1)]. The series
    [sum (k + 1) q^k] converges for [0 < q < 1], by the ratio test, so
    when [|a k| r^k] is bounded by [M], the derived series is bounded
    termwise on [|y| ≤ rho < r] by a convergent series.

    Original; Rocq Stdlib's PSeries_reg.v gave the statement list only.

    Contents:
    1. Partial sums and their derivatives
    2. The series of [(k + 1) q^k]
    3. Termwise bounds

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist Pow
  Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series FunctionLimits
  Derivatives ChainRule AbsoluteSeries RatioTest.
Local Open Scope hierarchy_scope.

(** * 1. Partial sums and their derivatives *)

Definition ps_partial (a : nat -> R) (n : nat) (x : R) : R := sum_f_R0 (fun k => a k * pow x k) n.

(** The coefficients of the derived series. *)
Definition ps_deriv (a : nat -> R) (k : nat) : R := INR (S k) * a (S k).

Example ps_deriv_0 (a : nat -> R) : ps_deriv a O = INR 1%nat * a 1%nat := idpath.

Definition dpow (k : nat) (x : R) : R
  := match k with O => 0 | S j => INR (S j) * pow x j end.

Lemma derivable_pt_lim_pow_any `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (x : R) : derivable_pt_lim (fun y => pow y k) x (dpow k x).
Proof.
  destruct k as [| j].
  - exact (derivable_pt_lim_ext (fun _ => 1) _ x 0 (fun y => (pow_0 y)^)
             (derivable_pt_lim_const 1 x)).
  - exact (derivable_pt_lim_pow x j).
Qed.

Lemma derivable_pt_lim_ps_partial_dpow `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (n : nat) (x : R)
  : derivable_pt_lim (ps_partial a n) x (sum_f_R0 (fun k => a k * dpow k x) n).
Proof.
  induction n as [| n IH].
  - exact (derivable_pt_lim_plus _ _ x 0 _ (derivable_pt_lim_const 0 x)
             (derivable_pt_lim_scal (a O) _ x _ (derivable_pt_lim_pow_any O x))).
  - exact (derivable_pt_lim_plus _ _ x _ _ IH
             (derivable_pt_lim_scal (a (S n)) _ x _ (derivable_pt_lim_pow_any (S n) x))).
Qed.

Theorem derivable_pt_lim_ps_partial `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (n : nat) (x : R)
  : derivable_pt_lim (ps_partial a (S n)) x (ps_partial (ps_deriv a) n x).
Proof.
  refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_ps_partial_dpow a (S n) x)).
  refine (decomp_sum _ (S n) (leq_succ (leq_zero_l n)) @ _).
  refine (ap (fun w => w + _) (_ : a O * dpow O x = 0) @ Rplus_0_l _ @ _).
  - change (a O * 0 = 0). cring_paths.
  - apply sum_eq. intros i _. unfold ps_deriv, dpow. cring_paths.
Qed.

(** * 2. The series of [(k + 1) q^k] *)

Lemma ratio_n_geometric `{lem : ExcludedMiddle} `{ua : Univalence} (q : R) (q0 : 0 < q) (n : nat)
  : Rabs (INR (S (S n)) * pow q (S n)) / Rabs (INR (S n) * pow q n) = q * (1 + / INR (S n)).
Proof.
  pose proof (INR_S_pos n) as p1. pose proof (pow_lt q n q0) as pq.
  rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (INR_S_pos (S n))
                                              (pow_lt q (S n) q0)))).
  rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ p1 pq))).
  change (INR (S (S n))) with (1 + INR (S n)). rewrite pow_S.
  cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.

Theorem sum_n_geometric `{lem : ExcludedMiddle} `{ua : Univalence} (q : R) (q0 : 0 < q) (q1 : q < 1)
  : {s : R & infinite_sum (fun k => INR (S k) * pow q k) s}.
Proof.
  refine (ratio_test _ (fun n e => _) q _ q1).
  - pose proof (Rmult_lt_0_compat _ _ (INR_S_pos n) (pow_lt q n q0)) as p.
    exact (Rlt_neq _ p e).
  - refine (transport (Un_cv _) (_ : q * (1 + 0) = q)
              (Un_cv_ext _ _ _ (fun n => (ratio_n_geometric q q0 n)^)
                 (CV_scal q _ _ (CV_plus _ _ _ _ (Un_cv_const 1) Un_cv_inv_INR)))).
    cring_paths.
Qed.

(** * 3. Termwise bounds *)

Lemma pow_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (r0 : 0 < r) (k : nat) : pow (/ r) k = / pow r k.
Proof.
  induction k as [| k IH].
  - rewrite !pow_0. cfield_paths.
  - rewrite !pow_S, IH. pose proof (pow_lt r k r0) as pk.
    cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.

Lemma coef_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (r M : R) (r0 : 0 < r) (hM : forall n, Rabs (a n) * pow r n ≤ M)
  (k : nat) : Rabs (a k) ≤ M / pow r k.
Proof.
  pose proof (pow_lt r k r0) as pk. apply (Rmult_le_reg_r _ _ _ pk).
  refine (Rle_rewrite_r _ (hM k)). cfield_paths. exact (Rlt_neq _ pk).
Qed.

Lemma term_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (rho y : R) (hy : Rabs y ≤ rho) (k : nat)
  : Rabs (a k * pow y k) ≤ Rabs (a k) * pow rho k.
Proof.
  rewrite Rabs_mult, pow_abs.
  exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (pow_incr _ _ k (Rabs_pos y) hy)).
Qed.

Lemma deriv_term_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (r M rho y : R) (r0 : 0 < r)
  (hM : forall n, Rabs (a n) * pow r n ≤ M) (hy : Rabs y ≤ rho) (k : nat)
  : Rabs (ps_deriv a k * pow y k) ≤ M / r * (INR (S k) * pow (rho / r) k).
Proof.
  pose proof (pow_lt r k r0) as pk. pose proof (INR_S_pos k) as p1.
  refine (Rle_trans _ _ _ (term_bound (ps_deriv a) rho y hy k) _).
  unfold ps_deriv. rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ p1)).
  pose proof (Rle_trans _ _ _ (Rabs_pos y) hy) as rho0.
  refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (pow_le rho k rho0)
            (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p1) (coef_bound a r M r0 hM (S k)))) _).
  right. rewrite pow_mult_distrib, pow_inv, pow_S by exact r0.
  cfield_paths; repeat split; apply Rlt_neq; assumption.
Qed.
