(** The exponential series [sum x^k / k!]. For every [r > 0] the terms
    [r^k / k!] have ratios [r / (k + 1)] tending to zero, so they are
    summable by the ratio test and hence bounded; by Abel's lemma at the
    radius [|x| + 1] the series converges absolutely at every [x], and
    [exps x] is its sum. At zero only the constant term survives, so
    [exps 0 = 1].

    Original; Rocq Stdlib's Exp_prop.v gave the statement list only.

    Contents:
    1. The terms
    2. Bounded terms at every radius
    3. The sum

    Layer: Analysis.
    Dependencies: TaylorPoly, Radius, RatioTest, AbsoluteSeries; Reals
    Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Pow, Sum; Analysis
    Sequences, LimitAlgebra, LimitOrder, Series; Hierarchy Operations,
    Notations; HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Series AbsoluteSeries
  RatioTest Radius TaylorPoly.
Local Open Scope hierarchy_scope.

(** * 1. The terms *)

Definition exp_coef (k : nat) : R := / Rfact k.

Definition exp_term (x : R) (k : nat) : R := exp_coef k * pow x k.

Example exp_term_unfold (x : R) (k : nat) : exp_term x k = / Rfact k * pow x k := idpath.

Lemma exp_coef_pos (k : nat) : 0 < exp_coef k.
Proof. exact (Rinv_pos _ (Rfact_pos k)). Qed.

Lemma exp_term_S (x : R) (k : nat) : exp_term x (S k) = exp_term x k * (x / INR (S k)).
Proof.
  unfold exp_term, exp_coef. rewrite Rfact_S, pow_S.
  pose proof (Rfact_pos k) as p. pose proof (INR_S_pos k) as q.
  field_paths; repeat split; apply Rlt_Req_neq'; assumption.
Qed.

(** * 2. Bounded terms at every radius *)

Lemma exp_term_ratio (r : R) (r0 : 0 < r) (k : nat)
  : Rabs (exp_term r (S k)) / Rabs (exp_term r k) = r * / INR (S k).
Proof.
  pose proof (Rmult_lt_0_compat _ _ (exp_coef_pos k) (pow_lt r k r0)) as p.
  pose proof (INR_S_pos k) as q.
  pose proof (exp_coef_pos k) as c0. pose proof (pow_lt r k r0) as pk.
  rewrite exp_term_S, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ p)).
  rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rdiv_pos _ _ r0 q))).
  field_paths; repeat split; apply Rlt_Req_neq'; assumption.
Qed.

Lemma exp_bounded (r : R) (r0 : 0 < r) : ps_bounded exp_coef r.
Proof.
  assert (hnz : forall k, exp_term r k <> 0).
  { intro k. exact (Rlt_neq _ (Rmult_lt_0_compat _ _ (exp_coef_pos k) (pow_lt r k r0))). }
  destruct (ratio_test (exp_term r) hnz 0
              (transport (Un_cv _) (ltac:(ring_paths) : r * 0 = 0)
                 (Un_cv_ext _ _ _ (fun k => (exp_term_ratio r r0 k)^)
                    (CV_scal r _ _ Un_cv_inv_INR))) Rlt_0_1) as [s hs].
  refine (Trunc_functor (-1) _ (Un_cv_bounded _ _ (infinite_sum_cv_0 _ _ hs))).
  intros [M [_ hM]]. exists M. intro n.
  refine (Rle_rewrite_l _ (hM n)).
  unfold exp_term. rewrite Rabs_mult, (Rabs_pos_eq (pow r n) (pow_le r n (Rlt_le_incl _ _ r0))).
  reflexivity.
Qed.

(** * 3. The sum *)

Lemma exp_radius (x : R) : (0 < Rabs x + 1) * (Rabs x < Rabs x + 1).
Proof.
  pose proof (Rlt_plus_pos (Rabs x) 1 Rlt_0_1) as h.
  exact (Rle_lt_trans _ _ _ (Rabs_pos x) h, h).
Qed.

Definition exps_spec (x : R) : {s : R & infinite_sum (exp_term x) s}
  := abel_cv exp_coef (Rabs x + 1) x (exp_bounded _ (fst (exp_radius x))) (snd (exp_radius x)).

Definition exps (x : R) : R := (exps_spec x).1.

Definition exps_sum (x : R) : infinite_sum (exp_term x) (exps x) := (exps_spec x).2.

Definition exps_abs (x : R) : {s : R & infinite_sum (fun k => Rabs (exp_term x k)) s}
  := abel_lemma exp_coef (Rabs x + 1) x (exp_bounded _ (fst (exp_radius x)))
       (snd (exp_radius x)).

Lemma exp_partial_0 (n : nat) : sum_f_R0 (exp_term 0) n = 1.
Proof.
  induction n as [| n IH].
  - change (0 + exp_coef O * pow 0 O = 1). unfold exp_coef. rewrite Rfact_O, pow_0.
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  - change (sum_f_R0 (exp_term 0) n + exp_coef (S n) * pow 0 (S n) = 1).
    rewrite IH, pow_S. ring_paths.
Qed.

Theorem exps_0 : exps 0 = 1.
Proof.
  refine (infinite_sum_unique (exp_term 0) _ _ (exps_sum 0) _).
  exact (Un_cv_ext (fun _ => 1) _ 1 (fun n => (exp_partial_0 n)^) (Un_cv_const 1)).
Qed.
