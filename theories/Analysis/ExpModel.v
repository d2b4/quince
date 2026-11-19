(** The exponential series is a model of the four laws of
    Analysis/Exp, which defines [exp] as [exps].
    [exps (x + y) = exps x * exps y]: by Mertens' theorem the Cauchy
    product of the two absolutely convergent series sums to the product, and by ExpBinomial.v its terms are those of the series
    at [x + y]. [exps x] is a square, so non-negative. [1 + x ≤ exps x]:
    for [x ≥ -1] the partial sums of odd length are sums of pairs
    [x^(2j) / (2j)! (1 + x / (2j + 1))], each non-negative and the first
    equal to [1 + x]; for [x < -1], [1 + x] is negative. The record
    [ExpModel] lists the axioms field by field; [exp_series_model]
    inhabits it. No excluded middle is used.

    Original; Rocq Stdlib's Exp_prop.v gave the statement list only.
    Since 2026-10-21 Analysis/Exp defines [exp] as this model's
    [em_exp], so its laws are no longer axioms.

    Contents:
    1. The functional equation
    2. Non-negativity
    3. The inequality [1 + x ≤ exps x]
    4. The model

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Sum.
From Quince.Analysis Require Import Sequences LimitOrder Series TaylorPoly RatioTest
  CauchyProduct ExpSeries ExpBinomial.
Local Open Scope hierarchy_scope.

(** * 1. The functional equation *)

Theorem exps_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : exps (x + y) = exps x * exps y.
Proof.
  destruct (exps_abs x) as [A' ha].
  pose proof (cauchy_product _ _ A' _ _ ha (exps_sum x) (exps_sum y)) as h.
  refine (infinite_sum_unique (exp_term (x + y)) _ _ (exps_sum (x + y)) _).
  exact (Un_cv_ext _ _ _ (fun n => sum_eq _ _ n (fun k _ => exp_cauchy_coef x y k)) h).
Qed.

(** * 2. Non-negativity *)

Lemma exps_square `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : exps x = exps (x / 2) * exps (x / 2).
Proof.
  refine (ap exps _ @ exps_plus _ _). cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

Lemma exps_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ exps x.
Proof. rewrite exps_square. exact (Rle_0_sqr _). Qed.

(** * 3. The inequality [1 + x ≤ exps x] *)

Definition exp_pair `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (j : nat) : R := exp_term x (j + j) + exp_term x (S (j + j)).

Lemma exp_partial_pairs `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (m : nat)
  : sum_f_R0 (exp_term x) (S (m + m)) = sum_f_R0 (exp_pair x) m.
Proof.
  induction m as [| m IH].
  - unfold exp_pair. change (0 + exp_term x O + exp_term x 1%nat
                             = 0 + (exp_term x O + exp_term x 1%nat)). cring_paths.
  - change (sum_f_R0 (exp_term x) (m + S m) + exp_term x (S (m + S m))
            + exp_term x (S (S (m + S m)))
            = sum_f_R0 (exp_pair x) m + exp_pair x (S m)).
    unfold exp_pair at 2. change (S m + S m)%nat with (S (m + S m)).
    rewrite nat_add_succ_r, <- IH. cring_paths.
Qed.

Lemma exp_pair_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : exp_pair x O = 1 + x.
Proof.
  unfold exp_pair, exp_term, exp_coef. change (O + O)%nat with O.
  rewrite Rfact_S, Rfact_O, pow_S, pow_0. change (INR 1%nat) with (1 + 0 : R).
  rewrite (Rplus_0_r 1). cfield_paths.
Qed.

Lemma exp_pair_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : neg 1 ≤ x) (j : nat) : 0 ≤ exp_pair x j.
Proof.
  unfold exp_pair. rewrite exp_term_S.
  set (t := exp_term x (j + j)). set (N := INR (S (j + j))).
  assert (t0 : 0 ≤ t).
  { unfold t, exp_term. rewrite pow_plus.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_coef_pos _)) (Rle_0_sqr _)). }
  pose proof (INR_S_pos (j + j)) as N0.
  assert (N1 : 1 ≤ N).
  { unfold N. change (INR (S (j + j))) with (1 + INR (j + j)).
    exact (Rle_plus_nonneg _ _ (INR_nonneg _)). }
  assert (e : t + t * (x / N) = t * ((N + x) / N)).
  { cfield_paths. exact (Rlt_neq _ N0). }
  rewrite e. refine (Rmult_le_pos _ _ t0 (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ N0)))).
  refine (Rle_rewrite_l (Rplus_opp_r 1) (Rplus_le_compat _ _ _ _ N1 hx)).
Qed.

Theorem exps_ineq1_le `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 1 + x ≤ exps x.
Proof.
  destruct (Rle_lt_dec (neg 1) x) as [hx | hx].
  - refine (Un_cv_ge_const _ _ _ (Un_cv_subseq _ _ (fun m => S (m + m))
              (fun m => leq_succ_r (leq_add_r m m)) (exps_sum x)) (fun m => _)).
    rewrite exp_partial_pairs, <- exp_pair_0.
    exact (sum_term_le _ (exp_pair_nonneg x hx) m O (leq_zero_l m)).
  - refine (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ _ (exps_nonneg x))).
    exact (Rlt_rewrite_r (Rplus_opp_r 1) (Rplus_lt_compat_l 1 _ _ hx)).
Qed.

(** * 4. The model *)

Record ExpModel := Build_ExpModel {
  em_exp : R -> R ;
  em_exp_0 : em_exp 0 = 1 ;
  em_exp_plus : forall x y : R, em_exp (x + y) = em_exp x * em_exp y ;
  em_exp_ineq1_le : forall x : R, 1 + x ≤ em_exp x }.

Definition exp_series_model `{lem : ExcludedMiddle} `{ua : Univalence} : ExpModel
  := Build_ExpModel exps exps_0 exps_plus exps_ineq1_le.

Example exp_series_model_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  : em_exp exp_series_model = exps := idpath.
