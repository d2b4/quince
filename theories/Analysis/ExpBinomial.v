(** The binomial identity for the exponential series: the [n]-th
    coefficient of the Cauchy product of [sum x^k / k!] and
    [sum y^k / k!] is [(x + y)^n / n!]. Writing [c n] for it,
    [(n + 1) c (n + 1) = (x + y) c n]: split [n + 1] as [k + (n + 1 - k)]
    in each term; the parts with [k] are [x] times the terms of [c n]
    shifted by one, the parts with [n + 1 - k] are [y] times them.

    Original; the identity is the binomial theorem divided by [n!],
    proved here without binomial coefficients.

    Contents:
    1. The embedding of the naturals adds
    2. The recursion
    3. The identity

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Sum.
From Quince.Analysis Require Import TaylorPoly CauchyProduct ExpSeries.
Local Open Scope hierarchy_scope.

(** * 1. The embedding of the naturals adds *)

Lemma INR_split `{ua : Univalence} (n k : nat) (p : (k <= n)%nat) : INR n = INR k + INR (n - k).
Proof. rewrite <- INR_add. exact (ap INR (nat_add_sub_r_cancel p))^. Qed.

(** * 2. The recursion *)

Section Binomial.

  Definition exp_cc `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) (n : nat) : R := cauchy_coef (exp_term x) (exp_term y) n.

  Lemma exp_cc_part_x `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (n : nat)
    : sum_f_R0 (fun k => INR k * (exp_term x k * exp_term y (S n - k)%nat)) (S n)
      = x * (exp_cc x y) n.
  Proof.
    refine (decomp_sum _ (S n) (leq_succ (leq_zero_l n)) @ _).
    change (nat_pred (S n)) with n. change (INR O) with (0 : R).
    refine (ap (fun w => w + _) (_ : 0 * (exp_term x O * exp_term y (S n - O)%nat) = 0)
            @ Rplus_0_l _ @ _); [cring_paths |].
    unfold exp_cc, cauchy_coef. rewrite <- sum_f_R0_scal.
    apply sum_eq. intros j _. change (S n - S j)%nat with (n - j)%nat.
    rewrite exp_term_S. pose proof (INR_S_pos j) as q.
    cfield_paths. exact (Rlt_neq _ q).
  Qed.

  Lemma exp_cc_part_y `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (n : nat)
    : sum_f_R0 (fun k => INR (S n - k)%nat * (exp_term x k * exp_term y (S n - k)%nat)) (S n)
      = y * (exp_cc x y) n.
  Proof.
    change (sum_f_R0 (fun k => INR (S n - k)%nat * (exp_term x k * exp_term y (S n - k)%nat)) n
            + INR (S n - S n)%nat * (exp_term x (S n) * exp_term y (S n - S n)%nat)
            = y * (exp_cc x y) n).
    rewrite nat_sub_cancel. change (INR O) with (0 : R).
    refine (ap (fun w => _ + w) (_ : 0 * (exp_term x (S n) * exp_term y O) = 0)
            @ Rplus_0_r _ @ _); [cring_paths |].
    unfold exp_cc, cauchy_coef. rewrite <- sum_f_R0_scal.
    apply sum_eq. intros k p. rewrite (nat_sub_succ_l n k p).
    rewrite exp_term_S. pose proof (INR_S_pos (n - k)%nat) as q.
    cfield_paths. exact (Rlt_neq _ q).
  Qed.

  Lemma exp_cc_rec `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) (n : nat) : INR (S n) * (exp_cc x y) (S n) = (x + y) * (exp_cc x y) n.
  Proof.
    unfold exp_cc at 1, cauchy_coef. rewrite <- sum_f_R0_scal.
    assert (e : forall k, (k <= S n)%nat
                  -> INR (S n) * (exp_term x k * exp_term y (S n - k)%nat)
                     = INR k * (exp_term x k * exp_term y (S n - k)%nat)
                       + INR (S n - k)%nat * (exp_term x k * exp_term y (S n - k)%nat)).
    { intros k p.
      refine (ap (fun w => w * (exp_term x k * exp_term y (S n - k)%nat)) (INR_split (S n) k p)
              @ _). cring_paths. }
    rewrite (sum_eq _ _ (S n) e), plus_sum, (exp_cc_part_x x y), (exp_cc_part_y x y). cring_paths.
  Qed.

  (** * 3. The identity *)

  Theorem exp_cauchy_coef `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) (n : nat) : exp_cc x y n = exp_term (x + y) n.
  Proof.
    induction n as [| n IH].
    - change (0 + exp_term x O * exp_term y O = exp_term (x + y) O).
      unfold exp_term, exp_coef. rewrite !Rfact_O, !pow_0.
      cfield_paths.
    - pose proof (INR_S_pos n) as q.
      pose proof (exp_cc_rec x y n) as e. rewrite IH in e.
      rewrite exp_term_S.
      refine (_ @ ap (fun w => w / INR (S n)) e @ _); cfield_paths; exact (Rlt_neq _ q).
  Qed.

End Binomial.

Example exp_cc_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) : exp_cc x y O = 0 + exp_term x O * exp_term y O := idpath.
