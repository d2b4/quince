(** The error of the first-order increment of the iterated logarithm.
    While the levels [ln∘ʳ x], [r ≤ M], are at least [1], the increment
    [ln∘ᵏ(x+1) - ln∘ᵏ(x)] differs from [1/∏_{r<k} ln∘ʳ x] by at most
    [cₖ / x²] ([iter_ln_step_abs]), with [cₖ] Analysis IteratedLogStep's
    [step_const]: it lies between IteratedLogStep's upper bound
    [1/∏_{r<k} ln∘ʳ x] and IteratedLog's lower bound
    [1/∏_{r<k} ln∘ʳ(x+1)], and those differ by at most [cₖ / x²]
    ([iter_ln_step_error]), by [iter_ln_prod_step].

    This is the discrete form of [(ln∘ᵏ)'(x) = 1/∏_{r<k} ln∘ʳ x] that
    the proof of Theorem 13 of Soudry et al. uses for the error of
    eq. 82, [‖q(t+1) - q(t) - q̇(t)‖ ≤ C_q t⁻²], for the terms
    [ŵ_m log∘ᵐ t] of [q].

    Original, for Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
    implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, the proof of Lemma 14, eqs. 79-83
    (C.3, p. 31).

    Contents:
    1. The error of the first-order increment

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders DecField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import IteratedLog IteratedLogStep.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The error of the first-order increment *)

(** [1/∏_{r<k} ln∘ʳ x - (ln∘ᵏ(x+1) - ln∘ᵏ(x)) ≤ cₖ / x²]: the increment
    is at least [1/∏_{r<k} ln∘ʳ(x+1)], and the two reciprocals differ by
    [(Q - P)/(P Q) ≤ cₖ/(x Q)], with [Q ≥ x]. *)
Lemma iter_ln_step_error (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k : nat) (hk : (k <= S M)%nat)
  : / iter_ln_prod k x - (iter_ln k (x + 1) - iter_ln k x) ≤ step_const k / (x * x).
Proof.
  pose proof (iter_ln_step_lower M x hx k hk) as l.
  pose proof (hx 0%nat (leq_zero_l _)) as x1. change (1 ≤ x) in x1.
  assert (x0 : 0 < x) by linarith.
  destruct k as [|k].
  - change (/ 1 - ((x + 1) - x) ≤ 0 / (x * x)). rewrite decfield_inv_one.
    apply Rle_of_eq. cring_paths.
  - assert (hk' : (k <= M)%nat) by exact (leq_pred' hk).
    pose proof (iter_ln_prod_step M x hx (S k) hk) as d.
    pose proof (iter_ln_prod_ge_1 (S k) x (fun r hr => hx r (leq_trans (leq_pred' hr) hk'))) as P1.
    assert (y1 : forall r, (r <= k)%nat -> 1 ≤ iter_ln r (x + 1)).
    { intros r hr. pose proof (hx r (leq_trans hr hk')).
      pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) r (leq_trans hr hk')). linarith. }
    pose proof (iter_ln_prod_ge_x k (x + 1) y1) as Qx.
    pose proof (step_const_nonneg (S k)) as c0.
    set (P := iter_ln_prod (S k) x) in *. set (Q := iter_ln_prod (S k) (x + 1)) in *.
    set (c := step_const (S k)) in *.
    set (D := iter_ln (S k) (x + 1) - iter_ln (S k) x) in *.
    assert (P0 : 0 < P) by linarith. assert (Q0 : 0 < Q) by linarith.
    assert (s1 : (Q - P) * / (P * Q) ≤ (c * P / x) * / (P * Q))
      by (apply Rmult_le_compat_r;
          [exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ P0 Q0))) | exact d]).
    assert (e1 : / P - / Q = (Q - P) * / (P * Q))
      by (cfield_paths; split; [exact (Rlt_neq _ P0) | exact (Rlt_neq _ Q0)]).
    assert (e2 : (c * P / x) * / (P * Q) = c * / (x * Q))
      by (cfield_paths; repeat split; apply Rlt_neq; assumption).
    assert (s2 : / (x * Q) ≤ / (x * x))
      by (apply Rinv_le_contravar; [exact (Rmult_lt_0_compat _ _ x0 x0) |
          apply Rmult_le_compat_l; linarith]).
    assert (s3 : c * / (x * Q) ≤ c * / (x * x)) by (apply Rmult_le_compat_l; [exact c0 | exact s2]).
    change (/ P - D ≤ c * / (x * x)). linarith.
Qed.

(** [|ln∘ᵏ(x+1) - ln∘ᵏ(x) - 1/∏_{r<k} ln∘ʳ x| ≤ cₖ / x²] for
    [k ≤ M + 1], when the levels [r ≤ M] at [x] are at least [1]. *)
Theorem iter_ln_step_abs (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k : nat) (hk : (k <= S M)%nat)
  : Rabs ((iter_ln k (x + 1) - iter_ln k x) - / iter_ln_prod k x) ≤ step_const k / (x * x).
Proof.
  pose proof (iter_ln_step_upper M x hx k hk) as u.
  pose proof (iter_ln_step_error M x hx k hk) as e.
  pose proof (hx 0%nat (leq_zero_l _)) as x1. change (1 ≤ x) in x1.
  assert (x0 : 0 < x) by linarith.
  assert (n : 0 ≤ step_const k / (x * x))
    by (apply Rmult_le_pos; [exact (step_const_nonneg k) |
        exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ x0 x0)))]).
  apply Rabs_le; linarith.
Qed.

End Classical.
