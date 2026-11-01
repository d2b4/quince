(** The increments of the iterated logarithm, from above. While the
    levels [ln∘ʳ x], [r ≤ M], are at least [1]: the increment
    [ln∘ᵏ(x+1) - ln∘ᵏ(x)] is at most [1/∏_{r<k} ln∘ʳ x]
    ([iter_ln_step_upper]), from [ln b - ln a ≤ (b - a)/a]
    ([ln_sub_upper]); the product [∏_{r<k} ln∘ʳ] grows by at most
    [cₖ ∏_{r<k} ln∘ʳ x / x] from [x] to [x + 1] ([iter_ln_prod_step],
    with [c₀ = 0], [cₖ₊₁ = 2cₖ + 1], [step_const]); and so the increment
    differs from [1/∏_{r<k} ln∘ʳ x] by at most [cₖ / x²]
    ([iter_ln_step_abs]), between this upper bound and
    IteratedLog's lower bound [1/∏_{r<k} ln∘ʳ(x+1)]. For [k ≥ 2] the
    increment is at most [1/(x ln x)] ([iter_ln_step_le_ln]).

    These are the discrete forms of [(ln∘ᵏ)'(x) = 1/∏_{r<k} ln∘ʳ x]
    that the proof of Theorem 13 of Soudry et al. uses: the error of
    eq. 82, [‖q(t+1) - q(t) - q̇(t)‖ ≤ C_q t⁻²], for the terms
    [ŵ_m log∘ᵐ t] of [q], and the bound [‖τ(t+1) - τ(t)‖ ≤
    C_τ/(t log t)] before eq. 69, for the terms [m ≥ 2] of [τ].

    Original, for Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
    implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.2 (p. 28) and the proof of
    Lemma 14, eqs. 79-83 (C.3, p. 31).

    Contents:
    1. Products of the levels
    2. The increment from above
    3. The growth of the product
    4. The error of the first-order increment

    Layer: Analysis.
    Dependencies: Analysis Ln, IteratedLog; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, Archimedean;
    Hierarchy Operations, Notations, Orders, DecField; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders DecField.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln IteratedLog.

Local Open Scope hierarchy_scope.

(** * 1. Products of the levels *)

(** While the levels at [x] are at least [1], so are those at [x + 1]. *)
Local Lemma levels_succ (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (r : nat) (hr : (r <= M)%nat)
  : 1 ≤ iter_ln r (x + 1).
Proof.
  pose proof (hx r hr). pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) r hr). linarith.
Qed.

(** [x ≤ ∏_{r≤k} ln∘ʳ x] when the levels [r ≤ k] are at least [1]. *)
Lemma iter_ln_prod_ge_x (k : nat) (x : R) (hx : forall r, (r <= k)%nat -> 1 ≤ iter_ln r x)
  : x ≤ iter_ln_prod (S k) x.
Proof.
  induction k as [|k IH].
  - change (x ≤ 1 * x). apply Rle_of_eq. ring_paths.
  - change (x ≤ iter_ln_prod (S k) x * iter_ln (S k) x).
    assert (a : x ≤ iter_ln_prod (S k) x)
      by (apply IH; intros r hr; apply hx; exact (leq_succ_r hr)).
    pose proof (hx (S k) (leq_refl _)) as b. pose proof (hx 0%nat (leq_zero_l _)) as x1.
    change (1 ≤ x) in x1.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ iter_ln_prod (S k) x) b) as m.
    rewrite Rmult_1_r in m. linarith.
Qed.

(** [∏_{r<k} ln∘ʳ x ≤ ∏_{r<k+i} ln∘ʳ x] when the levels below [k + i]
    are at least [1]. *)
Lemma iter_ln_prod_le (k i : nat) (x : R) (hx : forall r, (r < k + i)%nat -> 1 ≤ iter_ln r x)
  : iter_ln_prod k x ≤ iter_ln_prod (k + i) x.
Proof.
  induction i as [|i IH].
  - rewrite nat_add_zero_r. exact (Rle_refl _).
  - rewrite nat_add_succ_r in *.
    change (iter_ln_prod k x ≤ iter_ln_prod (k + i) x * iter_ln (k + i) x).
    assert (a : iter_ln_prod k x ≤ iter_ln_prod (k + i) x)
      by (apply IH; intros r hr; apply hx; exact (leq_succ_r hr)).
    pose proof (hx (k + i)%nat (leq_refl _)) as b.
    pose proof (iter_ln_prod_ge_1 (k + i) x (fun r hr => hx r (leq_succ_r hr))) as p.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ iter_ln_prod (k + i) x) b) as m.
    rewrite Rmult_1_r in m. linarith.
Qed.

(** * 2. The increment from above *)

(** [ln b - ln a ≤ (b - a)/a] for [0 < a] and [0 < b]. *)
Lemma ln_sub_upper (a b : R) (ha : 0 < a) (hb : 0 < b) : ln b - ln a ≤ (b - a) / a.
Proof.
  assert (q : 0 < b / a) by (apply Rmult_lt_0_compat; [exact hb | exact (Rinv_pos _ ha)]).
  pose proof (ln_le_sub1 _ q) as k.
  rewrite (ln_div _ _ hb ha) in k.
  assert (e : (b - a) / a = b / a - 1) by (field_paths; exact (Rlt_Req_neq' _ ha)).
  rewrite e. linarith.
Qed.

(** [ln∘ᵏ(x+1) - ln∘ᵏ(x) ≤ 1/∏_{r<k} ln∘ʳ x] for [k ≤ M + 1], when
    the levels [r ≤ M] at [x] are at least [1]. *)
Lemma iter_ln_step_upper (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k : nat) (hk : (k <= S M)%nat)
  : iter_ln k (x + 1) - iter_ln k x ≤ / iter_ln_prod k x.
Proof.
  induction k as [|k IH].
  - change ((x + 1) - x ≤ / 1).
    apply Rle_of_eq. rewrite decfield_inv_one. ring_paths.
  - assert (hk' : (k <= M)%nat) by exact (leq_pred' hk).
    pose proof (IH (leq_succ_r hk')) as d.
    pose proof (hx k hk') as a1. pose proof (levels_succ M x hx k hk') as b1.
    pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) k hk') as ab.
    pose proof (iter_ln_prod_ge_1 k x (fun r hr => hx r (leq_trans (leq_succ_l hr) hk'))) as P1.
    set (a := iter_ln k x) in *. set (b := iter_ln k (x + 1)) in *.
    set (P := iter_ln_prod k x) in *.
    assert (a0 : 0 < a) by linarith. assert (b0 : 0 < b) by linarith.
    assert (P0 : 0 < P) by linarith.
    pose proof (ln_sub_upper a b a0 b0) as l.
    change (ln b - ln a ≤ / (P * a)).
    assert (e : / (P * a) = / P / a)
      by (field_paths; split; [exact (Rlt_Req_neq' _ a0) | exact (Rlt_Req_neq' _ P0)]).
    rewrite e.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ a0)) d) as m.
    change ((b - a) * / a ≤ / P * / a) in m. change (ln b - ln a ≤ (b - a) * / a) in l.
    linarith.
Qed.

(** For [2 ≤ k ≤ M + 1], the increment is at most [1/(x ln x)]. *)
Lemma iter_ln_step_le_ln (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (i : nat) (hi : (2 + i <= S M)%nat)
  : iter_ln (2 + i) (x + 1) - iter_ln (2 + i) x ≤ / (x * ln x).
Proof.
  pose proof (iter_ln_step_upper M x hx (2 + i) hi) as u.
  assert (hM : (1 + i <= M)%nat) by exact (leq_pred' hi).
  pose proof (iter_ln_prod_le 2 i x
    (fun r hr => hx r (leq_trans (leq_pred' hr) hM))) as p.
  pose proof (hx 0%nat (leq_zero_l _)) as x1. change (1 ≤ x) in x1.
  pose proof (hx 1%nat (leq_trans (leq_succ (leq_zero_l i)) hM)) as l1.
  change (1 ≤ ln x) in l1.
  change (1 * x * ln x ≤ iter_ln_prod (2 + i) x) in p.
  assert (e : 1 * x * ln x = x * ln x) by ring_paths. rewrite e in p.
  assert (q : 0 < x * ln x) by (apply Rmult_lt_0_compat; linarith).
  pose proof (Rinv_le_contravar _ _ q p). linarith.
Qed.

(** * 3. The growth of the product *)

(** [c₀ = 0], [cₖ₊₁ = 2cₖ + 1]: the constant of [iter_ln_prod_step]. *)
Fixpoint step_const (k : nat) : R :=
  match k with
  | O => 0
  | S k => 2 * step_const k + 1
  end.

Example step_const_two : step_const 2 = 2 * (2 * 0 + 1) + 1 := idpath.

Lemma step_const_nonneg (k : nat) : 0 ≤ step_const k.
Proof.
  induction k as [|k IH].
  - exact (Rle_refl _).
  - change (0 ≤ 2 * step_const k + 1). pose proof Rlt_0_1. linarith.
Qed.

(** [∏_{r<k} ln∘ʳ(x+1) - ∏_{r<k} ln∘ʳ x ≤ cₖ ∏_{r<k} ln∘ʳ x / x] for
    [k ≤ M + 1]: each level grows by at most [1/∏_{r<k} ln∘ʳ x], which
    is at most the level itself and at most [ln∘ᵏ x ∏_{r<k} ln∘ʳ x / x]. *)
Lemma iter_ln_prod_step (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k : nat) (hk : (k <= S M)%nat)
  : iter_ln_prod k (x + 1) - iter_ln_prod k x ≤ step_const k * iter_ln_prod k x / x.
Proof.
  pose proof (hx 0%nat (leq_zero_l _)) as x1. change (1 ≤ x) in x1.
  assert (x0 : 0 < x) by linarith.
  induction k as [|k IH].
  - change (1 - 1 ≤ 0 * 1 / x). apply Rle_of_eq. ring_paths.
  - assert (hk' : (k <= M)%nat) by exact (leq_pred' hk).
    pose proof (IH (leq_succ_r hk')) as d.
    pose proof (iter_ln_step_upper M x hx k (leq_succ_r hk')) as u.
    pose proof (hx k hk') as a1. pose proof (levels_succ M x hx k hk') as b1.
    pose proof (iter_ln_prod_ge_1 k x (fun r hr => hx r (leq_trans (leq_succ_l hr) hk'))) as P1.
    pose proof (iter_ln_prod_ge_x k x (fun r hr => hx r (leq_trans hr hk'))) as Px.
    pose proof (step_const_nonneg k) as c0.
    set (a := iter_ln k x) in *. set (b := iter_ln k (x + 1)) in *.
    set (P := iter_ln_prod k x) in *. set (Q := iter_ln_prod k (x + 1)) in *.
    set (c := step_const k) in *.
    change (x ≤ P * a) in Px.
    change (Q * b - P * a ≤ (2 * c + 1) * (P * a) / x).
    assert (P0 : 0 < P) by linarith.
    assert (iP : / P ≤ 1)
      by (pose proof (Rinv_le_contravar _ _ Rlt_0_1 P1) as i; rewrite decfield_inv_one in i;
          exact i).
    assert (b0 : 0 ≤ b) by linarith.
    assert (k0 : 0 ≤ c * P / x)
      by (apply Rmult_le_pos; [apply Rmult_le_pos; linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ x0))]).
    assert (s1 : (Q - P) * b ≤ (c * P / x) * b) by (apply Rmult_le_compat_r; [exact b0 | exact d]).
    assert (s2 : (c * P / x) * b ≤ (c * P / x) * (2 * a))
      by (apply Rmult_le_compat_l; [exact k0 | linarith]).
    assert (s3 : P * (b - a) ≤ P * / P)
      by (apply Rmult_le_compat_l; [linarith | exact u]).
    assert (e3 : P * / P = 1) by (field_paths; exact (Rlt_Req_neq' _ P0)).
    assert (s4 : x * / x ≤ P * a * / x)
      by (apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ x0)) | exact Px]).
    assert (e4 : x * / x = 1) by (field_paths; exact (Rlt_Req_neq' _ x0)).
    assert (e1 : Q * b - P * a = (Q - P) * b + P * (b - a)) by ring_paths.
    assert (e2 : (2 * c + 1) * (P * a) / x = (c * P / x) * (2 * a) + P * a * / x)
      by ring_paths.
    rewrite e1, e2. linarith.
Qed.

(** * 4. The error of the first-order increment *)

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
    apply Rle_of_eq. ring_paths.
  - assert (hk' : (k <= M)%nat) by exact (leq_pred' hk).
    pose proof (iter_ln_prod_step M x hx (S k) hk) as d.
    pose proof (iter_ln_prod_ge_1 (S k) x (fun r hr => hx r (leq_trans (leq_pred' hr) hk'))) as P1.
    pose proof (iter_ln_prod_ge_x k (x + 1)
      (fun r hr => levels_succ M x hx r (leq_trans hr hk'))) as Qx.
    pose proof (step_const_nonneg (S k)) as c0.
    set (P := iter_ln_prod (S k) x) in *. set (Q := iter_ln_prod (S k) (x + 1)) in *.
    set (c := step_const (S k)) in *.
    set (D := iter_ln (S k) (x + 1) - iter_ln (S k) x) in *.
    assert (P0 : 0 < P) by linarith. assert (Q0 : 0 < Q) by linarith.
    assert (s1 : (Q - P) * / (P * Q) ≤ (c * P / x) * / (P * Q))
      by (apply Rmult_le_compat_r;
          [exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ P0 Q0))) | exact d]).
    assert (e1 : / P - / Q = (Q - P) * / (P * Q))
      by (field_paths; split; [exact (Rlt_Req_neq' _ Q0) | exact (Rlt_Req_neq' _ P0)]).
    assert (e2 : (c * P / x) * / (P * Q) = c * / (x * Q))
      by (field_paths; repeat split; apply Rlt_Req_neq'; assumption).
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
