(** The reciprocals of segment products of the iterated logarithm.
    [∏_{j<n} ln∘ᵏ⁺ʲ x] ([iter_ln_seg]) is the product of the levels
    [k] to [k + n - 1]; times [∏_{r<k} ln∘ʳ x] it is [∏_{r<k+n} ln∘ʳ x]
    ([iter_ln_prod_seg]). While the levels [r ≤ M] at [x] are at least
    [1]: its reciprocal lies in [(0, 1]] and below the reciprocal of
    each factor ([iter_ln_seg_recip_le_factor]); its logarithm grows by
    at most [n/∏_{r≤k} ln∘ʳ x] from [x] to [x + 1]
    ([iter_ln_seg_ln_step]). Analysis IteratedLogRecipStep bounds the
    reciprocal's increment from this.

    These are the scalar parts of [h_m] in the proof of Lemma 14 of
    Soudry et al.: the terms [w̌_{k,m}/∏_{r=k}^{m-1} log∘ʳ t] of eq. 81,
    bounded for eq. 84; the argument does not need [k ≥ 1].

    Original, for Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
    implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 81 and 84 (p. 31),
    which the paper states without proof.

    Contents:
    1. Segment products
    2. The logarithm's increment

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders DecField RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln IteratedLog IteratedLogStep.

Local Open Scope hierarchy_scope.

(** * 1. Segment products *)

(** [∏_{j<n} ln∘ᵏ⁺ʲ x]. *)
Definition iter_ln_seg `{lem : ExcludedMiddle} `{ua : Univalence}
  (k n : nat) (x : R) : R := prod_range (fun j => iter_ln (k + j) x) n.

Example iter_ln_seg_two `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : iter_ln_seg 1 2 x = 1 * ln x * ln (ln x) := idpath.

(** [∏_{r<k} ln∘ʳ x · ∏_{j<n} ln∘ᵏ⁺ʲ x = ∏_{r<k+n} ln∘ʳ x]. *)
Lemma iter_ln_prod_seg `{lem : ExcludedMiddle} `{ua : Univalence} (k n : nat) (x : R)
  : iter_ln_prod k x * iter_ln_seg k n x = iter_ln_prod (k + n) x.
Proof.
  induction n as [|n IH].
  - rewrite nat_add_zero_r. change (iter_ln_prod k x * 1 = iter_ln_prod k x). cring_paths.
  - rewrite nat_add_succ_r.
    change (iter_ln_prod k x * (iter_ln_seg k n x * iter_ln (k + n) x)
            = iter_ln_prod (k + n) x * iter_ln (k + n) x).
    rewrite <- IH. cring_paths.
Qed.

(** The segment product is at least [1] while its levels are. *)
Lemma iter_ln_seg_ge_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat)
  : 1 ≤ iter_ln_seg k n x.
Proof.
  induction n as [|n IH].
  - exact (Rle_refl _).
  - rewrite nat_add_succ_r in hn.
    pose proof (IH (leq_succ_r (leq_pred' hn))) as a.
    pose proof (hx (k + n)%nat (leq_pred' hn)) as b.
    change (1 ≤ iter_ln_seg k n x * iter_ln (k + n) x).
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ iter_ln_seg k n x) b) as m.
    rewrite Rmult_1_r in m. linarith.
Qed.

(** Each factor [ln∘ᵏ⁺ʲ x], [j < n], is at most the segment product. *)
Lemma iter_ln_seg_ge_factor `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat) (j : nat) (hj : (j < n)%nat)
  : iter_ln (k + j) x ≤ iter_ln_seg k n x.
Proof.
  induction n as [|n IH].
  - destruct (not_lt_zero_r _ hj).
  - rewrite nat_add_succ_r in hn.
    pose proof (iter_ln_seg_ge_1 M x hx k n (leq_succ_r (leq_pred' hn))) as s1.
    change (iter_ln (k + j) x ≤ iter_ln_seg k n x * iter_ln (k + n) x).
    pose proof (hx (k + n)%nat (leq_pred' hn)) as b.
    destruct (equiv_leq_lt_or_eq (leq_pred' hj)) as [l | e].
    + pose proof (IH (leq_succ_r (leq_pred' hn)) l) as a.
      pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ iter_ln_seg k n x) b) as m.
      rewrite Rmult_1_r in m. linarith.
    + destruct e.
      pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ iter_ln (k + j) x) s1) as m.
      rewrite Rmult_1_l in m. exact m.
Qed.

(** [0 < 1/∏_{j<n} ln∘ᵏ⁺ʲ x ≤ 1/ln∘ᵏ⁺ʲ x] for each factor [j < n]. *)
Theorem iter_ln_seg_recip_le_factor `{lem : ExcludedMiddle} `{ua : Univalence} (M : nat) (x : R)
  (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat) (j : nat) (hj : (j < n)%nat)
  : 0 < / iter_ln_seg k n x /\ / iter_ln_seg k n x ≤ / iter_ln (k + j) x.
Proof.
  pose proof (iter_ln_seg_ge_1 M x hx k n hn) as s1.
  pose proof (hx (k + j)%nat (leq_pred' (leq_trans (nat_add_l_strictly_monotone k hj) hn)))
    as f1.
  split.
  - apply Rinv_pos. linarith.
  - apply Rinv_le_contravar; [linarith | exact (iter_ln_seg_ge_factor M x hx k n hn j hj)].
Qed.

(** [1/∏_{j<n} ln∘ᵏ⁺ʲ x ≤ 1]. *)
Lemma iter_ln_seg_recip_le_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat)
  : / iter_ln_seg k n x ≤ 1.
Proof.
  pose proof (Rinv_le_contravar _ _ Rlt_0_1 (iter_ln_seg_ge_1 M x hx k n hn)) as i.
  rewrite decfield_inv_one in i. exact i.
Qed.

(** * 2. The logarithm's increment *)

(** [ln ∏_{j<n} ln∘ᵏ⁺ʲ(x+1) - ln ∏_{j<n} ln∘ᵏ⁺ʲ x ≤ n/∏_{r≤k} ln∘ʳ x]:
    the logarithm of the product is [Σ_{j<n} ln∘ᵏ⁺ʲ⁺¹], and each term
    grows by at most [1/∏_{r≤k+j} ln∘ʳ x ≤ 1/∏_{r≤k} ln∘ʳ x]. *)
Lemma iter_ln_seg_ln_step `{lem : ExcludedMiddle} `{ua : Univalence}
  (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat)
  : ln (iter_ln_seg k n (x + 1)) - ln (iter_ln_seg k n x) ≤ INR n / iter_ln_prod (S k) x.
Proof.
  assert (hx1 : forall r, (r <= M)%nat -> 1 ≤ iter_ln r (x + 1)).
  { intros r hr. pose proof (hx r hr).
    pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) r hr). linarith. }
  induction n as [|n IH].
  - change (ln 1 - ln 1 ≤ 0 / iter_ln_prod (S k) x). rewrite ln_1.
    apply Rle_of_eq. cring_paths.
  - rewrite nat_add_succ_r in hn.
    assert (hn' : (k + n <= M)%nat) by exact (leq_pred' hn).
    pose proof (IH (leq_succ_r hn')) as d.
    pose proof (iter_ln_seg_ge_1 M x hx k n (leq_succ_r hn')) as A1.
    pose proof (iter_ln_seg_ge_1 M (x + 1) hx1 k n (leq_succ_r hn')) as B1.
    pose proof (hx (k + n)%nat hn') as a1. pose proof (hx1 (k + n)%nat hn') as b1.
    pose proof (iter_ln_step_upper M x hx (S (k + n)) (leq_succ hn')) as u.
    pose proof (iter_ln_prod_le (S k) n x
      (fun r hr => hx r (leq_trans (leq_pred' hr) hn'))) as p.
    pose proof (iter_ln_prod_ge_1 (S k) x
      (fun r hr => hx r (leq_trans (leq_pred' hr) (leq_trans (leq_add_r k n) hn')))) as P1.
    change (iter_ln_prod (S k) x ≤ iter_ln_prod (S (k + n)) x) in p.
    assert (P0 : 0 < iter_ln_prod (S k) x) by linarith.
    pose proof (Rinv_le_contravar _ _ P0 p) as ip.
    change (ln (iter_ln_seg k n (x + 1) * iter_ln (k + n) (x + 1))
            - ln (iter_ln_seg k n x * iter_ln (k + n) x)
            ≤ (1 + INR n) / iter_ln_prod (S k) x).
    rewrite (ln_mult (iter_ln_seg k n (x + 1)) (iter_ln (k + n) (x + 1))
      ltac:(linarith) ltac:(linarith)).
    rewrite (ln_mult (iter_ln_seg k n x) (iter_ln (k + n) x) ltac:(linarith) ltac:(linarith)).
    change (ln (iter_ln (k + n) (x + 1))) with (iter_ln (S (k + n)) (x + 1)).
    change (ln (iter_ln (k + n) x)) with (iter_ln (S (k + n)) x).
    assert (e : (1 + INR n) / iter_ln_prod (S k) x
                = / iter_ln_prod (S k) x + INR n / iter_ln_prod (S k) x) by cring_paths.
    rewrite e. linarith.
Qed.
