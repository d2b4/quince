(** The reciprocals of segment products of the iterated logarithm.
    [∏_{j<n} ln∘ᵏ⁺ʲ x] ([iter_ln_seg]) is the product of the levels
    [k] to [k + n - 1]; times [∏_{r<k} ln∘ʳ x] it is [∏_{r<k+n} ln∘ʳ x]
    ([iter_ln_prod_seg]). While the levels [r ≤ M] at [x] are at least
    [1]: its reciprocal lies in [(0, 1]] and below the reciprocal of
    each factor ([iter_ln_seg_recip_le_factor]); its logarithm grows by
    at most [n/∏_{r≤k} ln∘ʳ x] from [x] to [x + 1]
    ([iter_ln_seg_ln_step]), so with [1 - A/B ≤ ln B - ln A] the
    reciprocal decreases by at most
    [n/(∏_{r<k+n-1} ln∘ʳ x · (ln∘ᵏ⁺ⁿ⁻¹ x)²)] ([iter_ln_seg_recip_step],
    [iter_ln_seg_recip_abs]); and the partial sums of that bound along
    [x = a + 1, a + 2, …] are at most [n/ln∘ᵏ⁺ⁿ⁻¹ a]
    ([iter_ln_seg_bound_series], and [iter_ln_level_series] without
    the factor [n]), by Analysis IteratedLogSeries.

    These are the scalar parts of [h_m] in the proof of Lemma 14 of
    Soudry et al.: the terms [w̌_{k,m}/∏_{r=k}^{m-1} log∘ʳ t] of eq. 81,
    bounded for eq. 84, with increments bounded as in eq. 85, a
    bound summable by Lemma 16. Eq. 85 is that bound with [n = m - k]
    and [k + n - 1 = m - 1]; the argument does not need [k ≥ 1].

    Original, for Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
    implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 81 and 84-85 (p. 31),
    which the paper states without proof.

    Contents:
    1. Segment products
    2. The logarithm's increment
    3. The reciprocal's increment
    4. The series of the bound

    Layer: Analysis.
    Dependencies: Analysis Ln, Rpower, IteratedLog, IteratedLogSeries,
    IteratedLogStep; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, Archimedean; Hierarchy Operations, Notations, Orders,
    DecField, RangeSum; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders DecField RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Rpower IteratedLog IteratedLogSeries IteratedLogStep.

Local Open Scope hierarchy_scope.

(** * 1. Segment products *)

(** [∏_{j<n} ln∘ᵏ⁺ʲ x]. *)
Definition iter_ln_seg (k n : nat) (x : R) : R := prod_range (fun j => iter_ln (k + j) x) n.

Example iter_ln_seg_two (x : R) : iter_ln_seg 1 2 x = 1 * ln x * ln (ln x) := idpath.

(** [∏_{r<k} ln∘ʳ x · ∏_{j<n} ln∘ᵏ⁺ʲ x = ∏_{r<k+n} ln∘ʳ x]. *)
Lemma iter_ln_prod_seg (k n : nat) (x : R)
  : iter_ln_prod k x * iter_ln_seg k n x = iter_ln_prod (k + n) x.
Proof.
  induction n as [|n IH].
  - rewrite nat_add_zero_r. change (iter_ln_prod k x * 1 = iter_ln_prod k x). ring_paths.
  - rewrite nat_add_succ_r.
    change (iter_ln_prod k x * (iter_ln_seg k n x * iter_ln (k + n) x)
            = iter_ln_prod (k + n) x * iter_ln (k + n) x).
    rewrite <- IH. ring_paths.
Qed.

(** The segment product is at least [1] while its levels are. *)
Lemma iter_ln_seg_ge_1 (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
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
Lemma iter_ln_seg_ge_factor (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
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
Theorem iter_ln_seg_recip_le_factor (M : nat) (x : R)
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
Lemma iter_ln_seg_recip_le_1 (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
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
Lemma iter_ln_seg_ln_step (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat)
  : ln (iter_ln_seg k n (x + 1)) - ln (iter_ln_seg k n x) ≤ INR n / iter_ln_prod (S k) x.
Proof.
  assert (hx1 : forall r, (r <= M)%nat -> 1 ≤ iter_ln r (x + 1)).
  { intros r hr. pose proof (hx r hr).
    pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) r hr). linarith. }
  induction n as [|n IH].
  - change (ln 1 - ln 1 ≤ 0 / iter_ln_prod (S k) x). rewrite ln_1.
    apply Rle_of_eq. ring_paths.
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
                = / iter_ln_prod (S k) x + INR n / iter_ln_prod (S k) x) by ring_paths.
    rewrite e. linarith.
Qed.

(** * 3. The reciprocal's increment *)

(** The segment product does not decrease from [x] to [x + 1]. *)
Lemma iter_ln_seg_mono (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat)
  : iter_ln_seg k n x ≤ iter_ln_seg k n (x + 1).
Proof.
  induction n as [|n IH].
  - exact (Rle_refl _).
  - rewrite nat_add_succ_r in hn.
    assert (hn' : (k + n <= M)%nat) by exact (leq_pred' hn).
    pose proof (IH (leq_succ_r hn')) as d.
    pose proof (iter_ln_seg_ge_1 M x hx k n (leq_succ_r hn')) as A1.
    pose proof (hx (k + n)%nat hn') as a1.
    pose proof (iter_ln_mono M x (x + 1) hx ltac:(linarith) (k + n)%nat hn') as ab.
    change (iter_ln_seg k n x * iter_ln (k + n) x
            ≤ iter_ln_seg k n (x + 1) * iter_ln (k + n) (x + 1)).
    pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ iter_ln (k + n) x) d) as m1.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ iter_ln_seg k n (x + 1)) ab) as m2.
    linarith.
Qed.

(** [0 ≤ 1/∏_{j<n} ln∘ᵏ⁺ʲ x - 1/∏_{j<n} ln∘ᵏ⁺ʲ(x+1)]. *)
Lemma iter_ln_seg_recip_anti (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + n <= S M)%nat)
  : 0 ≤ / iter_ln_seg k n x - / iter_ln_seg k n (x + 1).
Proof.
  pose proof (iter_ln_seg_ge_1 M x hx k n hn) as A1.
  pose proof (iter_ln_seg_mono M x hx k n hn) as AB.
  pose proof (Rinv_le_contravar (iter_ln_seg k n x) _ ltac:(linarith) AB). linarith.
Qed.

(** [1/∏_{j≤n} ln∘ᵏ⁺ʲ x - 1/∏_{j≤n} ln∘ᵏ⁺ʲ(x+1) ≤
    (n+1)/(∏_{r<k+n+1} ln∘ʳ x · ln∘ᵏ⁺ⁿ x)], eq. 85's bound with
    [m = k + n + 1]: with [A], [B] the products at [x], [x + 1],
    [1/A - 1/B = (1 - A/B)/A ≤ (ln B - ln A)/A], and
    [A ∏_{r≤k} ln∘ʳ x = ∏_{r<k+n+1} ln∘ʳ x · ln∘ᵏ x] with
    [ln∘ᵏ x ≥ ln∘ᵏ⁺ⁿ x]. *)
Lemma iter_ln_seg_recip_step (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + S n <= S M)%nat)
  : / iter_ln_seg k (S n) x - / iter_ln_seg k (S n) (x + 1)
    ≤ INR (S n) / (iter_ln_prod (k + S n) x * iter_ln (k + n) x).
Proof.
  pose proof (iter_ln_seg_ln_step M x hx k (S n) hn) as l.
  pose proof (iter_ln_seg_ge_1 M x hx k (S n) hn) as A1.
  pose proof (iter_ln_seg_mono M x hx k (S n) hn) as AB.
  assert (hn' : (k + n <= M)%nat) by (rewrite nat_add_succ_r in hn; exact (leq_pred' hn)).
  pose proof (iter_ln_prod_ge_1 k x
    (fun r hr => hx r (leq_trans (leq_succ_l hr) (leq_trans (leq_add_r k n) hn'))))
    as P1.
  pose proof (hx k (leq_trans (leq_add_r k n) hn')) as Lk1.
  pose proof (hx (k + n)%nat hn') as Ln1.
  assert (pos : forall j, (j < k + n)%nat -> 0 < iter_ln j x)
    by (intros j hj; pose proof (hx j (leq_trans (leq_succ_l hj) hn')); linarith).
  pose proof (iter_ln_level_le x k n pos) as kn.
  pose proof (iter_ln_prod_seg k (S n) x) as ps.
  pose proof (INR_S_pos n) as N0.
  set (A := iter_ln_seg k (S n) x) in *. set (B := iter_ln_seg k (S n) (x + 1)) in *.
  set (P := iter_ln_prod k x) in *. set (Lk := iter_ln k x) in *.
  set (Ln := iter_ln (k + n) x) in *. set (N := INR (S n)) in *.
  change (ln B - ln A ≤ N / (P * Lk)) in l.
  rewrite <- ps.
  assert (A0 : 0 < A) by linarith. assert (B0 : 0 < B) by linarith.
  assert (P0 : 0 < P) by linarith. assert (L0 : 0 < Ln) by linarith.
  pose proof (ln_le_sub1 (A / B) (Rmult_lt_0_compat _ _ A0 (Rinv_pos _ B0))) as s.
  rewrite (ln_div _ _ A0 B0) in s.
  assert (e1 : / A - / B = (1 - A / B) * / A)
    by (field_paths; split; apply Rlt_Req_neq'; assumption).
  assert (s1 : (1 - A / B) * / A ≤ (N / (P * Lk)) * / A)
    by (apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ A0)) | linarith]).
  assert (e2 : (N / (P * Lk)) * / A = N / (P * A * Lk))
    by (field_paths; repeat split; apply Rlt_Req_neq'; linarith).
  assert (s2 : / (P * A * Lk) ≤ / (P * A * Ln))
    by (apply Rinv_le_contravar;
        [exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ P0 A0) L0) |
         apply Rmult_le_compat_l; [apply Rmult_le_pos; linarith | exact kn]]).
  assert (s3 : N * / (P * A * Lk) ≤ N * / (P * A * Ln))
    by (apply Rmult_le_compat_l; [linarith | exact s2]).
  change (/ A - / B ≤ N * / (P * A * Ln)).
  change (N / (P * A * Lk)) with (N * / (P * A * Lk)) in e2.
  linarith.
Qed.

(** The increment's absolute value: eq. 85 for the scalar part. *)
Theorem iter_ln_seg_recip_abs (M : nat) (x : R) (hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x)
  (k n : nat) (hn : (k + S n <= S M)%nat)
  : Rabs (/ iter_ln_seg k (S n) (x + 1) - / iter_ln_seg k (S n) x)
    ≤ INR (S n) / (iter_ln_prod (k + S n) x * iter_ln (k + n) x).
Proof.
  pose proof (iter_ln_seg_recip_anti M x hx k (S n) hn) as a.
  pose proof (iter_ln_seg_recip_step M x hx k n hn) as s.
  apply Rabs_le; linarith.
Qed.

(** * 4. The series of the bound *)

(** [Σ_{t<T} 1/(∏_{r≤K} ln∘ʳ y_t · ln∘ᴷ y_t) ≤ 1/ln∘ᴷ a] for
    [y_t = a + t + 1], when the levels [r ≤ K] at [a] are at least [1]:
    the terms are [1/∏_{r<K} ln∘ʳ y_t · (ln∘ᴷ y_t)⁻²], Analysis
    IteratedLogSeries's series at [ε = 1]. *)
Lemma iter_ln_level_series (K : nat) (a : R) (ha : forall r, (r <= K)%nat -> 1 ≤ iter_ln r a)
  (T : nat)
  : sum_range (fun t => / (iter_ln_prod (S K) (a + INR (S t)) * iter_ln K (a + INR (S t)))) T
    ≤ / iter_ln K a.
Proof.
  pose proof (iter_ln_series_le K 1 Rlt_0_1 a ha T) as s.
  pose proof (ha K (leq_refl _)) as a1.
  rewrite (rpower_neg_one (iter_ln K a) ltac:(linarith)), decfield_inv_one in s.
  assert (e : 1 * / iter_ln K a = / iter_ln K a) by ring_paths.
  rewrite e in s.
  refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) s).
  apply fold_range_ext. intros t _.
  set (y := a + INR (S t)).
  assert (y1 : forall r, (r <= K)%nat -> 1 ≤ iter_ln r y).
  { intros r hr. pose proof (ha r hr). pose proof (INR_S_pos t).
    pose proof (iter_ln_mono K a y ha ltac:(unfold y; linarith) r hr). linarith. }
  pose proof (y1 K (leq_refl _)) as L1.
  pose proof (iter_ln_prod_ge_1 K y (fun r hr => y1 r (leq_succ_l hr))) as P1.
  assert (e2 : - (1 + 1) = - 1 + - 1) by ring_paths.
  rewrite e2, Rpower_plus, (rpower_neg_one (iter_ln K y) ltac:(linarith)).
  change (iter_ln_prod (S K) y) with (iter_ln_prod K y * iter_ln K y).
  field_paths. repeat split; apply Rlt_Req_neq'; linarith.
Qed.

(** [Σ_{t<T} (n+1)/(∏_{r<k+n+1} ln∘ʳ y_t · ln∘ᵏ⁺ⁿ y_t) ≤ (n+1)/ln∘ᵏ⁺ⁿ a]
    for [y_t = a + t + 1], when the levels [r ≤ k + n] at [a] are at
    least [1]: [iter_ln_level_series] at [K = k + n], times [n + 1]. *)
Theorem iter_ln_seg_bound_series (k n : nat) (a : R)
  (ha : forall r, (r <= k + n)%nat -> 1 ≤ iter_ln r a) (T : nat)
  : sum_range (fun t => INR (S n) / (iter_ln_prod (k + S n) (a + INR (S t))
                                     * iter_ln (k + n) (a + INR (S t)))) T
    ≤ INR (S n) / iter_ln (k + n) a.
Proof.
  pose proof (iter_ln_level_series (k + n) a ha T) as s.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (INR_S_pos n)) s) as m.
  rewrite sum_range_mult_l in m.
  rewrite nat_add_succ_r. exact m.
Qed.
