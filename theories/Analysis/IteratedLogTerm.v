(** Lemma 16 of Soudry et al.: if [ν_r = 1] for [r < m₀] and
    [ν_{m₀} > 1], then [f(x) = ∏_{r ≤ m₀ + L} (ln∘ʳ x)^(-ν_r)]
    ([iter_log_term]) has bounded partial sums along [a + 1, a + 2, …]
    ([iter_log_series]). The leading factors are
    [1/∏_{r<m₀} ln∘ʳ x] ([iter_log_head]); the factors past [m₀] are at
    most [(ln G)^(Σ |ν_r|)] for [G = ln∘ᵐ⁰ x] ([iter_log_tail_le]), and
    [(ln G)^ν ≤ δ^(-ν) G^(δν)] ([ln_le_rpower]), so
    [f ≤ K · 1/∏_{r<m₀} ln∘ʳ x · G^(-1-ε/2)] with [ε = ν_{m₀} - 1]
    ([iter_log_term_le]), whose sums Analysis IteratedLogSeries bounds.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Lemma 16 and its proof (Appendix C.3,
    pp. 29-30, eq. 77); there by the integral test, here by
    telescoping, with [ν] indexed from [0] ([ν₀] on [t] itself), the
    sum taken from any [a ≥ exp∘^(m₀+L)(1)], where every level is at
    least [1], and [ln] for [log].

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower IteratedLog IteratedLogSeries.

Local Open Scope hierarchy_scope.

(** [f(x) = ∏_{r<n} (ln∘ʳ x)^(-ν_r)]. *)
Definition iter_log_term `{lem : ExcludedMiddle} `{ua : Univalence}
  (nu : nat -> R) (n : nat) (x : R) : R :=
  prod_range (fun r => Rpower (iter_ln r x) (- nu r)) n.

Example iter_log_term_one `{lem : ExcludedMiddle} `{ua : Univalence} (nu : nat -> R) (x : R)
  : iter_log_term nu 1 x = 1 * Rpower x (- nu 0%nat) := idpath.

(** The leading factors with [ν_r = 1]: [∏_{r<m₀} (ln∘ʳ x)^(-1) = 1/∏_{r<m₀} ln∘ʳ x]. *)
Lemma iter_log_head `{lem : ExcludedMiddle} `{ua : Univalence}
  (nu : nat -> R) (m0 : nat) (h1 : forall r, (r < m0)%nat -> nu r = 1) (x : R)
  (hx : forall r, (r < m0)%nat -> 1 ≤ iter_ln r x)
  : iter_log_term nu m0 x = / iter_ln_prod m0 x.
Proof.
  induction m0 as [|m IH].
  - change (1 = / (1 : R)). rewrite DecField.decfield_inv_one. reflexivity.
  - change (iter_log_term nu m x * Rpower (iter_ln m x) (- nu m)
            = / (iter_ln_prod m x * iter_ln m x)).
    rewrite IH by (intros r hr; first [apply h1 | apply hx]; exact (leq_succ_r hr)).
    rewrite (h1 m (leq_refl _)).
    pose proof (hx m (leq_refl _)) as g1.
    pose proof (iter_ln_prod_ge_1 m x (fun r hr => hx r (leq_succ_r hr))) as P1.
    assert (g0 : 0 < iter_ln m x) by linarith.
    rewrite (Rpower_neg_one _ g0).
    cfield_paths. split; [apply Rlt_neq; linarith | exact (Rlt_neq _ g0)].
Qed.

(** The factors past [m₀]:
    [∏_{i<L} (ln∘^(m₀+1+i) x)^(-ν) ≤ (ln∘^(m₀+1) x)^(Σ_{i<L} |ν_{m₀+1+i}|)]. *)
Lemma iter_log_tail_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (nu : nat -> R) (m0 L : nat) (x : R)
  (hx : forall r, (r <= m0 + L)%nat -> 1 ≤ iter_ln r x)
  : prod_range (fun i => Rpower (iter_ln (S m0 + i)%nat x) (- nu (S m0 + i)%nat)) L
    ≤ Rpower (iter_ln (S m0) x) (sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L).
Proof.
  set (F := fun i => Rpower (iter_ln (S m0 + i) x) (- nu (S m0 + i)%nat)).
  assert (pos : forall n, 0 < prod_range F n).
  { intro n. induction n as [|n IHn].
    - exact Rlt_0_1.
    - change (0 < prod_range F n * F n).
      exact (Rmult_lt_0_compat _ _ IHn (Rpower_pos _ _)). }
  induction L as [|L IH].
  - change (1 ≤ Rpower (iter_ln (S m0) x) 0). rewrite Rpower_O. exact (Rle_refl _).
  - rewrite nat_add_succ_r in hx.
    pose proof (IH (fun r hr => hx r (leq_succ_r hr))) as k.
    change (prod_range F L * Rpower (iter_ln (S m0 + L) x) (- nu (S m0 + L)%nat)
      ≤ Rpower (iter_ln (S m0) x)
          (sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L + Rabs (nu (S m0 + L)%nat))).
    rewrite Rpower_plus.
    pose proof (hx (S m0 + L)%nat (leq_refl _)) as t1.
    pose proof (iter_ln_level_le x (S m0) L
      (fun j hj => ltac:(pose proof (hx j (leq_succ_l hj)); linarith))) as lev.
    pose proof (Rabs_opp_le (nu (S m0 + L)%nat)) as ab.
    pose proof (Rpower_le_exponent _ (- nu (S m0 + L)%nat) (Rabs (nu (S m0 + L)%nat)) t1
      ltac:(linarith)) as f1.
    assert (t0 : 0 < iter_ln (S m0 + L) x) by linarith.
    pose proof (Rpower_le_base _ _ _ (Rabs_pos (nu (S m0 + L)%nat)) t0 lev) as f2.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (pos L)) (Rle_trans _ _ _ f1 f2)) as m1.
    pose proof (Rmult_le_compat_r _ _ _
      (Rlt_le_incl _ _ (Rpower_pos (iter_ln (S m0) x) (Rabs (nu (S m0 + L)%nat)))) k) as m2.
    exact (Rle_trans _ _ _ m1 m2).
Qed.

(** [(ln G)^ν ≤ δ^(-ν) G^(δν)] for [G ≥ 1], [ln G > 0], [δ > 0], [ν ≥ 0]. *)
Lemma ln_le_rpower `{lem : ExcludedMiddle} `{ua : Univalence}
  (G delta nu : R) (hG : 0 < ln G) (hd : 0 < delta) (hn : 0 ≤ nu)
  : Rpower (ln G) nu ≤ Rpower (/ delta) nu * Rpower G (delta * nu).
Proof.
  pose proof (ln_le_sub1 _ (Rpower_pos G delta)) as l.
  rewrite ln_Rpower in l.
  assert (k : ln G ≤ / delta * Rpower G delta).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hd)) l) as m.
    assert (e : / delta * (delta * ln G) = ln G) by (cfield_paths; exact (Rlt_neq _ hd)).
    rewrite e in m.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hd))
      (Rlt_le_incl _ _ Rlt_0_1)) as q.
    assert (e2 : / delta * (Rpower G delta - 1) = / delta * Rpower G delta - / delta * 1)
      by cring_paths.
    rewrite e2 in m. assert (e3 : / delta * 0 = 0) by cring_paths. rewrite e3 in q. linarith. }
  pose proof (Rpower_le_base _ _ _ hn hG k) as m.
  rewrite (Rpower_mult_base _ _ _ (Rinv_pos _ hd) (Rpower_pos _ _)), Rpower_mult in m.
  exact m.
Qed.

(** Past the threshold, [f(x) ≤ K / ∏_{r<m₀} ln∘ʳ x · (ln∘ᵐ⁰ x)^(-1-ε/2)]
    with [ε = ν_{m₀} - 1]. *)
Lemma iter_log_term_le `{lem : ExcludedMiddle} `{ua : Univalence} (nu : nat -> R) (m0 L : nat)
  (h1 : forall r, (r < m0)%nat -> nu r = 1) (hm : 1 < nu m0) (x : R)
  (hx : forall r, (r <= m0 + L)%nat -> 1 ≤ iter_ln r x)
  : iter_log_term nu (S m0 + L)%nat x
    ≤ Rpower (/ ((nu m0 - 1) / 2 / (sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L + 1)))
        (sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L)
      * (/ iter_ln_prod m0 x * Rpower (iter_ln m0 x) (- (1 + (nu m0 - 1) / 2))).
Proof.
  set (s := sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L).
  set (eps := nu m0 - 1).
  assert (s0 : 0 ≤ s) by exact (sum_range_nonneg _ L (fun i _ => Rabs_pos _)).
  assert (e0 : 0 < eps) by (unfold eps; linarith).
  set (delta := eps / 2 / (s + 1)).
  assert (d0 : 0 < delta).
  { unfold delta. apply Rmult_lt_0_compat;
      [apply Rmult_lt_0_compat; [exact e0 | apply Rinv_pos; exact Rlt_0_2]
      | apply Rinv_pos; linarith]. }
  assert (ds : delta * s ≤ eps / 2).
  { assert (e : eps / 2 = delta * (s + 1))
      by (unfold delta; cfield_paths; split; apply Rlt_neq;
          [exact Rlt_0_2 | change (0 < s + 1); linarith]).
    rewrite e. assert (e2 : delta * (s + 1) = delta * s + delta) by cring_paths.
    rewrite e2. linarith. }
  assert (G1 : 1 ≤ iter_ln m0 x) by exact (hx m0 (leq_add_r _ _)).
  assert (hlt : forall r, (r < m0)%nat -> (r <= m0 + L)%nat)
    by (intros r hr; exact (leq_trans (leq_succ_l hr) (leq_add_r m0 L))).
  unfold iter_log_term, prod_range.
  rewrite (fold_range_add (IsMonoid0 := R_mult_monoid) _ (S m0) L), fold_range_succ.
  change (fold_range mult 1 (fun r => Rpower (iter_ln r x) (- nu r)) m0)
    with (iter_log_term nu m0 x).
  rewrite (iter_log_head nu m0 h1 x (fun r hr => hx r (hlt r hr))).
  change (fold_range mult 1 (fun i => Rpower (iter_ln (S m0 + i) x) (- nu (S m0 + i)%nat)) L)
    with (prod_range (fun i => Rpower (iter_ln (S m0 + i) x) (- nu (S m0 + i)%nat)) L).
  pose proof (iter_log_tail_le nu m0 L x hx) as tl0. fold s in tl0.
  assert (tl : prod_range (fun i => Rpower (iter_ln (S m0 + i) x) (- nu (S m0 + i)%nat)) L
               ≤ Rpower (/ delta) s * Rpower (iter_ln m0 x) (eps / 2)).
  { assert (Gs : Rpower (iter_ln m0 x) (delta * s) ≤ Rpower (iter_ln m0 x) (eps / 2))
      by exact (Rpower_le_exponent _ _ _ G1 ds).
    destruct L as [|L'].
    - change (1 ≤ Rpower (/ delta) 0 * Rpower (iter_ln m0 x) (eps / 2)). rewrite Rpower_O.
      assert (z : 0 ≤ eps / 2)
        by (pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ d0) s0); linarith).
      pose proof (Rpower_le_exponent _ 0 (eps / 2) G1 z) as q.
      rewrite Rpower_O in q. linarith.
    - assert (lg : 1 ≤ iter_ln (S m0) x)
        by (apply hx; rewrite nat_add_succ_r; exact (leq_succ (leq_add_r m0 L'))).
      assert (lg0 : 0 < ln (iter_ln m0 x)) by (change (0 < iter_ln (S m0) x); linarith).
      pose proof (ln_le_rpower (iter_ln m0 x) delta s lg0 d0 s0) as k.
      change (Rpower (ln (iter_ln m0 x)) s) with (Rpower (iter_ln (S m0) x) s) in k.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos (/ delta) s)) Gs).
      change (sum_range (fun i : nat => Rabs (nu (S m0 + i)%nat)) (S L')) with s in tl0.
      linarith. }
  pose proof (iter_ln_prod_ge_1 m0 x (fun r hr => hx r (hlt r hr))) as P1.
  assert (A0 : 0 ≤ / iter_ln_prod m0 x * Rpower (iter_ln m0 x) (- nu m0))
    by (apply Rmult_le_pos;
        [apply Rlt_le_incl, Rinv_pos; linarith | apply Rlt_le_incl, Rpower_pos]).
  pose proof (Rmult_le_compat_l _ _ _ A0 tl) as m.
  assert (e : Rpower (iter_ln m0 x) (- (1 + eps / 2))
              = Rpower (iter_ln m0 x) (- nu m0) * Rpower (iter_ln m0 x) (eps / 2))
    by (rewrite <- Rpower_plus; apply ap; unfold eps; cfield_paths;
        exact (Rlt_neq _ Rlt_0_2)).
  rewrite e.
  assert (e2 : / iter_ln_prod m0 x * Rpower (iter_ln m0 x) (- nu m0)
                 * (Rpower (/ delta) s * Rpower (iter_ln m0 x) (eps / 2))
               = Rpower (/ delta) s * (/ iter_ln_prod m0 x
                   * (Rpower (iter_ln m0 x) (- nu m0) * Rpower (iter_ln m0 x) (eps / 2))))
    by cring_paths.
  rewrite e2 in m. exact m.
Qed.

(** Lemma 16: if [ν_r = 1] for [r < m₀] and [ν_{m₀} > 1], the partial
    sums of [∏_{r ≤ m₀ + L} (ln∘ʳ t)^(-ν_r)] from any
    [a ≥ exp∘^(m₀+L)(1)] are bounded. *)
Theorem iter_log_series `{lem : ExcludedMiddle} `{ua : Univalence} (nu : nat -> R) (m0 L : nat)
  (h1 : forall r, (r < m0)%nat -> nu r = 1) (hm : 1 < nu m0) (a : R)
  (ha : iter_exp (m0 + L) ≤ a)
  : {C : R & forall T, sum_range (fun t => iter_log_term nu (S m0 + L)%nat (a + INR (S t))) T ≤ C}.
Proof.
  set (K := Rpower (/ ((nu m0 - 1) / 2 / (sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L + 1)))
               (sum_range (fun i => Rabs (nu (S m0 + i)%nat)) L)).
  set (eps := (nu m0 - 1) / 2).
  assert (e0 : 0 < eps)
    by (unfold eps; apply Rmult_lt_0_compat; [linarith | apply Rinv_pos; exact Rlt_0_2]).
  exists (K * (/ eps * Rpower (iter_ln m0 a) (- eps))).
  intro T.
  assert (lv : forall t r, (r <= m0 + L)%nat -> 1 ≤ iter_ln r (a + INR t)).
  { intros t r hr. apply (iter_ln_threshold (m0 + L)); [|exact hr].
    pose proof (INR_nonneg t). linarith. }
  pose proof (iter_ln_series_le m0 eps e0 a
    (fun r hr => iter_ln_threshold (m0 + L) a ha r (leq_trans hr (leq_add_r m0 L))) T) as b.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos _ _ : 0 < K)) b) as m.
  rewrite sum_range_mult_l in m.
  refine (Rle_trans _ _ _ (sum_range_le _ _ T (fun t _ => _)) m).
  exact (iter_log_term_le nu m0 L h1 hm (a + INR (S t)) (lv (S t))).
Qed.

(** [Σ 1/(t (ln t)²)]: [ν = (1, 2)], [m₀ = 1], [L = 0], from [a = e]. *)
Example iter_log_series_bertrand `{lem : ExcludedMiddle} `{ua : Univalence}
  : {C : R & forall T, sum_range (fun t => iter_log_term
      (fun r => match r with O => 1 | S _ => 2 end) 2 (exp 1 + INR (S t))) T ≤ C}.
Proof.
  refine (iter_log_series (fun r => match r with O => 1 | S _ => 2 end) 1 0
            _ _ (exp 1) (Rle_refl _)).
  - intros r hr. destruct r as [|r]; [reflexivity|].
    destruct (not_lt_zero_r _ (leq_pred' hr)).
  - change (1 < 1 + 1). pose proof Rlt_0_1. linarith.
Qed.
