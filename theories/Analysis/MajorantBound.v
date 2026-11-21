(** The a priori bound for the formal solution of [u' = f (u)]. For non-negative [a], [b]
    and [t ≥ 0], a truncated Cauchy product is at most the product of the truncations
    ([cauchy_coef_trunc_le]), so the truncated [k]-th power is at most the [k]-th power of
    the truncation ([ps_power_trunc_le]). For non-negative [A] with formal solution [C] and
    partial sums [S_N (t) = Σ_(n ≤ N) C n tⁿ], the recursion gives
    [S_(N+1) (t) ≤ t Σ_(k ≤ N) A k S_N (t)^k] ([ode_ps_partial_step]); hence, if
    [Σ_k A k ρ^k = F] and [t F ≤ ρ], every [S_N (t)] is at most [ρ]
    ([ode_ps_partial_bound]). For [|a_k| r^k ≤ M], with [A k = M / r^k] and [ρ = r / 2],
    this gives [|c n| τⁿ ≤ r / 2] at [τ = r / (4 M)] ([ode_ps_coef_bounded]), where [c] is
    the formal solution for [a].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), the proof of Theorem 9, pp. 5–6. The source bounds the
    coefficients by those of the closed-form solution (18) of the majorant problem (15);
    here an a priori bound on partial sums takes its place. It gives the radius
    [r / (4 M)], where the closed form, corrected, gives [r / (2 M)] ((18) is misprinted).

    Contents:
    1. Truncated products
    2. The a priori bound

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import CauchyProduct.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import MultiSumExchange.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import Majorant.
From Quince.Analysis Require Import MajorantSubst.

Local Open Scope hierarchy_scope.

(** * 1. Truncated products *)

Section Truncated.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Lemma sum_f_R0_le_mono (f : nat -> R) (h : forall i, 0 ≤ f i) (m n : nat) (p : (m <= n)%nat)
    : sum_f_R0 f m ≤ sum_f_R0 f n.
  Proof. exact (sum_range_le_length f h (S m) (S n) (leq_succ p)). Qed.

  Lemma cauchy_coef_pow (a b : nat -> R) (t : R) (n : nat)
    : cauchy_coef (fun k => a k * pow t k) (fun k => b k * pow t k) n
      = cauchy_coef a b n * pow t n.
  Proof.
    unfold cauchy_coef. rewrite Rmult_comm, scal_sum. apply sum_eq. intros k hk.
    assert (e : pow t n = pow t k * pow t (n - k)%nat)
      by (rewrite <- pow_plus, (nat_add_sub_r_cancel hk); reflexivity).
    rewrite e. cring_paths.
  Qed.

  Lemma ps_partial_nonneg (c : nat -> R) (hc : forall k, 0 ≤ c k) (t : R) (ht : 0 ≤ t)
      (N : nat)
    : 0 ≤ ps_partial c N t.
  Proof. exact (cond_pos_sum _ N (fun k => Rmult_le_pos _ _ (hc k) (pow_le t k ht))). Qed.

  (** For non-negative sequences, a truncated Cauchy product is at most the product of the
      truncations. *)
  Lemma cauchy_coef_trunc_le (a b : nat -> R) (ha : forall k, 0 ≤ a k)
      (hb : forall k, 0 ≤ b k) (t : R) (ht : 0 ≤ t) (N : nat)
    : ps_partial (cauchy_coef a b) N t ≤ ps_partial a N t * ps_partial b N t.
  Proof.
    set (a' := fun k => a k * pow t k). set (b' := fun k => b k * pow t k).
    assert (ha' : forall k, 0 ≤ a' k)
      by (intros k; exact (Rmult_le_pos _ _ (ha k) (pow_le t k ht))).
    assert (hb' : forall k, 0 ≤ b' k)
      by (intros k; exact (Rmult_le_pos _ _ (hb k) (pow_le t k ht))).
    unfold ps_partial.
    rewrite (sum_eq _ (cauchy_coef a' b') N (fun n _ => (cauchy_coef_pow a b t n)^)).
    rewrite cauchy_reindex; [|exact ua].
    change (sum_f_R0 (fun i => a' i * sum_f_R0 b' (N - i)%nat) N
            ≤ sum_f_R0 a' N * sum_f_R0 b' N).
    rewrite Rmult_comm, scal_sum. apply sum_Rle. intros i _.
    exact (Rmult_le_compat_l _ _ _ (ha' i) (sum_f_R0_le_mono b' hb' _ N (leq_sub_l N i))).
  Qed.

  Lemma ps_power_nonneg (c : nat -> R) (hc : forall k, 0 ≤ c k) (k n : nat)
    : 0 ≤ ps_power c k n.
  Proof.
    refine (ps_majorises_nonneg _ (ps_power c k) (ps_power_majorises c c _ k) n).
    intros j. rewrite (Rabs_right _ (hc j)). apply Rle_refl.
  Qed.

  Lemma ps_partial_power_0 (c : nat -> R) (t : R) (N : nat)
    : ps_partial (ps_power c 0) N t = 1.
  Proof.
    induction N as [|N IH].
    - change (0 + 1 * pow t 0 = 1). rewrite pow_0. cring_paths.
    - unfold ps_partial. rewrite tech5. unfold ps_partial in IH. rewrite IH.
      change (1 + 0 * pow t (S N) = 1). cring_paths.
  Qed.

  (** Step 3 (i) of the hint: [Σ_(n ≤ N) (c^k)_n tⁿ ≤ (Σ_(n ≤ N) c_n tⁿ)^k]. *)
  Lemma ps_power_trunc_le (c : nat -> R) (hc : forall k, 0 ≤ c k) (t : R) (ht : 0 ≤ t)
    : forall k N, ps_partial (ps_power c k) N t ≤ pow (ps_partial c N t) k.
  Proof.
    intros k. induction k as [|k IH]; intros N.
    - rewrite ps_partial_power_0, pow_0. apply Rle_refl.
    - rewrite pow_S.
      refine (Rle_trans _ _ _ (cauchy_coef_trunc_le c _ hc (ps_power_nonneg c hc k) t ht N) _).
      exact (Rmult_le_compat_l _ _ _ (ps_partial_nonneg c hc t ht N) (IH N)).
  Qed.

End Truncated.

(** * 2. The a priori bound *)

Section Bound.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (A : nat -> R) (hA : forall k, 0 ≤ A k).

  Let C := ode_ps_coef A.

  Let hC : forall n, 0 ≤ C n := ode_ps_coef_nonneg A hA.

  Lemma ode_ps_subst_nonneg (n : nat) : 0 ≤ ps_subst A C n.
  Proof.
    exact (cond_pos_sum _ n (fun k => Rmult_le_pos _ _ (hA k) (ps_power_nonneg C hC k n))).
  Qed.

  Lemma ode_ps_coef_succ_le (n : nat) : C (S n) ≤ ps_subst A C n.
  Proof.
    unfold C. rewrite ode_ps_coef_succ. fold C.
    set (x := ps_subst A C n). pose proof (ode_ps_subst_nonneg n) as hx. fold x in hx.
    pose proof (INR_S_pos n) as P.
    assert (P1 : 1 ≤ INR (S n)).
    { change (1 ≤ 1 + INR n). pose proof (INR_nonneg n). linarith. }
    assert (q : 0 ≤ x / INR (S n)).
    { exact (Rmult_le_pos _ _ hx (Rlt_le_incl _ _ (Rinv_pos _ P))). }
    assert (e : x = x / INR (S n) * INR (S n)).
    { cfield_paths. intros p. rewrite p in P. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ q P1) as h. rewrite <- e in h.
    assert (e1 : x / INR (S n) * 1 = x / INR (S n)) by cring_paths.
    rewrite e1 in h. exact h.
  Qed.

  (** Step 3 (ii): [S_(N+1) (t) ≤ t Σ_(k ≤ N) A k S_N (t)^k]. *)
  Lemma ode_ps_partial_step (t : R) (ht : 0 ≤ t) (N : nat)
    : ps_partial C (S N) t ≤ t * sum_f_R0 (fun k => A k * pow (ps_partial C N t) k) N.
  Proof.
    refine (Rle_trans _ (t * sum_f_R0 (fun n => ps_subst A C n * pow t n) N) _ _ _).
    - unfold ps_partial. rewrite (decomp_sum _ (S N) (leq_succ (leq_zero_l N))).
      change (C O * pow t 0 + sum_f_R0 (fun i => C (S i) * pow t (S i)) N
              ≤ t * sum_f_R0 (fun n => ps_subst A C n * pow t n) N).
      unfold C at 1. rewrite ode_ps_coef_0.
      assert (e : 0 * pow t 0 = 0) by cring_paths. rewrite e, Rplus_0_l.
      rewrite <- sum_f_R0_scal. apply sum_Rle. intros n _.
      rewrite pow_S. pose proof (ode_ps_coef_succ_le n) as h.
      assert (e1 : C (S n) * (t * pow t n) = (t * pow t n) * C (S n)) by cring_paths.
      assert (e2 : t * (ps_subst A C n * pow t n) = (t * pow t n) * ps_subst A C n)
        by cring_paths.
      rewrite e1, e2. exact (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ ht (pow_le t n ht)) h).
    - apply Rmult_le_compat_l; [exact ht|].
      refine (Rle_trans _ (sum_f_R0 (fun k => A k * ps_partial (ps_power C k) N t) N) _ _ _).
      + refine (Rle_trans _ (sum_f_R0 (fun n =>
                  sum_f_R0 (fun k => A k * ps_power C k n * pow t n) N) N) _ _ _).
        * apply sum_Rle. intros n hn. unfold ps_subst. rewrite Rmult_comm, scal_sum.
          refine (sum_f_R0_le_mono _ (fun k => _) n N hn).
          exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (hA k) (ps_power_nonneg C hC k n))
                   (pow_le t n ht)).
        * rewrite sum_square_swap. apply Rle_of_path. apply sum_eq. intros k _.
          unfold ps_partial. rewrite <- sum_f_R0_scal. apply sum_eq. intros n _. cring_paths.
      + apply sum_Rle. intros k _. apply Rmult_le_compat_l; [exact (hA k)|].
        exact (ps_power_trunc_le C hC t ht k N).
  Qed.

  (** Step 3 (iii): if [Σ_k A k ρ^k = F] and [t F ≤ ρ], then [S_N (t) ≤ ρ] for all [N]. *)
  Lemma ode_ps_partial_bound (t ρ F : R) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
      (hF : infinite_sum (fun k => A k * pow ρ k) F) (htF : t * F ≤ ρ)
    : forall N, ps_partial C N t ≤ ρ.
  Proof.
    intros N. induction N as [|N IH].
    - change (0 + C O * pow t 0 ≤ ρ). unfold C. rewrite ode_ps_coef_0.
      assert (e : 0 + 0 * pow t 0 = 0) by cring_paths. rewrite e. exact hρ.
    - refine (Rle_trans _ _ _ (ode_ps_partial_step t ht N) _).
      refine (Rle_trans _ (t * F) _ _ htF). apply Rmult_le_compat_l; [exact ht|].
      refine (Rle_trans _ (sum_f_R0 (fun k => A k * pow ρ k) N) _ _ _).
      + apply sum_Rle. intros k _. apply Rmult_le_compat_l; [exact (hA k)|].
        exact (pow_incr _ _ k (ps_partial_nonneg C hC t ht N) IH).
      + exact (sum_range_le_lim _ (fun k => Rmult_le_pos _ _ (hA k) (pow_le ρ k hρ)) F hF (S N)).
  Qed.

End Bound.

(** For the geometric majorant [A k = M / r^k], the partial sums of its formal solution at
    [τ = r / (4 M)] are at most [r / 2]: [ρ = r / 2], [F = Σ_k A k ρ^k = 2 M] and
    [τ F = ρ]. *)
Lemma ode_ps_geom_partial_le `{lem : ExcludedMiddle} `{ua : Univalence} (r M : R)
    (hr : 0 < r) (hM : 0 < M) (N : nat)
  : ps_partial (ode_ps_coef (fun k => M / pow r k)) N (r / (4 * M)) ≤ r / 2.
Proof.
  assert (hA0 : forall k, 0 ≤ M / pow r k).
  { intros k. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hM)
                       (Rlt_le_incl _ _ (Rinv_pos _ (pow_lt r k hr)))). }
  assert (hρ : Rabs (r / 2) < r) by (rewrite Rabs_right; linarith).
  pose proof (geom_majorant_sum r M (r / 2) hr hρ) as hF.
  assert (e : M * r / (r - r / 2) = 2 * M).
  { cfield_paths. split; intros p; linarith. }
  rewrite e in hF.
  assert (hτ : 0 < r / (4 * M)).
  { assert (h4 : 0 < 4 * M) by linarith. exact (Rmult_lt_0_compat _ _ hr (Rinv_pos _ h4)). }
  assert (htF : r / (4 * M) * (2 * M) ≤ r / 2).
  { apply Rle_of_path. cfield_paths. refine (_, (_, _)); intros p; linarith. }
  assert (h2 : 0 ≤ r / 2) by linarith.
  exact (ode_ps_partial_bound _ hA0 _ _ _ (Rlt_le_incl _ _ hτ) h2 hF htF N).
Qed.

(** The coefficients of the formal solution for [|a_k| r^k ≤ M] satisfy
    [|c n| τⁿ ≤ r / 2] at [τ = r / (4 M)]. *)
Theorem ode_ps_coef_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R)
    (r M : R) (hr : 0 < r) (hM : 0 < M) (ha : forall k, Rabs (a k) * pow r k ≤ M) (n : nat)
  : Rabs (ode_ps_coef a n) * pow (r / (4 * M)) n ≤ r / 2.
Proof.
  set (A := fun k => M / pow r k).
  pose proof (ps_majorises_geom a r M hr ha) as hA. fold A in hA.
  pose proof (ps_majorises_nonneg A a hA) as hA0.
  assert (hτ : 0 ≤ r / (4 * M)).
  { assert (h4 : 0 < 4 * M) by linarith.
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hr (Rinv_pos _ h4))). }
  refine (Rle_trans _ _ _ _ (ode_ps_geom_partial_le r M hr hM n)).
  refine (Rle_trans _ _ _ _ (sum_f_R0_term_le (fun k => ode_ps_coef A k * pow (r / (4 * M)) k)
            (fun k => Rmult_le_pos _ _ (ode_ps_coef_nonneg A hA0 k) (pow_le _ k hτ)) n n
            (leq_refl n))).
  apply Rmult_le_compat_r; [exact (pow_le _ n hτ)|].
  exact (ode_ps_coef_majorises A a hA n).
Qed.
