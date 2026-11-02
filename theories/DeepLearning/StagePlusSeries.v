(** The [S_m⁺] terms of [κ₂] in Lemma 14 of Soudry et al. have bounded
    partial sums. DeepLearning/StageGradBound bounds a point [n] of
    [S_m⁺] by [2e^{-xₙᵀq(t)}]. Here, while the levels [r ≤ Ms + 1] are
    at least [1]:

    - [xₙᵀq(t) ≥ Σ_{l<m} ln∘ˡ⁺¹ t + θₙ ln∘ᵐ⁺¹ t - Cₙ ln∘ᵐ⁺² t - Dₙ]
      with [θₙ = xₙᵀŵ_m > 1] ([plus_q_levels]), which keeps the
      earlier stages that DeepLearning/StageQLarge's [plus_q_lower]
      drops;
    - so [e^{-xₙᵀq(t)} ≤ e^{Dₙ} ∏_{r<m} (ln∘ʳ t)^{-1} (ln∘ᵐ t)^{-θₙ}
      (ln∘ᵐ⁺¹ t)^{Cₙ}] ([plus_exp_le]), the term of Lemma 16 with
      [ν_r = 1] for [r < m], [ν_m = θₙ] and [ν_{m+1} = -Cₙ];

    and Lemma 16's bound (Analysis/IteratedLogTerm's
    [iter_log_term_le], Analysis/IteratedLogSeries's
    [iter_ln_series_le]) sums it along [a + 1, a + 2, …]
    ([plus_series]). This is eq. 88's step (4).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eq. 88 (p. 32).

    Contents:
    1. The exponents [ν]
    2. A lower bound that keeps the earlier stages
    3. One point at one time
    4. The series
    5. Examples

    Layer: DeepLearning.
    Dependencies: DeepLearning StageQLarge, StageQPoint, StageMargins,
    StageH, StageResidual, StageChecks, StageBlocks, StageTildes,
    MaxMarginStages, LogisticSeparable; Analysis Exp, Ln, Rpower,
    IteratedLog, IteratedLogSeries, IteratedLogTerm, AbsoluteSeries;
    Topology InnerNorm; LinearAlgebra DotProduct, InnerProduct,
    EuclideanNorm; Algebra FreeModule; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy
    FinSets, Operations, Notations, DecField, RangeSum, Projective; HoTT
    Basics, Types, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations DecField RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct InnerProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp Ln Rpower IteratedLog IteratedLogSeries IteratedLogTerm
  AbsoluteSeries.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages StageTildes
  StageBlocks StageChecks StageMargins StageH StageResidual StageQPoint StageQLarge.

Local Open Scope hierarchy_scope.

(** * 1. The exponents [ν] *)

(** [ν_r = 1] for [r < m], [ν_m = θ] and [ν_r = -c] for [r > m]. *)
Fixpoint shift_nu (m : nat) (th c : R) (r : nat) : R :=
  match m with
  | O => match r with O => th | S _ => - c end
  | S m' => match r with O => 1 | S r' => shift_nu m' th c r' end
  end.

Lemma shift_nu_lt (m : nat) (th c : R) (r : nat) (h : (r < m)%nat) : shift_nu m th c r = 1.
Proof.
  revert r h. induction m as [|m IH]; intros r h.
  - destruct (not_lt_zero_r _ h).
  - destruct r as [|r]; [reflexivity |]. exact (IH r (leq_pred' h)).
Qed.

Lemma shift_nu_at (m : nat) (th c : R) : shift_nu m th c m = th.
Proof. induction m as [|m IH]; [reflexivity | exact IH]. Qed.

Lemma shift_nu_next (m : nat) (th c : R) : shift_nu m th c (S m) = - c.
Proof. induction m as [|m IH]; [reflexivity | exact IH]. Qed.

(** [∏_{r<n} e^{g_r} = e^{Σ_{r<n} g_r}]. *)
Lemma prod_range_exp (g : nat -> R) (n : nat)
  : prod_range (fun r => exp (g r)) n = exp (sum_range g n).
Proof.
  induction n as [|n IH].
  - exact (exp_0)^.
  - change (prod_range (fun r => exp (g r)) n * exp (g n) = exp (sum_range g n + g n)).
    rewrite exp_plus, IH. reflexivity.
Qed.

(** [∏_{r<n} (ln∘ʳ x)^{-ν_r} = e^{-Σ_{r<n} ν_r ln∘ʳ⁺¹ x}]. *)
Lemma iter_log_term_exp (nu : nat -> R) (n : nat) (x : R)
  : iter_log_term nu n x = exp (sum_range (fun r => - nu r * iter_ln (S r) x) n).
Proof. exact (prod_range_exp _ n). Qed.

Section Plus.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation nrm := (inner_norm (V := fvec (R := R) d) dot).
  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation hs := (h_stage X sep eta heta).
  Local Notation q := (q_stage X sep eta heta Ms).
  Local Notation Cc := (plus_coef X sep Ms).
  Local Notation Dh := (plus_shift X sep eta heta Ms).

  (** [ν] at a point [n] of [S_m⁺]: [θₙ = xₙᵀŵ_m] and [Cₙ]. *)
  Definition plus_nu (m : nat) (i : Fin N) : nat -> R := shift_nu m (dot (X i) (wh m)) (Cc m i).

  (** Lemma 16's bound for [ν], [m₀ = m] and [L = 1], times [2e^{Dₙ}]. *)
  Definition plus_series_bound (m : nat) (i : Fin N) (a : R) : R
    := 2 * exp (Dh i)
       * (Rpower (/ ((plus_nu m i m - 1) / 2
                     / (sum_range (fun j => Rabs (plus_nu m i (S m + j)%nat)) 1 + 1)))
            (sum_range (fun j => Rabs (plus_nu m i (S m + j)%nat)) 1)
          * (/ ((plus_nu m i m - 1) / 2) * Rpower (iter_ln m a) (- ((plus_nu m i m - 1) / 2)))).

  (** * 2. A lower bound that keeps the earlier stages *)

  (** Eq. 88 on [S_m⁺]: [xₙᵀq(t) ≥ Σ_{l<m} ln∘ˡ⁺¹ t + θₙ ln∘ᵐ⁺¹ t
      - Cₙ ln∘ᵐ⁺² t - Dₙ]. *)
  Theorem plus_q_levels (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_plus X sep m i = true) (t : R)
    (hx : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r t)
    : sum_range (fun l => iter_ln (S l) t) m + dot (X i) (wh m) * iter_ln (S m) t
      - Cc m i * iter_ln (S (S m)) t - Dh i ≤ dot (X i) (q t).
  Proof.
    rewrite (plus_q_margin X sep eta heta Ms m hm i e t).
    assert (hx' : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
      by (intros r hr; exact (hx r (leq_succ_r hr))).
    set (u := iter_ln (S (S m)) t).
    assert (h3 : Rabs (sum_range (fun q => iter_ln (S (S m + q)) t * dot (X i) (wh (S m + q)%nat))
                         (Ms - S m))
                 ≤ Cc m i * u).
    { refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) _).
      unfold plus_coef. rewrite sum_range_mult_r.
      apply sum_range_le. intros q0 hq.
      assert (hn : (S m + q0 < Ms)%nat).
      { pose proof (nat_add_l_strictly_monotone (S m) hq) as l.
        rewrite (nat_add_sub_r_cancel hm) in l. exact l. }
      assert (lv : iter_ln (S (S m) + q0) t ≤ iter_ln (S (S m)) t).
      { apply iter_ln_level_le. intros j hj.
        pose proof (hx j (leq_trans (leq_succ_l hj : (j <= S (S m + q0))%nat) (leq_succ_r hn))). linarith. }
      pose proof (hx (S (S m + q0)) (leq_succ_r hn)) as p.
      rewrite Rabs_mult, (Rabs_pos_eq (iter_ln (S (S m + q0)) t) ltac:(linarith)).
      assert (r : Rabs (dot (X i) (wh (S m + q0)%nat)) * u
                  = u * Rabs (dot (X i) (wh (S m + q0)%nat))) by ring_paths.
      rewrite r. apply Rmult_le_compat_r; [exact (Rabs_pos _) | exact lv]. }
    assert (h4 : Rabs (sum_range (fun l => dot (X i) (hs l t)) Ms) ≤ Dh i).
    { refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) _).
      unfold plus_shift. rewrite sum_range_mult_l.
      apply sum_range_le. intros l hl.
      refine (Rle_trans _ _ _ (inner_abs_le_norm dot _ _) _).
      apply Rmult_le_compat_l; [exact (inner_norm_nonneg dot _) |].
      apply h_stage_bounded. intros r hr. exact (hx' r (leq_trans hr (leq_succ_l hl))). }
    pose proof (Rle_abs (- sum_range (fun q => iter_ln (S (S m + q)) t
                                               * dot (X i) (wh (S m + q)%nat)) (Ms - S m)))
      as h3'.
    pose proof (Rle_abs (- sum_range (fun l => dot (X i) (hs l t)) Ms)) as h4'.
    rewrite Rabs_Ropp in h3', h4'.
    linarith.
  Qed.

  (** * 3. One point at one time *)

  (** [e^{-xₙᵀq(t)} ≤ e^{Dₙ} ∏_{r ≤ m+1} (ln∘ʳ t)^{-ν_r}]. *)
  Theorem plus_exp_le (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_plus X sep m i = true) (t : R)
    (hx : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r t)
    : exp (- dot (X i) (q t)) ≤ exp (Dh i) * iter_log_term (plus_nu m i) (S m + 1)%nat t.
  Proof.
    pose proof (plus_q_levels m hm i e t hx) as k.
    rewrite iter_log_term_exp, <- exp_plus. apply exp_le.
    rewrite (nat_add_comm (S m) 1).
    assert (sp : sum_range (fun r => - plus_nu m i r * iter_ln (S r) t) (1 + S m)
                 = sum_range (fun r => - plus_nu m i r * iter_ln (S r) t) m
                   + - plus_nu m i m * iter_ln (S m) t
                   + - plus_nu m i (S m) * iter_ln (S (S m)) t) by reflexivity.
    rewrite sp. unfold plus_nu. rewrite shift_nu_at, shift_nu_next.
    assert (z : sum_range (fun r => - shift_nu m (dot (X i) (wh m)) (Cc m i) r * iter_ln (S r) t) m
                + sum_range (fun l => iter_ln (S l) t) m = 0).
    { rewrite <- sum_range_plus. apply sum_range_zeros. intros j hj.
      rewrite (shift_nu_lt m _ _ j hj). ring_paths. }
    assert (r : - - Cc m i * iter_ln (S (S m)) t = Cc m i * iter_ln (S (S m)) t) by ring_paths.
    rewrite r. linarith.
  Qed.

  (** * 4. The series *)

  (** Along [a + 1, a + 2, …] from [a] with its levels [r ≤ Ms + 1] at
      least [1], the partial sums of a point's term [2e^{-xₙᵀq(t)}]
      are at most [plus_series_bound]. *)
  Theorem plus_series (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_plus X sep m i = true) (a : R)
    (ha : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r a) (T : nat)
    : sum_range (fun t => 2 * exp (- dot (X i) (q (a + INR (S t))))) T
      ≤ plus_series_bound m i a.
  Proof.
    assert (lv : forall t r, (r <= S Ms)%nat -> 1 ≤ iter_ln r (a + INR (S t))).
    { intros t r hr. pose proof (INR_nonneg (S t)).
      pose proof (iter_ln_mono (S Ms) a (a + INR (S t)) ha ltac:(linarith) r hr). pose proof (ha r hr).
      linarith. }
    assert (h1 : forall r, (r < m)%nat -> plus_nu m i r = 1)
      by (intros r hr; exact (shift_nu_lt m _ _ r hr)).
    assert (hth : 1 < plus_nu m i m)
      by (unfold plus_nu; rewrite shift_nu_at; exact (snd (plus_margin X sep m i e))).
    assert (lvm : forall t r, (r <= m + 1)%nat -> 1 ≤ iter_ln r (a + INR (S t))).
    { intros t r hr. apply (lv t r). rewrite nat_add_comm in hr. exact (leq_trans hr (leq_succ_r hm)). }
    set (K := Rpower (/ ((plus_nu m i m - 1) / 2
                         / (sum_range (fun j => Rabs (plus_nu m i (S m + j)%nat)) 1 + 1)))
                (sum_range (fun j => Rabs (plus_nu m i (S m + j)%nat)) 1)).
    set (eps := (plus_nu m i m - 1) / 2).
    assert (e0 : 0 < eps)
      by (unfold eps; apply Rmult_lt_0_compat; [linarith | apply Rinv_pos; exact Rlt_0_2]).
    assert (pt : forall t, 2 * exp (- dot (X i) (q (a + INR (S t))))
                 ≤ (2 * exp (Dh i) * K)
                   * (/ iter_ln_prod m (a + INR (S t))
                      * Rpower (iter_ln m (a + INR (S t))) (- (1 + eps)))).
    { intro t.
      pose proof (plus_exp_le m hm i e (a + INR (S t)) (lv t)) as p.
      pose proof (iter_log_term_le (plus_nu m i) m 1 h1 hth (a + INR (S t)) (lvm t)) as p'.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (Dh i))) p') as p''.
      assert (r : 2 * exp (Dh i) * K * (/ iter_ln_prod m (a + INR (S t))
                                        * Rpower (iter_ln m (a + INR (S t))) (- (1 + eps)))
                  = 2 * (exp (Dh i) * (K * (/ iter_ln_prod m (a + INR (S t))
                                            * Rpower (iter_ln m (a + INR (S t))) (- (1 + eps))))))
        by ring_paths.
      rewrite r. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ Rlt_0_2) |].
      exact (Rle_trans _ _ _ p p''). }
    refine (Rle_trans _ _ _ (sum_range_le _ _ T (fun t _ => pt t)) _).
    rewrite <- sum_range_mult_l.
    assert (c0 : 0 ≤ 2 * exp (Dh i) * K).
    { apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rlt_le_incl _ _ Rlt_0_2) |] |].
      - exact (Rlt_le_incl _ _ (exp_pos _)).
      - exact (Rlt_le_incl _ _ (Rpower_pos _ _)). }
    pose proof (iter_ln_series_le m eps e0 a
                  (fun r hr => ha r (leq_trans hr (leq_trans (leq_succ_l hm) (leq_succ_r (leq_refl Ms)))))
                  T) as s.
    pose proof (Rmult_le_compat_l _ _ _ c0 s) as s'.
    unfold plus_series_bound. fold K eps.
    assert (r : 2 * exp (Dh i) * (K * (/ eps * Rpower (iter_ln m a) (- eps)))
                = 2 * exp (Dh i) * K * (/ eps * Rpower (iter_ln m a) (- eps))) by ring_paths.
    rewrite r. exact s'.
  Qed.

End Plus.

(** * 5. Examples *)

(** With one earlier stage, [ν_0 = 1]. *)
Example shift_nu_before (th c : R) : shift_nu 1 th c 0 = 1 := idpath.

(** With no earlier stage, [ν = (θ, -c, -c, …)]. *)
Example shift_nu_zero (th c : R) : (shift_nu 0 th c 0, shift_nu 0 th c 2) = (th, - c) := idpath.

Section Examples.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** At the first stage, [ν_0 = θₙ = xₙᵀŵ_0]. *)
  Example plus_nu_first (Ms : nat) (i : Fin N)
    : plus_nu X sep Ms 0 i 0 = dot (X i) (st_wh X (mm_stage X sep 0)) := idpath.

  (** [plus_series_bound] unfolds to [2e^{Dₙ}] times Lemma 16's constant. *)
  Example plus_series_bound_unfold (Ms m : nat) (i : Fin N) (a : R)
    : plus_series_bound X sep eta heta Ms m i a
      = 2 * exp (plus_shift X sep eta heta Ms i)
        * (Rpower (/ ((plus_nu X sep Ms m i m - 1) / 2
                      / (sum_range (fun j => Rabs (plus_nu X sep Ms m i (S m + j)%nat)) 1 + 1)))
             (sum_range (fun j => Rabs (plus_nu X sep Ms m i (S m + j)%nat)) 1)
           * (/ ((plus_nu X sep Ms m i m - 1) / 2)
              * Rpower (iter_ln m a) (- ((plus_nu X sep Ms m i m - 1) / 2))))
    := idpath.

End Examples.
