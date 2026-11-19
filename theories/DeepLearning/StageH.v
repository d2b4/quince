(** The correction terms [h_m] and the factors [ψ_m] in the proof of
    Lemma 14 of Soudry et al. At stage [m] of the recursion
    (DeepLearning/MaxMarginStages; the paper's stage [m + 1]) eq. 81 is

    [h_m(t) = w̃_m + Σ_{j<m} w̌_{m,j} / ∏_{r=j+1}^{m} ln∘ʳ t]

    ([h_stage]), with [w̃_m] of DeepLearning/StageTildes and [w̌_{m,j}]
    ([w_check m j], the paper's [w̌_{j+1,m+1}]) of DeepLearning/StageChecks.
    The bounds hold for any vectors in place of [w̃_m] and [w̌_{m,j}]
    ([h_comb]): while the levels [r ≤ m] at [t] are at least [1], each
    coefficient lies in [(0, 1]], so [‖h_m(t)‖ ≤ ‖w̃_m‖ + Σ_j ‖w̌_{m,j}‖]
    (eq. 84, [h_comb_norm]); each coefficient decreases from [t] to
    [t + 1] by at most [(m - j)/(∏_{r≤m} ln∘ʳ t · ln∘ᵐ t)]
    (Analysis/IteratedLogRecipStep), so
    [‖h_m(t+1) - h_m(t)‖ ≤ C'/(∏_{r≤m} ln∘ʳ t · ln∘ᵐ t)]
    ([h_comb_step]), and these increments have bounded partial sums
    ([h_comb_step_series]). This is eq. 85 with the forward increment
    [h_m(t+1) - h_m(t)] in place of the derivative [ḣ_m(t)] that eq. 85
    bounds by [C'_h / (t (∏_{r=1}^{m-2} log∘ʳ t) (log∘(m-1) t)²)]; the
    denominators agree after the shift of stage, and the file has no
    derivative of [h_m].

    Eq. 91's [ψ_m] is [exp] of minus a double sum of terms
    [⟨xₙ, w̌_{k,l}⟩ / ∏_{r=k}^{l-1} log∘ʳ t] with [k < m] (paper's
    indices); each product has a level [r ≤ m - 1] as a factor, so
    each reciprocal is at most [1/log∘ᵐ⁻¹ t], and
    [exp(-C/log∘ᵐ⁻¹ t) ≤ ψ_m(t) ≤ exp(C/log∘ᵐ⁻¹ t)] ([psi_bounds],
    [psi_stage_bounds]). The lower bound is eq. 92's, with the constant
    [C = Σ |⟨xₙ, w̌_{k,l}⟩|] in place of [M maxₙ ‖xₙ‖ C_h]. Eq. 92's
    upper bound [ψ_m ≤ 1] would need the double sum to be nonnegative,
    which p. 33 does not justify; it is not claimed here.

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 81 and 84-85 (p. 31)
    and eqs. 90-92 (p. 33), which the paper states without proof.

    Contents:
    1. The coefficients
    2. [h] for any vectors: eqs. 84-85
    3. The exponent of [ψ]: eq. 92
    4. At the stages
    5. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations DecField RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp Ln IteratedLog IteratedLogRecip IteratedLogRecipStep
  AbsoluteSeries.
From Quince.DeepLearning Require Import LogisticSeparable StageTildes StageChecks.

Local Open Scope hierarchy_scope.

(** * 1. The coefficients *)

(** [1/∏_{r=j+1}^{j+1+q} ln∘ʳ t ≤ 1/ln∘ᵐ t] for [j < m ≤ Mx], when the
    levels [r ≤ Mx] at [t] are at least [1] and [j + 1 + q ≤ Mx]: the
    product has [ln∘ʲ⁺¹ t ≥ ln∘ᵐ t] as a factor. *)
Lemma seg_recip_le_level `{lem : ExcludedMiddle} `{ua : Univalence}
    (Mx : nat) (t : R) (hx : forall r, (r <= Mx)%nat -> 1 ≤ iter_ln r t)
  (j q m : nat) (hq : (S j + S q <= S Mx)%nat) (hjm : (j < m)%nat) (hm : (m <= Mx)%nat)
  : 0 < / iter_ln_seg (S j) (S q) t /\ / iter_ln_seg (S j) (S q) t ≤ / iter_ln m t.
Proof.
  destruct (iter_ln_seg_recip_le_factor Mx t hx (S j) (S q) hq 0%nat (leq_succ (leq_zero_l q)))
    as [p f].
  rewrite nat_add_zero_r in f.
  split; [exact p |].
  assert (e : (S j + (m - S j) = m)%nat) by exact (nat_add_sub_r_cancel hjm).
  pose proof (iter_ln_level_le t (S j) (m - S j)) as lv. rewrite e in lv.
  assert (pos : forall i, (i < m)%nat -> 0 < iter_ln i t)
    by (intros i hi; pose proof (hx i (leq_trans (leq_succ_l hi) hm)); linarith).
  pose proof (lv pos) as l.
  pose proof (hx m hm) as m1.
  pose proof (Rinv_le_contravar (iter_ln m t) _ ltac:(linarith) l). linarith.
Qed.

(** [1/∏_{r=j+1}^{m} ln∘ʳ t], the coefficient of [w̌_{m,j}] in [h_m]. *)
Definition h_coef `{lem : ExcludedMiddle} `{ua : Univalence}
    (m j : nat) (t : R) : R := / iter_ln_seg (S j) (m - j) t.

(** [0 < h_coef m j t ≤ 1] for [j < m]. *)
Lemma h_coef_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat) (t : R) (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
  (j : nat) (hj : (j < m)%nat)
  : 0 < h_coef m j t /\ h_coef m j t ≤ 1.
Proof.
  destruct m as [|m]; [destruct (not_lt_zero_r _ hj) |].
  assert (hj' : (j <= m)%nat) by exact (leq_pred' hj).
  unfold h_coef. rewrite (nat_sub_succ_l m j hj').
  assert (e : (j + (m - j) = m)%nat) by exact (nat_add_sub_r_cancel hj').
  assert (hq : (S j + S (m - j) <= S (S m))%nat)
    by (rewrite nat_add_succ_r; change (S (S (j + (m - j))) <= S (S m))%nat; rewrite e;
        exact (leq_refl _)).
  destruct (seg_recip_le_level (S m) t hx j (m - j) (S m) hq hj (leq_refl _)) as [p l].
  pose proof (hx (S m) (leq_refl _)) as m1.
  pose proof (Rinv_le_contravar _ _ Rlt_0_1 m1) as i. rewrite decfield_inv_one in i.
  split; [exact p | linarith].
Qed.

(** [|h_coef m j (t+1) - h_coef m j t| ≤ (m - j)/(∏_{r≤m} ln∘ʳ t · ln∘ᵐ t)]
    for [j < m]: eq. 85's bound for one coefficient, as a forward
    increment where eq. 85 bounds a derivative. *)
Lemma h_coef_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat) (t : R) (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
  (j : nat) (hj : (j < m)%nat)
  : Rabs (h_coef m j (t + 1) - h_coef m j t)
    ≤ INR (m - j) / (iter_ln_prod (S m) t * iter_ln m t).
Proof.
  destruct m as [|m]; [destruct (not_lt_zero_r _ hj) |].
  assert (hj' : (j <= m)%nat) by exact (leq_pred' hj).
  unfold h_coef. rewrite (nat_sub_succ_l m j hj').
  assert (e : (j + (m - j) = m)%nat) by exact (nat_add_sub_r_cancel hj').
  pose proof (iter_ln_seg_recip_abs (S m) t hx (S j) (m - j)) as a.
  rewrite nat_add_succ_r in a.
  change (S j + (m - j))%nat with (S (j + (m - j))) in a.
  change (S j + (m - j))%nat with (S (j + (m - j))) in a.
  rewrite e in a. exact (a (leq_refl _)).
Qed.

(** * 2. [h] for any vectors: eqs. 84-85 *)

Section HComb.

  Context `{Funext} {d : nat}.

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation vec := (fvec (R := R) d).
  Local Notation nrm := (inner_norm (V := vec) dot).

  (** [Σ_{j<n} h_coef m j t · w_j]. *)
  Fixpoint h_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (m n : nat) (w : nat -> vec) (t : R) : vec
    := match n with
       | O => 0
       | S n' => h_sum m n' w t + scalar (h_coef m n' t) (w n')
       end.

  (** Eq. 81 for any vectors: [w₀ + Σ_{j<m} w_j / ∏_{r=j+1}^{m} ln∘ʳ t]. *)
  Definition h_comb `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w0 : vec) (w : nat -> vec) (t : R) : vec := w0 + h_sum m m w t.

  Lemma h_sum_norm `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (w : nat -> vec) (t : R)
    (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t) (n : nat) (hn : (n <= m)%nat)
    : nrm (h_sum m n w t) ≤ sum_range (fun j => nrm (w j)) n.
  Proof.
    induction n as [|n IH].
    - change (nrm 0 ≤ 0). rewrite (inner_norm_zero dot). exact (Rle_refl _).
    - pose proof (IH (leq_succ_l hn)) as i.
      destruct (h_coef_bounds m t hx n hn) as [c0 c1].
      pose proof (inner_norm_triangle dot (h_sum m n w t) (scalar (h_coef m n t) (w n))) as tr.
      rewrite (inner_norm_scalar dot), (Rabs_pos_eq _ (Rlt_le_incl _ _ c0)) in tr.
      pose proof (inner_norm_nonneg dot (w n)) as w0.
      pose proof (Rmult_le_compat_r _ _ _ w0 c1) as s. rewrite Rmult_1_l in s.
      change (nrm (h_sum m n w t + scalar (h_coef m n t) (w n))
              ≤ sum_range (fun j => nrm (w j)) n + nrm (w n)).
      linarith.
  Qed.

  (** Eq. 84: [‖h(t)‖ ≤ ‖w₀‖ + Σ_{j<m} ‖w_j‖]. *)
  Theorem h_comb_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w0 : vec) (w : nat -> vec) (t : R)
    (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
    : nrm (h_comb m w0 w t) ≤ nrm w0 + sum_range (fun j => nrm (w j)) m.
  Proof.
    pose proof (inner_norm_triangle dot w0 (h_sum m m w t)) as tr.
    pose proof (h_sum_norm m w t hx m (leq_refl _)) as s.
    unfold h_comb. linarith.
  Qed.

  Lemma h_sum_diff `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (w : nat -> vec) (t : R)
    (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t) (n : nat) (hn : (n <= m)%nat)
    : nrm (h_sum m n w (t + 1) - h_sum m n w t)
      ≤ sum_range (fun j => INR (m - j) * nrm (w j)) n
        * / (iter_ln_prod (S m) t * iter_ln m t).
  Proof.
    induction n as [|n IH].
    - assert (e : h_sum m 0 w (t + 1) - h_sum m 0 w t = 0)
        by (apply path_forall; intro k; change (0 + - 0 = (0 : R)); cring_paths).
      rewrite e, (inner_norm_zero dot). change (0 ≤ 0 * / (iter_ln_prod (S m) t * iter_ln m t)).
      apply Rle_of_eq. cring_paths.
    - pose proof (IH (leq_succ_l hn)) as i.
      set (a := h_coef m n (t + 1)). set (b := h_coef m n t).
      assert (e : h_sum m (S n) w (t + 1) - h_sum m (S n) w t
                  = (h_sum m n w (t + 1) - h_sum m n w t) + scalar (a - b) (w n)).
      { apply path_forall; intro k.
        change (h_sum m n w (t + 1) k + a * w n k + - (h_sum m n w t k + b * w n k)
                = h_sum m n w (t + 1) k + - h_sum m n w t k + (a + - b) * w n k).
        cring_paths. }
      rewrite e.
      pose proof (inner_norm_triangle dot (h_sum m n w (t + 1) - h_sum m n w t)
                    (scalar (a - b) (w n))) as tr.
      rewrite (inner_norm_scalar dot) in tr.
      pose proof (h_coef_step m t hx n hn) as st.
      pose proof (inner_norm_nonneg dot (w n)) as w0.
      pose proof (Rmult_le_compat_r _ _ _ w0 st) as s.
      set (D := / (iter_ln_prod (S m) t * iter_ln m t)) in *.
      set (S0 := sum_range (fun j => INR (m - j) * nrm (w j)) n) in *.
      assert (e2 : (S0 + INR (m - n) * nrm (w n)) * D = S0 * D + INR (m - n) * D * nrm (w n))
        by cring_paths.
      change (nrm (h_sum m n w (t + 1) - h_sum m n w t + scalar (a - b) (w n))
              ≤ (S0 + INR (m - n) * nrm (w n)) * D).
      rewrite e2. linarith.
  Qed.

  (** Eq. 84's companion: [‖h(t+1) - h(t)‖ ≤ C'/(∏_{r≤m} ln∘ʳ t · ln∘ᵐ t)]
      with [C' = Σ_{j<m} (m - j) ‖w_j‖]: eq. 85 at the paper's stage
      [m + 1], for the forward increment where eq. 85 bounds the
      derivative [ḣ]. *)
  Theorem h_comb_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w0 : vec) (w : nat -> vec) (t : R)
    (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
    : nrm (h_comb m w0 w (t + 1) - h_comb m w0 w t)
      ≤ sum_range (fun j => INR (m - j) * nrm (w j)) m
        * / (iter_ln_prod (S m) t * iter_ln m t).
  Proof.
    assert (e : h_comb m w0 w (t + 1) - h_comb m w0 w t = h_sum m m w (t + 1) - h_sum m m w t).
    { apply path_forall; intro k.
      change (w0 k + h_sum m m w (t + 1) k + - (w0 k + h_sum m m w t k)
              = h_sum m m w (t + 1) k + - h_sum m m w t k).
      cring_paths. }
    rewrite e. exact (h_sum_diff m w t hx m (leq_refl _)).
  Qed.

  (** The increments of [h] along [a + 1, a + 2, …] have partial sums at
      most [C'/ln∘ᵐ a], by Lemma 16's series (Analysis/IteratedLogRecipStep). *)
  Theorem h_comb_step_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w0 : vec) (w : nat -> vec) (a : R)
    (ha : forall r, (r <= m)%nat -> 1 ≤ iter_ln r a) (T : nat)
    : sum_range (fun t => nrm (h_comb m w0 w (a + INR (S t) + 1) - h_comb m w0 w (a + INR (S t))))
        T
      ≤ sum_range (fun j => INR (m - j) * nrm (w j)) m * / iter_ln m a.
  Proof.
    set (C := sum_range (fun j => INR (m - j) * nrm (w j)) m).
    assert (C0 : 0 ≤ C).
    { apply sum_range_nonneg. intros j _.
      apply Rmult_le_pos; [exact (INR_nonneg _) | exact (inner_norm_nonneg dot (w j))]. }
    pose proof (iter_ln_level_series m a ha T) as s.
    pose proof (Rmult_le_compat_l _ _ _ C0 s) as s2.
    rewrite sum_range_mult_l in s2.
    refine (Rle_trans _ _ _ (sum_range_le _ _ T _) s2).
    intros t _.
    apply h_comb_step. intros r hr. pose proof (ha r hr). pose proof (INR_S_pos t).
    pose proof (iter_ln_mono m a (a + INR (S t)) ha ltac:(linarith) r hr). linarith.
  Qed.

End HComb.

(** * 3. The exponent of [ψ]: eq. 92 *)

(** [Σ_{j<m} Σ_{q<K_j} c_{j,q} / ∏_{r=j+1}^{j+1+q} ln∘ʳ t]: eq. 91's
    double sum, at the paper's stage [m + 1], with [k = j + 1] and
    [l = j + 2 + q]. *)
Definition psi_exponent `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat) (K : nat -> nat) (c : nat -> nat -> R) (t : R) : R
  := sum_range (fun j => sum_range (fun q => c j q * / iter_ln_seg (S j) (S q) t) (K j)) m.

(** [|Σ_{j<m} Σ_{q<K_j} c_{j,q} / ∏ ln∘ʳ t| ≤ Σ |c_{j,q}| / ln∘ᵐ t]. *)
Lemma psi_exponent_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (Mx : nat) (t : R) (hx : forall r, (r <= Mx)%nat -> 1 ≤ iter_ln r t)
  (m : nat) (hm : (m <= Mx)%nat) (K : nat -> nat)
  (hK : forall j, (j < m)%nat -> (j + K j <= Mx)%nat) (c : nat -> nat -> R)
  : Rabs (psi_exponent m K c t)
    ≤ sum_range (fun j => sum_range (fun q => Rabs (c j q)) (K j)) m * / iter_ln m t.
Proof.
  refine (Rle_trans _ _ _ (Rabs_sum_range_le _ m) _).
  rewrite sum_range_mult_r.
  apply sum_range_le. intros j hj.
  refine (Rle_trans _ _ _ (Rabs_sum_range_le _ (K j)) _).
  rewrite sum_range_mult_r.
  apply sum_range_le. intros q hq.
  assert (hq' : (S j + S q <= S Mx)%nat).
  { rewrite nat_add_succ_r. apply leq_succ. change (S (j + q) <= Mx)%nat.
    exact (leq_trans (nat_add_l_strictly_monotone j hq) (hK j hj)). }
  destruct (seg_recip_le_level Mx t hx j q m hq' hj hm) as [p l].
  rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ p)).
  apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact l].
Qed.

(** Eq. 92, both ways: [exp(-B) ≤ exp(-Σ) ≤ exp(B)] with
    [B = Σ |c_{j,q}| / ln∘ᵐ t]. *)
Theorem psi_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (Mx : nat) (t : R) (hx : forall r, (r <= Mx)%nat -> 1 ≤ iter_ln r t)
  (m : nat) (hm : (m <= Mx)%nat) (K : nat -> nat)
  (hK : forall j, (j < m)%nat -> (j + K j <= Mx)%nat) (c : nat -> nat -> R)
  : exp (- (sum_range (fun j => sum_range (fun q => Rabs (c j q)) (K j)) m * / iter_ln m t))
      ≤ exp (- psi_exponent m K c t)
    /\ exp (- psi_exponent m K c t)
      ≤ exp (sum_range (fun j => sum_range (fun q => Rabs (c j q)) (K j)) m * / iter_ln m t).
Proof.
  pose proof (psi_exponent_abs Mx t hx m hm K hK c) as a.
  set (x := psi_exponent m K c t) in *.
  set (B := sum_range (fun j => sum_range (fun q => Rabs (c j q)) (K j)) m * / iter_ln m t) in *.
  pose proof (Rle_abs x) as u. pose proof (Rle_abs (- x)) as v. rewrite Rabs_Ropp in v.
  split; apply exp_le; linarith.
Qed.

(** * 4. At the stages *)

Section Stages.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation nrm := (inner_norm (V := fvec (R := R) d) dot).
  Local Notation wt := (w_tilde X sep eta heta).
  Local Notation wc := (w_check X sep eta heta).

  (** Eq. 81: [h_m(t) = w̃_m + Σ_{j<m} w̌_{m,j} / ∏_{r=j+1}^{m} ln∘ʳ t]. *)
  Definition h_stage `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (t : R) : fvec (R := R) d := h_comb m (wt m) (wc m) t.

  (** Eq. 84. *)
  Theorem h_stage_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (t : R) (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
    : nrm (h_stage m t) ≤ nrm (wt m) + sum_range (fun j => nrm (wc m j)) m.
  Proof. exact (h_comb_norm m (wt m) (wc m) t hx). Qed.

  (** Eq. 85, for the forward increment in place of the derivative. *)
  Theorem h_stage_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (t : R) (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
    : nrm (h_stage m (t + 1) - h_stage m t)
      ≤ sum_range (fun j => INR (m - j) * nrm (wc m j)) m
        * / (iter_ln_prod (S m) t * iter_ln m t).
  Proof. exact (h_comb_step m (wt m) (wc m) t hx). Qed.

  (** Eq. 85's bound, for the forward increment, is summable. *)
  Theorem h_stage_step_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (a : R) (ha : forall r, (r <= m)%nat -> 1 ≤ iter_ln r a)
    (T : nat)
    : sum_range (fun t => nrm (h_stage m (a + INR (S t) + 1) - h_stage m (a + INR (S t)))) T
      ≤ sum_range (fun j => INR (m - j) * nrm (wc m j)) m * / iter_ln m a.
  Proof. exact (h_comb_step_series m (wt m) (wc m) a ha T). Qed.

  (** Eq. 91 at the point [xᵢ] and the paper's stage [m + 1], with the
      stages [l < Ms]: the terms [⟨xᵢ, w̌_{l,j}⟩ / ∏_{r=j+1}^{l} ln∘ʳ t],
      [j < m], [j < l < Ms]. *)
  Definition psi_stage `{lem : ExcludedMiddle} `{ua : Univalence}
      (Ms m : nat) (i : Fin N) (t : R) : R
    := exp (- psi_exponent m (fun j => (Ms - S j)%nat)
                (fun j q => dot (X i) (wc (S j + q)%nat j)) t).

  (** Eq. 92, with [C = Σ |⟨xᵢ, w̌_{l,j}⟩|] and both bounds two-sided. *)
  Theorem psi_stage_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (Mx Ms m : nat) (i : Fin N) (t : R)
    (hx : forall r, (r <= Mx)%nat -> 1 ≤ iter_ln r t) (hm : (m <= Mx)%nat)
    (hMs : (Ms <= S Mx)%nat)
    : exp (- (sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                                  (Ms - S j)%nat) m * / iter_ln m t))
        ≤ psi_stage Ms m i t
      /\ psi_stage Ms m i t
        ≤ exp (sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                                   (Ms - S j)%nat) m * / iter_ln m t).
  Proof.
    apply (psi_bounds Mx t hx m hm).
    intros j hj.
    assert (jM : (j <= Mx)%nat) by exact (leq_trans (leq_succ_l hj) hm).
    pose proof (nat_add_l_monotone j (nat_sub_monotone_l (S j) hMs)) as l.
    change (S Mx - S j)%nat with (Mx - j)%nat in l.
    rewrite (nat_add_sub_r_cancel jM) in l. exact l.
  Qed.

End Stages.

(** * 5. Examples *)

Example h_coef_two_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : h_coef 2 0 t = / (1 * ln t * ln (ln t)) := idpath.

Example psi_exponent_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (K : nat -> nat) (c : nat -> nat -> R) (t : R)
  : psi_exponent 1 K c t
    = 0 + sum_range (fun q => c 0%nat q * / iter_ln_seg 1 (S q) t) (K 0%nat) := idpath.

Section HExamples.

  Context `{Funext} {d : nat}.

  Example h_comb_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (w0 : fvec (R := R) d) (w : nat -> fvec (R := R) d) (t : R)
    : h_comb 1 w0 w t = w0 + (0 + scalar (/ (1 * ln t)) (w 0%nat)) := idpath.

End HExamples.
