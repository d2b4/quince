(** The frame of Lemma 14 of Soudry et al.: the residual
    [r(t) = w(t) - q(t)] (eq. 79) of the gradient-descent iterates [w(t)]
    against

    [q(τ) = Σ_{m<M} (ŵ_m ln∘ᵐ⁺¹ τ + h_m(τ))]

    (eq. 80, [q_stage]), with [ŵ_m] the max-margin vector of stage [m]
    (DeepLearning/MaxMarginStages; the paper's stage [m + 1]) and [h_m]
    of eq. 81 (DeepLearning/StageH). The paper's derivative [q̇] (eq. 83)
    is [q_lin + h_inc]: [q_lin(τ) = Σ_m ŵ_m / ∏_{r≤m} ln∘ʳ τ], and
    [h_inc(τ) = Σ_m (h_m(τ+1) - h_m(τ))] takes [ḣ_m] to be the increment
    itself, so that eq. 82's error is only that of the [ln∘ᵐ⁺¹] terms:
    [‖q(τ+1) - q(τ) - q̇(τ)‖ ≤ C_q/τ²] ([q_step_err]), by
    Analysis/IteratedLogStep and IteratedLogError.

    Eq. 86 is [stage_res_step]. With eq. 87's first term and eq. 82
    bounded by Cauchy-Schwarz,

    [⟨r(t+1) - r(t), r(t)⟩ ≤ G(t) + κ₁(t) ‖r(t)‖]

    ([stage_res_inner_le]), where
    [G(t) = ⟨-∇L(w(t))/L - q_lin(t), r(t)⟩] ([grad_part]) is the rest of
    eq. 87, which the second and third terms bound, and
    [κ₁(τ) = C_q/τ² + Σ_m ‖h_m(τ+1) - h_m(τ)‖] ([kappa1]) has bounded
    partial sums along [a + 1, a + 2, …] ([kappa1_series]), by eq. 85's
    series ([StageH.h_stage_step_series]). The step size is [1/L], the
    paper's [η]; [q] is built with any [η] for [w̃], which Lemma 14's
    assembly takes to be [1/L].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 79-87 (p. 31).

    Contents:
    1. Sums of vectors
    2. [q], [q̇] and eq. 82
    3. Eq. 86 and the first term of eq. 87
    4. [κ₁] summable
    5. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import GradientDescent.
From Quince.Analysis Require Import IteratedLog IteratedLogStep IteratedLogError.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk MaxMarginStages StageChecks StageH.

Local Open Scope hierarchy_scope.

(** * 1. Sums of vectors *)

Section VecSum.

  Context `{Funext} {d : nat}.

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation vec := (fvec (R := R) d).
  Local Notation nrm := (inner_norm (V := vec) dot).

  Lemma vec_sum_range_at (f : nat -> vec) (n : nat) (j : Fin d)
    : sum_range f n j = sum_range (fun m => f m j) n.
  Proof.
    induction n as [|n IH]; [reflexivity|].
    change (sum_range f n j + f n j = sum_range (fun m => f m j) n + f n j).
    rewrite IH. reflexivity.
  Qed.

  (** The triangle inequality over [Σ_{m<n}]. *)
  Lemma nrm_sum_range `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> vec) (n : nat)
    : nrm (sum_range f n) ≤ sum_range (fun m => nrm (f m)) n.
  Proof.
    induction n as [|n IH].
    - change (nrm 0 ≤ 0). rewrite (inner_norm_zero dot). exact (Rle_refl _).
    - pose proof (inner_norm_triangle dot (sum_range f n) (f n)).
      change (nrm (sum_range f n + f n) ≤ sum_range (fun m => nrm (f m)) n + nrm (f n)).
      linarith.
  Qed.

  (** [⟨u, v⟩ ≥ -‖u‖ ‖v‖]. *)
  Lemma dot_ge_neg_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : vec) : - (nrm u * nrm v) ≤ dot u v.
  Proof.
    pose proof (inner_abs_le_norm dot u v) as a.
    pose proof (Rle_abs (- dot u v)) as b. rewrite Rabs_Ropp in b. linarith.
  Qed.

  (** [Σ_{t<T} Σ_{m<M} f m t = Σ_{m<M} Σ_{t<T} f m t]. *)
  Lemma sum_range_swap `{ua : Univalence} (f : nat -> nat -> R) (M T : nat)
    : sum_range (fun t => sum_range (fun m => f m t) M) T
      = sum_range (fun m => sum_range (fun t => f m t) T) M.
  Proof.
    induction M as [|M IH].
    - exact (sum_range_zeros _ T (fun _ _ => idpath)).
    - change (sum_range (fun t => sum_range (fun m => f m t) M + f M t) T
              = sum_range (fun m => sum_range (fun t => f m t) T) M + sum_range (fun t => f M t) T).
      rewrite <- IH. apply sum_range_plus.
  Qed.

End VecSum.

(** * 2. [q], [q̇] and eq. 82 *)

Section Frame.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (dl : R -> R) (L : R) (w0 : fvec (R := R) d) (Ms : nat).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation vec := (fvec (R := R) d).
  Local Notation nrm := (inner_norm (V := vec) dot).
  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation hs := (h_stage X sep eta heta).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).

  (** Eq. 80, over the stages [m < Ms]. *)
  Definition q_stage `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : vec
    := sum_range (fun m => scalar (iter_ln (S m) t) (wh m) + hs m t) Ms.

  (** The first part of eq. 83: [Σ_m ŵ_m / ∏_{r≤m} ln∘ʳ τ]. *)
  Definition q_lin `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : vec
    := sum_range (fun m => scalar (/ iter_ln_prod (S m) t) (wh m)) Ms.

  (** The second part of eq. 83, [ḣ_m] taken as the increment. *)
  Definition h_inc `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : vec := sum_range (fun m => hs m (t + 1) - hs m t) Ms.

  (** Eq. 82's constant. *)
  Definition q_const `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := sum_range (fun m => step_const (S m) * nrm (wh m)) Ms.

  (** Eq. 79. *)
  Definition stage_res `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) : vec := w t - q_stage (INR t).

  Lemma q_err_eq `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : q_stage (t + 1) - q_stage t - (q_lin t + h_inc t)
      = sum_range (fun m => scalar (iter_ln (S m) (t + 1) - iter_ln (S m) t
                                    - / iter_ln_prod (S m) t) (wh m)) Ms.
  Proof.
    apply path_forall; intro j.
    change (q_stage (t + 1) j + - q_stage t j + - (q_lin t j + h_inc t j)
            = sum_range (fun m => scalar (iter_ln (S m) (t + 1) - iter_ln (S m) t
                                          - / iter_ln_prod (S m) t) (wh m)) Ms j).
    unfold q_stage, q_lin, h_inc. rewrite !vec_sum_range_at.
    induction Ms as [|n IH]; [change (0 + - 0 + - (0 + 0) = (0 : R)); cring_paths|].
    change (sum_range (fun m => (scalar (iter_ln (S m) (t + 1)) (wh m) + hs m (t + 1)) j) n
              + (iter_ln (S n) (t + 1) * wh n j + hs n (t + 1) j)
            + - (sum_range (fun m => (scalar (iter_ln (S m) t) (wh m) + hs m t) j) n
                 + (iter_ln (S n) t * wh n j + hs n t j))
            + - (sum_range (fun m => scalar (/ iter_ln_prod (S m) t) (wh m) j) n
                   + / iter_ln_prod (S n) t * wh n j
                 + (sum_range (fun m => (hs m (t + 1) - hs m t) j) n
                    + (hs n (t + 1) j + - hs n t j)))
            = sum_range (fun m => scalar (iter_ln (S m) (t + 1) - iter_ln (S m) t
                                          - / iter_ln_prod (S m) t) (wh m) j) n
              + (iter_ln (S n) (t + 1) + - iter_ln (S n) t + - / iter_ln_prod (S n) t) * wh n j).
    rewrite <- IH. cring_paths.
  Qed.

  (** Eq. 82: [‖q(τ+1) - q(τ) - q̇(τ)‖ ≤ C_q/τ²] once the levels
      [r ≤ Ms] at [τ] are at least [1]. *)
  Theorem q_step_err `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : nrm (q_stage (t + 1) - q_stage t - (q_lin t + h_inc t)) ≤ q_const / (t * t).
  Proof.
    rewrite q_err_eq.
    refine (Rle_trans _ _ _ (nrm_sum_range _ Ms) _).
    unfold q_const. rewrite (sum_range_mult_r (/ (t * t))).
    apply sum_range_le. intros m hm.
    rewrite (inner_norm_scalar dot).
    pose proof (iter_ln_step_abs Ms t hx (S m) (leq_succ_r hm)) as e.
    pose proof (inner_norm_nonneg dot (wh m)) as n0.
    pose proof (Rmult_le_compat_r _ _ _ n0 e) as e2.
    assert (e3 : step_const (S m) / (t * t) * nrm (wh m)
                 = step_const (S m) * nrm (wh m) / (t * t)) by cring_paths.
    rewrite <- e3. exact e2.
  Qed.

  (** * 3. Eq. 86 and the first term of eq. 87 *)

  (** Eq. 86: [r(t+1) - r(t) = -∇L(w(t))/L - q̇(t) - (q(t+1) - q(t) - q̇(t))]. *)
  Theorem stage_res_step `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
    : stage_res (S t) - stage_res t
      = (scalar (- / L) (loss_grad X dl (w t)) - q_lin (INR t)) - h_inc (INR t)
        - (q_stage (INR t + 1) - q_stage (INR t) - (q_lin (INR t) + h_inc (INR t))).
  Proof.
    assert (e : INR (S t) = INR t + 1) by (change (1 + INR t = INR t + 1); cring_paths).
    unfold stage_res. rewrite e.
    apply path_forall; intro j.
    change (w t j + - (/ L * loss_grad X dl (w t) j) + - q_stage (INR t + 1) j
            + - (w t j + - q_stage (INR t) j)
            = - / L * loss_grad X dl (w t) j + - q_lin (INR t) j + - h_inc (INR t) j
              + - (q_stage (INR t + 1) j + - q_stage (INR t) j
                   + - (q_lin (INR t) j + h_inc (INR t) j))).
    cring_paths.
  Qed.

  (** The rest of eq. 87, bounded by its second and third terms. *)
  Definition grad_part `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : R
    := dot (scalar (- / L) (loss_grad X dl (w t)) - q_lin (INR t)) (stage_res t).

  (** [κ₁(τ) = C_q/τ² + Σ_m ‖h_m(τ+1) - h_m(τ)‖]. *)
  Definition kappa1 `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : R
    := q_const / (t * t) + sum_range (fun m => nrm (hs m (t + 1) - hs m t)) Ms.

  (** Eqs. 86-87 with eq. 82 and the first term of eq. 87 bounded:
      [⟨r(t+1) - r(t), r(t)⟩ ≤ G(t) + κ₁(t) ‖r(t)‖]. *)
  Theorem stage_res_inner_le `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
    (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r (INR t))
    : dot (stage_res (S t) - stage_res t) (stage_res t)
      ≤ grad_part t + kappa1 (INR t) * nrm (stage_res t).
  Proof.
    rewrite stage_res_step.
    set (r := stage_res t). set (g := scalar (- / L) (loss_grad X dl (w t)) - q_lin (INR t)).
    set (hi := h_inc (INR t)).
    set (E := q_stage (INR t + 1) - q_stage (INR t) - (q_lin (INR t) + h_inc (INR t))).
    assert (e : forall a b c : vec, dot (a - b - c) r = dot a r + - dot b r + - dot c r)
      by (intros a b c; rewrite !dot_plus_l, !dot_neg_l; reflexivity).
    rewrite e.
    pose proof (dot_ge_neg_norm hi r) as a1. pose proof (dot_ge_neg_norm E r) as a2.
    pose proof (inner_norm_nonneg dot r) as r0.
    pose proof (q_step_err (INR t) hx) as b2. change (nrm E ≤ q_const / (INR t * INR t)) in b2.
    pose proof (nrm_sum_range (fun m => hs m (INR t + 1) - hs m (INR t)) Ms) as b1.
    change (nrm hi ≤ sum_range (fun m => nrm (hs m (INR t + 1) - hs m (INR t))) Ms) in b1.
    pose proof (Rmult_le_compat_r _ _ _ r0 b1) as c1.
    pose proof (Rmult_le_compat_r _ _ _ r0 b2) as c2.
    unfold grad_part, kappa1. fold r g.
    set (S1 := sum_range (fun m => nrm (hs m (INR t + 1) - hs m (INR t))) Ms) in *.
    set (S2 := q_const / (INR t * INR t)) in *.
    assert (e2 : (S2 + S1) * nrm r = S2 * nrm r + S1 * nrm r) by cring_paths.
    rewrite e2.
    change (dot g r - dot hi r - dot E r ≤ dot g r + (S2 * nrm r + S1 * nrm r)). linarith.
  Qed.

  (** * 4. [κ₁] summable *)

  (** [Σ_{t<T} 1/(a + t + 1)² ≤ 1/a] for [a ≥ 1]. *)
  Lemma inv_sq_series `{lem : ExcludedMiddle} `{ua : Univalence} (a : R) (ha : 1 ≤ a) (T : nat)
    : sum_range (fun t => / ((a + INR (S t)) * (a + INR (S t)))) T ≤ / a - / (a + INR T).
  Proof.
    induction T as [|T IH].
    - change (0 ≤ / a - / (a + 0)). rewrite Rplus_0_r. apply Rle_of_eq. cring_paths.
    - change (sum_range (fun t => / ((a + INR (S t)) * (a + INR (S t)))) T
                + / ((a + (1 + INR T)) * (a + (1 + INR T)))
              ≤ / a - / (a + (1 + INR T))).
      set (b := a + INR T) in *. pose proof (INR_nonneg T).
      assert (e1 : a + (1 + INR T) = b + 1) by (unfold b; cring_paths). rewrite e1.
      assert (b0 : 0 < b) by linarith. assert (b1 : 0 < b + 1) by linarith.
      assert (e2 : / b - / (b + 1) = / (b * (b + 1))).
      { cfield_paths. repeat split; positivity. }
      assert (le : b * (b + 1) ≤ (b + 1) * (b + 1)) by (apply Rmult_le_compat_r; linarith).
      pose proof (Rinv_le_contravar _ _ (Rmult_lt_0_compat _ _ b0 b1) le) as q.
      linarith.
  Qed.

  (** [κ₁] along [a + 1, a + 2, …] has bounded partial sums. *)
  Theorem kappa1_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R) (ha : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r a) (T : nat)
    : sum_range (fun t => kappa1 (a + INR (S t))) T
      ≤ q_const * / a
        + sum_range (fun m => sum_range (fun j => INR (m - j) * nrm (w_check X sep eta heta m j)) m
                              * / iter_ln m a) Ms.
  Proof.
    unfold kappa1. rewrite sum_range_plus, sum_range_swap.
    assert (q0 : 0 ≤ q_const).
    { apply sum_range_nonneg. intros m _.
      exact (Rmult_le_pos _ _ (step_const_nonneg _) (inner_norm_nonneg dot _)). }
    pose proof (inv_sq_series a (ha 0%nat (leq_zero_l _)) T) as s1.
    pose proof (ha 0%nat (leq_zero_l _)) as a1. change (1 ≤ a) in a1.
    pose proof (INR_nonneg T).
    assert (p0 : 0 ≤ / (a + INR T)) by (apply Rlt_le_incl, Rinv_pos; linarith).
    assert (t1 : sum_range (fun t => q_const / ((a + INR (S t)) * (a + INR (S t)))) T
                 ≤ q_const / a).
    { change (sum_range (fun t => q_const * / ((a + INR (S t)) * (a + INR (S t)))) T
              ≤ q_const * / a).
      rewrite <- sum_range_mult_l. apply Rmult_le_compat_l; [exact q0 | linarith]. }
    assert (t2 : sum_range (fun m => sum_range (fun t => nrm (hs m (a + INR (S t) + 1)
                                                              - hs m (a + INR (S t)))) T) Ms
                 ≤ sum_range (fun m => sum_range (fun j => INR (m - j)
                                                           * nrm (w_check X sep eta heta m j)) m
                                       / iter_ln m a) Ms).
    { apply sum_range_le. intros m hm.
      exact (h_stage_step_series X sep eta heta m a
               (fun r hr => ha r (leq_trans hr (leq_succ_l hm))) T). }
    linarith.
  Qed.

End Frame.

(** * 5. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  #[local] Existing Instance isinnerproduct_dot.

  Example q_stage_none `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : q_stage X sep eta heta 0 t = 0 := idpath.

  Example q_lin_one `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : q_lin X sep 1 t = 0 + scalar (/ (1 * t)) (st_wh X (mm_stage X sep 0)) := idpath.

  Example h_inc_none `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : h_inc X sep eta heta 0 t = 0 := idpath.

  Example q_const_one `{lem : ExcludedMiddle} `{ua : Univalence}
    : q_const X sep 1 = 0 + (2 * 0 + 1) * inner_norm dot (st_wh X (mm_stage X sep 0))
    := idpath.

  Example stage_res_start `{lem : ExcludedMiddle} `{ua : Univalence}
      (dl : R -> R) (L : R) (w0 : fvec (R := R) d)
    : stage_res X sep eta heta dl L w0 0 0 = w0 - 0 := idpath.

  Example grad_part_start `{lem : ExcludedMiddle} `{ua : Univalence}
      (dl : R -> R) (L : R) (w0 : fvec (R := R) d)
    : grad_part X sep eta heta dl L w0 0 0
      = dot (scalar (- / L) (loss_grad X dl w0) - 0) (w0 - 0) := idpath.

  Example kappa1_none `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : kappa1 X sep eta heta 0 t = q_const X sep 0 / (t * t) + 0 := idpath.

End Examples.
