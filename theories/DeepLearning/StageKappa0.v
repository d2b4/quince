(** Eq. 73 of Soudry et al.: the squared increments
    [κ₀(t) = ‖r(t+1) - r(t)‖²] of the residual [r(t) = w(t) - q(t)]
    (eq. 79, DeepLearning/StageResidual's [stage_res]) have bounded
    partial sums past a threshold [t₀] at which the levels
    [ln∘ʳ t₀, r ≤ M], are at least [1], for gradient descent on a
    nonnegative [L]-smooth risk [f].

    DeepLearning/StageIncrement's [inc_sq_le] bounds [κ₀(t)] by
    [3(‖∇L(w(t))‖²/L² + (Σ_m ‖ŵ_m‖)²/t² + κ₁(t)²)]. The three terms are
    summable: [Σ ‖∇L(w(t))‖² ≤ 2 L f(w(0))] (the explicit form, at step
    [1/L], of Lemma 10's [Σ ‖∇L(w(t))‖² < ∞], eq. 72;
    Optimization/GradientDescent's [gd_grad_sum]; [grad_sum_from]);
    [Σ 1/t² ≤ s] ([inv_sq_from]); and [κ₁] has partial sums at most
    [K] ([StageResidual.kappa1_series]; [kappa1_bound]), so each
    [κ₁(t) ≤ K] and [κ₁² ≤ K κ₁]. [kappa0_from] sums [κ₀] over
    [t₀ + 1, t₀ + 2, …], the index of DeepLearning/StageResInner's
    [kappa1_from] and [kappa2_from].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.2, eqs. 72-73 (p. 29).

    Contents:
    1. Sums from an index
    2. [κ₀] summable
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Series AbsoluteSeries IteratedLog.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LossRisk StageChecks
  StageResidual StageGradLarge StageResInner StageIncrement.

Local Open Scope hierarchy_scope.

(** * 1. Sums from an index *)

(** [Σ_{t<T} g(k + t + 1) ≤ Σ_{n < k + T + 1} g(n)] for [g ≥ 0]. *)
Lemma sum_range_from_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : nat -> R) (hg : forall n, 0 ≤ g n) (k T : nat)
  : sum_range (fun t => g (k + S t)%nat) T ≤ sum_range g (k + S T)%nat.
Proof.
  induction T as [|T IH].
  - change (0 ≤ sum_range g (k + 1)%nat). apply sum_range_nonneg. intros n _. exact (hg n).
  - change (sum_range (fun t => g (k + S t)%nat) T + g (k + S T)%nat
            ≤ sum_range g (k + S (S T))%nat).
    rewrite (nat_add_succ_r k (S T)).
    change (sum_range (fun t => g (k + S t)%nat) T + g (k + S T)%nat
            ≤ sum_range g (k + S T)%nat + g (k + S T)%nat).
    linarith.
Qed.

(** * 2. [κ₀] summable *)

Section Kappa0.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat} (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X)
    (eta : R) (heta : 0 < eta) (dl : R -> R) (L : R) (w0 : fvec (R := R) d) (Ms : nat) (h0 : 0 < L)
    (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v)
    (t0 : nat).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation vec := (fvec (R := R) d).
  Local Notation nrm := (inner_norm (V := vec) dot).
  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (stage_res X sep eta heta dl L w0 Ms).
  Local Notation k1 := (kappa1 X sep eta heta Ms).

  (** [StageResidual.kappa1_series]' bound on the partial sums of [κ₁]
      along [a + 1, a + 2, …]. *)
  Definition kappa1_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a : R) : R
    := q_const X sep Ms * / a
       + sum_range (fun m => sum_range (fun j => INR (m - j) * nrm (w_check X sep eta heta m j)) m
                             * / iter_ln m a) Ms.

  Lemma levels_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht0 : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t0))
      (t : nat) (r0 : nat) (hr : (r0 <= Ms)%nat)
    : 1 ≤ iter_ln r0 (INR (t0 + S t)).
  Proof.
    pose proof (iter_ln_mono Ms (INR t0) (INR (t0 + S t)) ht0
                  (INR_le _ _ (leq_add_r t0 (S t))) r0 hr).
    pose proof (ht0 r0 hr). linarith.
  Qed.

  Lemma kappa1_sum_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht0 : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t0))
      (T : nat) : sum_range (fun t => k1 (INR (t0 + S t))) T ≤ kappa1_bound (INR t0).
  Proof.
    refine (Rle_trans _ _ _ (sum_range_le _ (fun t => k1 (INR t0 + INR (S t))) T
                               (fun t _ => Rle_of_eq _ _ (ap k1 (INR_add t0 (S t))))) _).
    exact (kappa1_series X sep eta heta Ms (INR t0) ht0 T).
  Qed.

  Lemma kappa1_from_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht0 : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t0))
      (t : nat) : 0 ≤ k1 (INR (t0 + S t)).
  Proof.
    pose proof (levels_from ht0 t 0%nat (leq_zero_l _)) as p. change (1 ≤ INR (t0 + S t)) in p.
    exact (kappa1_nonneg X sep eta heta Ms 1 1 Rlt_0_1 Rlt_0_1 (INR (t0 + S t)) ltac:(linarith)).
  Qed.

  (** Each [κ₁(t₀ + t + 1)] is at most the bound on the partial sums. *)
  Lemma kappa1_from_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht0 : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t0))
      (t : nat) : k1 (INR (t0 + S t)) ≤ kappa1_bound (INR t0).
  Proof.
    refine (Rle_trans _ _ _ (sum_range_term_le (fun t => k1 (INR (t0 + S t)))
                               (kappa1_from_nonneg ht0) t (S t) (leq_refl _)) _).
    exact (kappa1_sum_from ht0 (S t)).
  Qed.

  (** Lemma 10's summability (eq. 72), with the constant [2 L f(w(0))]
      at step [1/L], here along [t₀ + 1, t₀ + 2, …]. *)
  Lemma grad_sum_from `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
    : sum_range (fun t => dot (loss_grad X dl (w (t0 + S t)%nat))
                              (loss_grad X dl (w (t0 + S t)%nat))) T
      ≤ 2 * L * f w0.
  Proof.
    set (gg := fun n => dot (loss_grad X dl (w n)) (loss_grad X dl (w n))).
    pose proof (sum_range_from_le gg (fun n => dot_self_nonneg _) t0 T) as a.
    pose proof (gd_grad_sum L h0 f (loss_grad X dl) hf w0 (t0 + S T)%nat) as g.
    change (sum_range gg (t0 + S T)%nat + 2 * L * f (w (t0 + S T)%nat) ≤ 2 * L * f w0) in g.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 h0))
                  (f0 (w (t0 + S T)%nat))).
    change (sum_range (fun t => gg (t0 + S t)%nat) T ≤ 2 * L * f w0). linarith.
  Qed.

  (** [Σ_t 1/(t₀ + t + 1)² ≤ s], with [s = Σ 1/k²]. *)
  Lemma inv_sq_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : R) (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s) (T : nat)
    : sum_range (fun t => / INR (t0 + S t) * / INR (t0 + S t)) T ≤ s.
  Proof.
    refine (Rle_trans _ _ _ _ (sum_range_le_lim _ _ _ hs T)); [|intro k;
      exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos k) (INR_S_pos k))))].
    apply sum_range_le. intros t _.
    pose proof (INR_S_pos t) as p.
    pose proof (INR_le _ _ (leq_add_l (S t) t0)) as q.
    pose proof (Rinv_le_contravar _ _ p q) as q2.
    pose proof (Rinv_pos _ (Rlt_le_trans _ _ _ p q)) as q3.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ q3) q2) as q4.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ p)) q2) as q5.
    assert (e : / (INR (S t) * INR (S t)) = / INR (S t) * / INR (S t))
      by (cfield_paths; repeat split; positivity).
    rewrite e. linarith.
  Qed.

  (** Eq. 73: the partial sums of [κ₀] over [t₀ + 1, t₀ + 2, …] are at
      most [3 (2 f(w(0))/L + (Σ_m ‖ŵ_m‖)² s + K²)], with [s = Σ 1/k²]
      and [K] the bound on the partial sums of [κ₁]. *)
  Theorem kappa0_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (ht0 : forall r0, (r0 <= Ms)%nat -> 1 ≤ iter_ln r0 (INR t0))
      (s : R) (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s) (T : nat)
    : sum_range (fun t => dot (r (S (t0 + S t)) - r (t0 + S t)) (r (S (t0 + S t)) - r (t0 + S t))) T
      ≤ 3 * (2 * / L * f w0 + wh_norms X sep Ms * wh_norms X sep Ms * s
             + kappa1_bound (INR t0) * kappa1_bound (INR t0)).
  Proof.
    set (K := kappa1_bound (INR t0)). set (Q := wh_norms X sep Ms).
    set (gg := fun t => dot (loss_grad X dl (w (t0 + S t)%nat)) (loss_grad X dl (w (t0 + S t)%nat))).
    set (ii := fun t => / INR (t0 + S t) * / INR (t0 + S t)).
    set (kk := fun t => k1 (INR (t0 + S t))).
    assert (sp : forall a b c : nat -> R, forall n,
               sum_range (fun t => a t + b t + c t) n
               = sum_range a n + sum_range b n + sum_range c n)
      by (intros a b c n; unfold sum_range; rewrite !fold_range_op; reflexivity).
    refine (Rle_trans _ _ _ (sum_range_le _ (fun t => 3 * (/ L * / L * gg t + Q * Q * ii t
                                                             + kk t * kk t)) T
                               (fun t _ => inc_sq_le X sep eta heta dl L w0 Ms h0 _
                                             (levels_from ht0 t))) _).
    rewrite <- sum_range_mult_l, sp, <- !sum_range_mult_l.
    pose proof (grad_sum_from T) as a1. pose proof (inv_sq_from s hs T) as a2.
    assert (a3 : sum_range (fun t => kk t * kk t) T ≤ K * K).
    { refine (Rle_trans _ (sum_range (fun t => K * kk t) T) _ _ _).
      - apply sum_range_le. intros t _.
        exact (Rmult_le_compat_r _ _ _ (kappa1_from_nonneg ht0 t) (kappa1_from_le ht0 t)).
      - rewrite <- sum_range_mult_l.
        pose proof (Rle_trans _ _ _ (kappa1_from_nonneg ht0 0%nat) (kappa1_from_le ht0 0%nat)) as k0.
        exact (Rmult_le_compat_l _ _ _ k0 (kappa1_sum_from ht0 T)). }
    pose proof (Rinv_pos _ h0) as li.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ li li)) a1) as b1.
    assert (e : / L * / L * (2 * L * f w0) = 2 * / L * f w0)
      by (cfield_paths; repeat split; positivity).
    rewrite e in b1.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr Q) a2) as b2.
    linarith.
  Qed.

End Kappa0.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** With no stages, [κ₁]'s bound is [0 / a + 0]. *)
  Example kappa1_bound_no_stages `{lem : ExcludedMiddle} `{ua : Univalence} (a : R)
    : kappa1_bound X sep eta heta 0 a = 0 * / a + 0 := idpath.

End Examples.
