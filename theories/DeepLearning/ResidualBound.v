(** The bounded residual of gradient descent on separable data, from a
    summable inner-product bound. For any sequence [r(t)] of vectors,
    [‖r(t+1)‖² = ‖r(t+1) - r(t)‖² + 2 ⟨r(t+1) - r(t), r(t)⟩ + ‖r(t)‖²]
    ([dot_sq_step]) telescopes ([residual_sq_sum]), so [‖r(t)‖²] is
    bounded once the squared increments and the inner products have
    bounded partial sums ([residual_sq_le]). Theorem 13's weaker form
    [⟨r(t+1) - r(t), r(t)⟩ ≤ κ₁(t) ‖r(t)‖ + κ₂(t)], with [κ₁, κ₂ ≥ 0]
    summable, also bounds it, by the discrete Grönwall bound (Analysis
    DiscreteGronwall) ([residual_sq_le_kappa],
    [residual_bounded_kappa]). For the gradient-descent
    iterates [w(t)] of the risk of any loss with derivative [ℓ' ≤ 0]
    (DeepLearning LossRisk), the maximum-margin separator [ŵ] and any
    [w̃], the residual is [r(t) = w(t+1) - ŵ ln (t+1) - w̃]
    ([loss_residual]); its increment is
    [-∇L(w(t+1))/L - ŵ (ln (t+2) - ln (t+1))] ([loss_residual_step]),
    and as [⟨ŵ, ∇L(w)⟩ ≤ 0] ([dot_wh_loss_grad_nonpos]) and
    [0 ≤ ln (t+2) - ln (t+1) ≤ 1/(t+1)], its square is at most
    [‖∇L‖²/L² + ‖ŵ‖²/(t+1)²] ([loss_residual_inc_le]), whose sum is
    bounded, for a nonnegative [L]-smooth risk, by the square-summable
    gradients and [Σ 1/k²] ([loss_residual_inc_sum]). So a bound
    [⟨r(t+1) - r(t), r(t)⟩ ≤ g(t)] with [g] of bounded partial sums,
    which Lemma 11 gives, bounds the residual
    ([loss_residual_sq_bounded], [loss_residual_bounded]) and with one
    point gives the direction [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]
    ([loss_direction_of_inner]). When [ŵ = Σᵢ βᵢ xᵢ], the inner
    product is a sum over the points ([loss_inner_sum], eq. 41), with
    [⟨xᵢ, w(t+1)⟩] split as [⟨xᵢ, r(t)⟩ + ⟨xᵢ, ŵ⟩ ln (t+1) + ⟨xᵢ, w̃⟩]
    ([loss_margin_split]). The logistic loss is the case
    [ℓ'(u) = -σ(-u)] ([gd_residual] and the lemmas of section 4).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Theorem 9 (p. 15) and its proof in
    Appendix A.2, eqs. 30-36 (pp. 17-18), and eq. 41 of Appendix A.5
    (p. 21), with Lemma 11's eq. 27 taken as a hypothesis in summable
    form, and Appendix C.2's closing step, eqs. 69 and 73-76 (pp.
    28-29), with Lemma 14's eq. 74 taken as a hypothesis; there for any step [η < 2 β⁻¹ σ_max⁻²(X)] and residual
    [w(t) - ŵ log t - w̃], here for step [1/L] and the index shifted by
    one so that [ln] is taken at [t + 1 ≥ 1].

    Contents:
    1. A residual with summable increments
    2. Gradient descent on any loss
    3. Eq. 41 point by point
    4. The logistic loss

    Layer: DeepLearning.
    Dependencies: DeepLearning Sigmoidal, LogisticSeparable,
    LogisticSmooth, LossRisk, MaxMargin, ImplicitBias; Optimization
    Smooth, GradientDescent; Topology InnerNorm; Analysis Sqrt, Exp, Ln,
    Series, AbsoluteSeries, HarmonicSeries, InverseSquares,
    DiscreteGronwall; LinearAlgebra DotProduct, EuclideanNorm,
    InnerProduct; Combinatorics ListSum, FiniteSum, FiniteSumRing;
    Algebra Module, FreeModule; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy
    FinSets, Operations, Notations, Orders, OrderedSquares, RangeSum; HoTT
    Basics, Types, ExcludedMiddle, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders OrderedSquares RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt Exp Ln Series AbsoluteSeries HarmonicSeries InverseSquares
  DiscreteGronwall.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable LogisticSmooth LossRisk
  MaxMargin ImplicitBias.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. A residual with summable increments *)

Section Residual.

  Context `{Funext} {d : nat}.

  (** [‖b‖² = ‖b - a‖² + 2 ⟨b - a, a⟩ + ‖a‖²]: eq. 30. *)
  Lemma dot_sq_step (a b : fvec (R := R) d)
    : dot b b = dot (b - a) (b - a) + 2 * dot (b - a) a + dot a a.
  Proof.
    assert (k : forall u, dot (u + a) (u + a) = dot u u + 2 * dot u a + dot a a)
      by (intro u; rewrite dot_plus_l, !dot_plus_r, (dot_comm a u); ring_paths).
    assert (e : b = (b - a) + a)
      by (apply path_forall; intro j; change (b j = b j - a j + a j); ring_paths).
    rewrite <- k, <- e. reflexivity.
  Qed.

  (** Eq. 30 summed over [t < T]. *)
  Lemma residual_sq_sum (r : nat -> fvec (R := R) d) (T : nat)
    : dot (r T) (r T)
      = dot (r 0%nat) (r 0%nat) + sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
        + 2 * sum_range (fun t => dot (r (S t) - r t) (r t)) T.
  Proof.
    induction T as [|T IH].
    - change (dot (r 0%nat) (r 0%nat) = dot (r 0%nat) (r 0%nat) + 0 + 2 * 0). ring_paths.
    - unfold sum_range in *. rewrite !fold_range_succ, (dot_sq_step (r T) (r (S T))), IH.
      ring_paths.
  Qed.

  (** If the squared increments sum to at most [C₀] and
      [⟨r(t+1) - r(t), r(t)⟩ ≤ f(t)] with [Σ_{t<T} f(t) ≤ F], then
      [‖r(T)‖² ≤ ‖r(0)‖² + C₀ + 2F]. *)
  Lemma residual_sq_le (r : nat -> fvec (R := R) d) (C0 F : R) (f : nat -> R)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    (hf : forall T, sum_range f T ≤ F) (T : nat)
    : dot (r T) (r T) ≤ dot (r 0%nat) (r 0%nat) + C0 + 2 * F.
  Proof.
    rewrite residual_sq_sum.
    pose proof (Rle_trans _ _ _ (sum_range_le _ _ T (fun t _ => hin t)) (hf T)) as k.
    pose proof (hinc T). linarith.
  Qed.

  (** [‖v‖ ≤ 1 + C] when [‖v‖² ≤ C], as [x ≤ 1 + x²]. *)
  Lemma norm_le_of_sq_le (v : fvec (R := R) d) (C : R) (h : dot v v ≤ C)
    : norm sqrt v ≤ 1 + C.
  Proof.
    change (inner_norm dot v ≤ 1 + C).
    rewrite <- (inner_norm_square dot v) in h.
    pose proof (inner_norm_nonneg dot v) as x0.
    set (x := inner_norm dot v) in *.
    pose proof (Rle_0_sqr (x - 1)) as q.
    assert (e : (x - 1) * (x - 1) = x * x - 2 * x + 1) by ring_paths.
    rewrite e in q. linarith.
  Qed.

  (** Theorem 13's closing step (Appendix C.2, eqs. 69 and 73-76): if
      the squared increments sum to at most [C₀] and
      [⟨r(t+1) - r(t), r(t)⟩ ≤ κ₁(t) ‖r(t)‖ + κ₂(t)] with
      [κ₁, κ₂ ≥ 0] of partial sums at most [C₁], [C₂] (Lemma 14's
      form), then [‖r(T)‖² ≤ e^{2C₁} (‖r(0)‖² + 2C₁ + C₀ + 2C₂)], by
      Lemma 15 ([discrete_gronwall]) with [φ = ‖r‖], [h = 2κ₁] and
      [z = ‖r(t+1) - r(t)‖² + 2κ₂]. *)
  Lemma residual_sq_le_kappa (r : nat -> fvec (R := R) d) (k1 k2 : nat -> R) (C0 C1 C2 : R)
    (hk1 : forall t, 0 ≤ k1 t) (hk2 : forall t, 0 ≤ k2 t)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hs1 : forall T, sum_range k1 T ≤ C1) (hs2 : forall T, sum_range k2 T ≤ C2)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ k1 t * norm sqrt (r t) + k2 t) (T : nat)
    : dot (r T) (r T) ≤ exp (2 * C1) * (dot (r 0%nat) (r 0%nat) + 2 * C1 + (C0 + 2 * C2)).
  Proof.
    set (phi := fun t => inner_norm dot (r t)).
    assert (sq : forall t, phi t * phi t = dot (r t) (r t))
      by (intro t; exact (inner_norm_square dot (r t))).
    set (k0 := fun t => dot (r (S t) - r t) (r (S t) - r t)) in hinc.
    assert (k00 : forall t, 0 ≤ k0 t)
      by (intro t; unfold k0; rewrite <- (inner_norm_square dot); apply Rle_0_sqr).
    pose proof (discrete_gronwall phi (fun t => 2 * k1 t) (fun t => k0 t + 2 * k2 t)
      (fun t => ltac:(pose proof (hk1 t); linarith))
      (fun t => ltac:(pose proof (hk2 t); pose proof (k00 t); linarith))) as g.
    assert (st : forall t, phi (S t) * phi (S t)
                           ≤ (k0 t + 2 * k2 t) + 2 * k1 t * phi t + phi t * phi t).
    { intro t. rewrite !sq. pose proof (dot_sq_step (r t) (r (S t))) as e.
      pose proof (hin t) as i. change (norm sqrt (r t)) with (phi t) in i.
      unfold k0. assert (e2 : 2 * k1 t * phi t = 2 * (k1 t * phi t)) by ring_paths.
      rewrite e2. linarith. }
    assert (s1 : forall n, sum_range (fun t => 2 * k1 t) n ≤ 2 * C1).
    { intro n. rewrite <- (sum_range_mult_l 2 k1 n). pose proof (hs1 n). linarith. }
    pose proof (g st (2 * C1) s1 T) as b.
    rewrite !sq in b.
    assert (e3 : sum_range (fun t => k0 t + 2 * k2 t) T
                 = sum_range k0 T + sum_range (fun t => 2 * k2 t) T)
      by exact (fold_range_op k0 (fun t => 2 * k2 t) T).
    rewrite e3, <- (sum_range_mult_l 2 k2 T) in b.
    pose proof (hinc T). pose proof (hs2 T).
    assert (m : dot (r 0%nat) (r 0%nat) + 2 * C1 + (sum_range k0 T + 2 * sum_range k2 T)
                ≤ dot (r 0%nat) (r 0%nat) + 2 * C1 + (C0 + 2 * C2)) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (2 * C1))) m).
    linarith.
  Qed.

  (** The same hypotheses bound [‖r(t)‖]: Theorem 13's bounded
      residual from Lemma 14's form. *)
  Lemma residual_bounded_kappa (r : nat -> fvec (R := R) d) (k1 k2 : nat -> R) (C0 C1 C2 : R)
    (hk1 : forall t, 0 ≤ k1 t) (hk2 : forall t, 0 ≤ k2 t)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hs1 : forall T, sum_range k1 T ≤ C1) (hs2 : forall T, sum_range k2 T ≤ C2)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ k1 t * norm sqrt (r t) + k2 t)
    : {C : R & forall T, norm sqrt (r T) ≤ C}.
  Proof.
    exists (1 + exp (2 * C1) * (dot (r 0%nat) (r 0%nat) + 2 * C1 + (C0 + 2 * C2))).
    intro T. apply norm_le_of_sq_le.
    exact (residual_sq_le_kappa r k1 k2 C0 C1 C2 hk1 hk2 hinc hs1 hs2 hin T).
  Qed.

End Residual.

(** * 2. Gradient descent on any loss *)

(** The residual [r(t) = w(t+1) - ŵ ln (t+1) - w̃] of eq. 21 for the
    gradient-descent iterates of the risk of a loss with derivative
    [dl], the index shifted by one. *)
Definition loss_residual {d N : nat} (X : Fin N -> fvec (R := R) d) (dl : R -> R) (L : R)
  (w0 wh wt : fvec (R := R) d) (t : nat) : fvec (R := R) d
  := gd_iter L (loss_grad X dl) w0 (S t) - (scalar (ln (INR (S t))) wh + wt).

Section Loss.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (dl : R -> R) (L : R)
    (w0 wh wt : fvec (R := R) d).

  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (loss_residual X dl L w0 wh wt).

  Example loss_residual_at (t : nat)
    : r t = gd_iter L (loss_grad X dl) w0 (S t) - (scalar (ln (INR (S t))) wh + wt)
    := idpath.

  (** [r(t+1) - r(t) = -∇L(w(t+1))/L - ŵ (ln (t+2) - ln (t+1))]. *)
  Lemma loss_residual_step (t : nat)
    : r (S t) - r t
      = scalar (- / L) (loss_grad X dl (w (S t)))
        + scalar (- (ln (INR (S (S t))) - ln (INR (S t)))) wh.
  Proof.
    apply path_forall; intro j.
    change (w (S t) j + - (/ L * loss_grad X dl (w (S t)) j)
              + - (ln (INR (S (S t))) * wh j + wt j)
            + - (w (S t) j + - (ln (INR (S t)) * wh j + wt j))
            = - / L * loss_grad X dl (w (S t)) j
              + - (ln (INR (S (S t))) - ln (INR (S t))) * wh j).
    ring_paths.
  Qed.

  (** [⟨ŵ, ∇L(v)⟩ ≤ 0] when [ℓ' ≤ 0] and every margin of [ŵ] is
      nonnegative: eq. 32. *)
  Lemma dot_wh_loss_grad_nonpos (hdl : forall u, dl u ≤ 0) (hwh : forall i, 0 ≤ dot (X i) wh)
    (v : fvec (R := R) d)
    : dot wh (loss_grad X dl v) ≤ 0.
  Proof.
    rewrite dot_loss_grad.
    assert (k : 0 ≤ sum_fin N (fun i => - dl (dot (X i) v) * dot wh (X i))).
    { apply sum_fin_nonneg. intro i. rewrite (dot_comm wh (X i)).
      apply Rmult_le_pos; [pose proof (hdl (dot (X i) v)); linarith | exact (hwh i)]. }
    assert (e : sum_fin N (fun i => dl (dot (X i) v) * dot wh (X i))
                = - sum_fin N (fun i => - dl (dot (X i) v) * dot wh (X i))).
    { rewrite <- sum_fin_neg. apply sum_fin_ext. intro i. ring_paths. }
    rewrite e. linarith.
  Qed.

  (** [‖r(t+1) - r(t)‖² ≤ ‖∇L(w(t+1))‖²/L² + ‖ŵ‖²/(t+1)²]: eq. 31. *)
  Lemma loss_residual_inc_le (h0 : 0 < L) (hdl : forall u, dl u ≤ 0)
    (hwh : forall i, 0 ≤ dot (X i) wh) (t : nat)
    : dot (r (S t) - r t) (r (S t) - r t)
      ≤ / L * / L * dot (loss_grad X dl (w (S t))) (loss_grad X dl (w (S t)))
        + dot wh wh * / (INR (S t) * INR (S t)).
  Proof.
    pose proof (ln_succ_step t) as cu. pose proof (ln_succ_lower t) as cl.
    pose proof (dot_wh_loss_grad_nonpos hdl hwh (w (S t))) as q.
    rewrite loss_residual_step.
    set (g := loss_grad X dl (w (S t))) in *.
    set (c := ln (INR (S (S t))) - ln (INR (S t))) in *.
    pose proof (Rinv_pos _ (INR_S_pos (S t))) as p2.
    assert (c0 : 0 ≤ c) by linarith.
    rewrite !dot_plus_l, !dot_plus_r, !dot_scalar_l, !dot_scalar_r, (dot_comm g wh).
    pose proof (square_le _ _ c0 cu) as csq.
    assert (e : / (INR (S t) * INR (S t)) = / INR (S t) * / INR (S t))
      by (field_paths; exact (Rlt_Req_neq' _ (INR_S_pos t))).
    rewrite e.
    pose proof (Rmult_le_pos _ _ c0 (Rlt_le_incl _ _ (Rinv_pos _ h0))) as cl0.
    pose proof (Rmult_le_compat_l _ _ _ (dot_self_nonneg wh) csq) as k1.
    assert (k2 : 0 ≤ c * / L * - dot wh g) by (apply Rmult_le_pos; [exact cl0 | linarith]).
    assert (ex : - / L * (- / L * dot g g) + - / L * (- c * dot wh g) +
       (- c * (- / L * dot wh g) + - c * (- c * dot wh wh))
       = / L * / L * dot g g + dot wh wh * (c * c) - 2 * (c * / L * - dot wh g)) by ring_paths.
    rewrite ex. linarith.
  Qed.

  (** For a nonnegative [L]-smooth risk [f] with gradient [∇L], the
      squared increments sum to at most [2 f(w(0))/L + ‖ŵ‖² s], with
      [s = Σ 1/k²]: eq. 34. *)
  Lemma loss_residual_inc_sum `{ExcludedMiddle} (f : fvec (R := R) d -> R)
    (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v) (h0 : 0 < L)
    (hdl : forall u, dl u ≤ 0) (hwh : forall i, 0 ≤ dot (X i) wh) (s : R)
    (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s) (T : nat)
    : sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
      ≤ 2 * / L * f w0 + dot wh wh * s.
  Proof.
    set (gg := fun t => dot (loss_grad X dl (w t)) (loss_grad X dl (w t))).
    pose proof (sum_range_le _ _ T (fun t _ => loss_residual_inc_le h0 hdl hwh t)) as k.
    unfold sum_range in k. rewrite fold_range_op in k.
    change (sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
      ≤ sum_range (fun i => / L * / L * gg (S i)) T
        + sum_range (fun i => dot wh wh * / (INR (S i) * INR (S i))) T) in k.
    rewrite <- !sum_range_mult_l in k.
    pose proof (gd_grad_sum L h0 f (loss_grad X dl) hf w0 (S T)) as gs.
    change (sum_range gg (S T) + 2 * L * f (w (S T)) ≤ 2 * L * f w0) in gs.
    rewrite sum_range_shift in gs.
    pose proof (f0 (w (S T))) as f1.
    assert (g0 : 0 ≤ gg 0%nat) by apply dot_self_nonneg.
    assert (k1 : sum_range (fun i => gg (S i)) T ≤ 2 * L * f w0).
    { pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 h0)) f1).
      linarith. }
    assert (k2 : sum_range (fun i => / (INR (S i) * INR (S i))) T ≤ s).
    { refine (sum_range_le_lim _ _ _ hs T). intro i.
      exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos i) (INR_S_pos i)))). }
    pose proof (Rmult_le_compat_l _ _ _ (dot_self_nonneg wh) k2) as k3.
    pose proof (Rinv_pos _ h0) as li.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ li li)) k1) as k4.
    assert (e : / L * / L * (2 * L * f w0) = 2 * / L * f w0)
      by (field_paths; exact (Rlt_Req_neq' _ h0)).
    rewrite e in k4. linarith.
  Qed.

  Context `{ExcludedMiddle} (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl))
    (f0 : forall v, 0 ≤ f v) (h0 : 0 < L) (hdl : forall u, dl u ≤ 0) (hwh : IsMaxMargin X wh).

  (** Theorem 9's bounded residual from eq. 27 in summable form: if
      [⟨r(t+1) - r(t), r(t)⟩ ≤ g(t)] and the partial sums of [g] are
      bounded, then so is [‖r(t)‖²] (eqs. 34-36). *)
  Theorem loss_residual_sq_bounded (g : nat -> R) (F : R) (hg : forall T, sum_range g T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ g t)
    : {C : R & forall t, dot (r t) (r t) ≤ C}.
  Proof.
    assert (hw : forall i, 0 ≤ dot (X i) wh)
      by (intro i; pose proof (fst hwh i); pose proof Rlt_0_1; linarith).
    destruct inverse_squares_summable as [s hs].
    exists (dot (r 0%nat) (r 0%nat) + (2 * / L * f w0 + dot wh wh * s) + 2 * F).
    exact (residual_sq_le r _ F g (loss_residual_inc_sum f hf f0 h0 hdl hw s hs) hin hg).
  Qed.

  (** The same, as [‖w(t) - ŵ ln t - w̃‖ ≤ C] for [t ≥ 1]. *)
  Theorem loss_residual_bounded (g : nat -> R) (F : R) (hg : forall T, sum_range g T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ g t)
    : {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    destruct (loss_residual_sq_bounded g F hg hin) as [C hC].
    exists (1 + C). intros [|t] ht; [destruct (not_lt_zero_r 0 ht)|].
    exact (norm_le_of_sq_le (r t) C (hC t)).
  Qed.

  (** With one point, a residual bounded by [C] gives the direction
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖], with [‖w̃‖] folded into the constant. *)
  Theorem loss_direction_of_bounded (i0 : Fin N) (C : R)
    (hC : forall t : nat, (1 <= t)%nat -> norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    refine (direction_of_bounded_residual w wh _ (C + norm sqrt wt) _ eps he).
    - rewrite inner_norm_at. exact (sqrt_lt_pos _ (max_margin_pos X i0 wh hwh)).
    - intros t ht.
      set (u := w t - (scalar (ln (INR t)) wh + wt)).
      assert (e : w t - scalar (ln (INR t)) wh = u + wt).
      { apply path_forall; intro j.
        change (w t j - ln (INR t) * wh j = w t j - (ln (INR t) * wh j + wt j) + wt j).
        ring_paths. }
      rewrite e. pose proof (hC t ht) as hc. change (inner_norm dot u ≤ C) in hc.
      pose proof (inner_norm_triangle dot u wt) as k.
      change (inner_norm dot (u + wt) ≤ C + inner_norm dot wt).
      linarith.
  Qed.

  (** The direction from eq. 27 in summable form. *)
  Theorem loss_direction_of_inner (i0 : Fin N) (g : nat -> R) (F : R)
    (hg : forall T, sum_range g T ≤ F) (hin : forall t, dot (r (S t) - r t) (r t) ≤ g t)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    destruct (loss_residual_bounded g F hg hin) as [C hC].
    exact (loss_direction_of_bounded i0 C hC eps he).
  Qed.

End Loss.

(** * 3. Eq. 41 point by point *)

Section Points.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (dl : R -> R) (L : R)
    (w0 wh wt : fvec (R := R) d) (beta : Fin N -> R).

  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (loss_residual X dl L w0 wh wt).

  (** [⟨xᵢ, w(t+1)⟩ = zᵢ + ⟨xᵢ, ŵ⟩ ln τ + ⟨xᵢ, w̃⟩], with
      [zᵢ = ⟨xᵢ, r(t)⟩] and [τ = t + 1]. *)
  Lemma loss_margin_split (t : nat) (i : Fin N)
    : dot (X i) (w (S t)) = dot (X i) (r t) + ln (INR (S t)) * dot (X i) wh + dot (X i) wt.
  Proof.
    assert (e : w (S t) = r t + scalar (ln (INR (S t))) wh + wt).
    { apply path_forall; intro j.
      change (w (S t) j
              = w (S t) j - (ln (INR (S t)) * wh j + wt j) + ln (INR (S t)) * wh j + wt j).
      ring_paths. }
    rewrite e, !dot_plus_r, dot_scalar_r. reflexivity.
  Qed.

  (** [⟨ŵ, v⟩ = Σᵢ βᵢ ⟨xᵢ, v⟩] when [ŵ = Σᵢ βᵢ xᵢ]. *)
  Lemma dot_wh_comb (hb : wh = sum_fin N (fun i => scalar (beta i) (X i))) (v : fvec (R := R) d)
    : dot wh v = sum_fin N (fun i => beta i * dot (X i) v).
  Proof.
    rewrite hb, dot_sum_fin_l. apply ap. apply path_forall; intro i. apply dot_scalar_l.
  Qed.

  (** Eq. 41: when [ŵ = Σᵢ βᵢ xᵢ], [⟨r(t+1) - r(t), r(t)⟩] is a sum
      over the points. *)
  Lemma loss_inner_sum (hb : wh = sum_fin N (fun i => scalar (beta i) (X i))) (t : nat)
    : dot (r (S t) - r t) (r t)
      = sum_fin N (fun i => - / L * dl (dot (X i) (w (S t))) * dot (X i) (r t)
          + - (ln (INR (S (S t))) - ln (INR (S t))) * (beta i * dot (X i) (r t))).
  Proof.
    rewrite loss_residual_step, dot_plus_l, !dot_scalar_l, (dot_comm _ (r t)), dot_loss_grad,
      (dot_wh_comb hb), sum_fin_plus, <- !sum_fin_mult_l.
    assert (e : sum_fin N (fun i => - / L * dl (dot (X i) (w (S t))) * dot (X i) (r t))
                = - / L * sum_fin N (fun i => dl (dot (X i) (w (S t))) * dot (r t) (X i))).
    { rewrite sum_fin_mult_l. apply ap. apply path_forall; intro i.
      rewrite (dot_comm (r t) (X i)). ring_paths. }
    rewrite e. reflexivity.
  Qed.

End Points.

(** * 4. The logistic loss *)

(** The residual of eq. 21 for the logistic risk. *)
Definition gd_residual {d N : nat} (X : Fin N -> fvec (R := R) d) (L : R)
  (w0 wh wt : fvec (R := R) d) (t : nat) : fvec (R := R) d
  := loss_residual X (fun u => - logistic (- u)) L w0 wh wt t.

Section Descent.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (L : R)
    (w0 wh wt : fvec (R := R) d).

  Local Notation w := (gd_iter L (emp_grad X) w0).
  Local Notation r := (gd_residual X L w0 wh wt).
  Local Notation dlog := (fun u => - logistic (- u)).

  Example gd_residual_at (t : nat)
    : r t = gd_iter L (emp_grad X) w0 (S t) - (scalar (ln (INR (S t))) wh + wt)
    := idpath.

  Lemma logistic_dl_nonpos (u : R) : - logistic (- u) ≤ 0.
  Proof. pose proof (logistic_pos (- u)). linarith. Qed.

  (** [r(t+1) - r(t) = -∇L(w(t+1))/L - ŵ (ln (t+2) - ln (t+1))]. *)
  Lemma gd_residual_step (t : nat)
    : r (S t) - r t
      = scalar (- / L) (emp_grad X (w (S t)))
        + scalar (- (ln (INR (S (S t))) - ln (INR (S t)))) wh.
  Proof.
    exact (loss_residual_step X dlog L w0 wh wt t).
  Qed.

  (** [⟨ŵ, ∇L(v)⟩ ≤ 0] when every margin of [ŵ] is nonnegative: eq. 32. *)
  Lemma dot_wh_grad_nonpos (hwh : forall i, 0 ≤ dot (X i) wh) (v : fvec (R := R) d)
    : dot wh (emp_grad X v) ≤ 0.
  Proof.
    exact (dot_wh_loss_grad_nonpos X dlog wh logistic_dl_nonpos hwh v).
  Qed.

  (** [‖r(t+1) - r(t)‖² ≤ ‖∇L(w(t+1))‖²/L² + ‖ŵ‖²/(t+1)²]: eq. 31. *)
  Lemma gd_residual_inc_le (h0 : 0 < L) (hwh : forall i, 0 ≤ dot (X i) wh) (t : nat)
    : dot (r (S t) - r t) (r (S t) - r t)
      ≤ / L * / L * dot (emp_grad X (w (S t))) (emp_grad X (w (S t)))
        + dot wh wh * / (INR (S t) * INR (S t)).
  Proof.
    exact (loss_residual_inc_le X dlog L w0 wh wt h0 logistic_dl_nonpos hwh t).
  Qed.

  (** The squared increments sum to at most [2 L(w(0))/L + ‖ŵ‖² s],
      with [s = Σ 1/k²]: eq. 34. *)
  Lemma gd_residual_inc_sum `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : forall i, 0 ≤ dot (X i) wh) (s : R)
    (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s) (T : nat)
    : sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
      ≤ 2 * / L * emp_loss X w0 + dot wh wh * s.
  Proof.
    exact (loss_residual_inc_sum X dlog L w0 wh wt
      (emp_loss X) (emp_loss_smooth_le X L hL) (emp_loss_nonneg X)
      h0 logistic_dl_nonpos hwh s hs T).
  Qed.

  (** Theorem 9's bounded residual from eq. 27 in summable form: if
      [⟨r(t+1) - r(t), r(t)⟩ ≤ f(t)] and the partial sums of [f] are
      bounded, then so is [‖r(t)‖²] (eqs. 34-36). *)
  Theorem gd_residual_sq_bounded `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh) (f : nat -> R) (F : R) (hf : forall T, sum_range f T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    : {C : R & forall t, dot (r t) (r t) ≤ C}.
  Proof.
    exact (loss_residual_sq_bounded X dlog L w0 wh wt
      (emp_loss X) (emp_loss_smooth_le X L hL) (emp_loss_nonneg X)
      h0 logistic_dl_nonpos hwh f F hf hin).
  Qed.

  (** The same, as [‖w(t) - ŵ ln t - w̃‖ ≤ C] for [t ≥ 1]. *)
  Theorem gd_residual_bounded `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh) (f : nat -> R) (F : R) (hf : forall T, sum_range f T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    : {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    exact (loss_residual_bounded X dlog L w0 wh wt
      (emp_loss X) (emp_loss_smooth_le X L hL) (emp_loss_nonneg X)
      h0 logistic_dl_nonpos hwh f F hf hin).
  Qed.

  (** With one point, the bounded residual gives the direction
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem gd_direction_of_inner `{ExcludedMiddle} (i0 : Fin N) (hL : data_sq X / 4 ≤ L)
    (h0 : 0 < L) (hwh : IsMaxMargin X wh) (f : nat -> R) (F : R)
    (hf : forall T, sum_range f T ≤ F) (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    exact (loss_direction_of_inner X dlog L w0 wh wt
      (emp_loss X) (emp_loss_smooth_le X L hL) (emp_loss_nonneg X)
      h0 logistic_dl_nonpos hwh i0 f F hf hin eps he).
  Qed.

End Descent.
