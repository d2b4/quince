(** The bounded residual of gradient descent on separable data, from a
    summable inner-product bound. For any sequence [r(t)] of vectors,
    [‖r(t+1)‖² = ‖r(t+1) - r(t)‖² + 2 ⟨r(t+1) - r(t), r(t)⟩ + ‖r(t)‖²]
    ([dot_sq_step]) telescopes ([residual_sq_sum]), so [‖r(t)‖²] is
    bounded once the squared increments and the inner products have
    bounded partial sums ([residual_sq_le]). For the logistic risk's
    gradient-descent iterates [w(t)], the maximum-margin separator [ŵ]
    and any [w̃], the residual is
    [r(t) = w(t+1) - ŵ ln (t+1) - w̃] ([gd_residual]); its increment is
    [-∇L(w(t+1))/L - ŵ (ln (t+2) - ln (t+1))] ([gd_residual_step]), and
    as [⟨ŵ, ∇L(w)⟩ ≤ 0] ([dot_wh_grad_nonpos]) and
    [0 ≤ ln (t+2) - ln (t+1) ≤ 1/(t+1)], its square is at most
    [‖∇L‖²/L² + ‖ŵ‖²/(t+1)²] ([gd_residual_inc_le]), whose sum is
    bounded by the square-summable gradients and [Σ 1/k²]
    ([gd_residual_inc_sum]). So a bound [⟨r(t+1) - r(t), r(t)⟩ ≤ f(t)]
    with [f] of bounded partial sums, which Lemma 11 gives (map row
    (b3b)), bounds the residual ([gd_residual_sq_bounded],
    [gd_residual_bounded]) and with one point gives the direction
    [w(t)/‖w(t)‖ → ŵ/‖ŵ‖] ([gd_direction_of_inner]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Theorem 9 (p. 15) and its proof in
    Appendix A.2, eqs. 30-36 (pp. 17-18), with Lemma 11's eq. 27 taken
    as a hypothesis in summable form; there for any step
    [η < 2 β⁻¹ σ_max⁻²(X)] and residual [w(t) - ŵ log t - w̃], here for
    the logistic loss, step [1/L] and the index shifted by one so that
    [ln] is taken at [t + 1 ≥ 1].

    Contents:
    1. A residual with summable increments
    2. Gradient descent

    Layer: DeepLearning.
    Dependencies: DeepLearning Sigmoidal, LogisticSeparable,
    LogisticSmooth, MaxMargin, ImplicitBias; Optimization
    GradientDescent; Topology InnerNorm; Analysis Sqrt, Ln, Series,
    AbsoluteSeries, HarmonicSeries, InverseSquares; LinearAlgebra
    DotProduct, EuclideanNorm, InnerProduct; Combinatorics ListSum,
    FiniteSumRing; Algebra Module, FreeModule; Reals Axioms, Derived,
    Ring, Order, Inequalities; Numbers Linarith; Hierarchy FinSets,
    Operations, Notations, Orders, OrderedSquares, RangeSum; HoTT Basics,
    Types, ExcludedMiddle, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders OrderedSquares RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt Ln Series AbsoluteSeries HarmonicSeries InverseSquares.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable LogisticSmooth MaxMargin
  ImplicitBias.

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

End Residual.

(** * 2. Gradient descent *)

(** The residual [r(t) = w(t+1) - ŵ ln (t+1) - w̃] of eq. 21, the index
    shifted by one. *)
Definition gd_residual {d N : nat} (X : Fin N -> fvec (R := R) d) (L : R)
  (w0 wh wt : fvec (R := R) d) (t : nat) : fvec (R := R) d
  := gd_iter L (emp_grad X) w0 (S t) - (scalar (ln (INR (S t))) wh + wt).

Section Descent.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (L : R)
    (w0 wh wt : fvec (R := R) d).

  Local Notation w := (gd_iter L (emp_grad X) w0).
  Local Notation r := (gd_residual X L w0 wh wt).

  Example gd_residual_at (t : nat)
    : r t = gd_iter L (emp_grad X) w0 (S t) - (scalar (ln (INR (S t))) wh + wt)
    := idpath.

  (** [r(t+1) - r(t) = -∇L(w(t+1))/L - ŵ (ln (t+2) - ln (t+1))]. *)
  Lemma gd_residual_step (t : nat)
    : r (S t) - r t
      = scalar (- / L) (emp_grad X (w (S t)))
        + scalar (- (ln (INR (S (S t))) - ln (INR (S t)))) wh.
  Proof.
    apply path_forall; intro j.
    change (w (S t) j + - (/ L * emp_grad X (w (S t)) j) + - (ln (INR (S (S t))) * wh j + wt j)
            + - (w (S t) j + - (ln (INR (S t)) * wh j + wt j))
            = - / L * emp_grad X (w (S t)) j + - (ln (INR (S (S t))) - ln (INR (S t))) * wh j).
    ring_paths.
  Qed.

  (** [⟨ŵ, ∇L(v)⟩ ≤ 0] when every margin of [ŵ] is nonnegative: eq. 32. *)
  Lemma dot_wh_grad_nonpos (hwh : forall i, 0 ≤ dot (X i) wh) (v : fvec (R := R) d)
    : dot wh (emp_grad X v) ≤ 0.
  Proof.
    rewrite dot_emp_grad.
    assert (0 ≤ sum_fin N (fun i => logistic (- dot (X i) v) * dot wh (X i))).
    { apply sum_fin_nonneg. intro i. rewrite (dot_comm wh (X i)).
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (logistic_pos _)) (hwh i)). }
    linarith.
  Qed.

  (** [‖r(t+1) - r(t)‖² ≤ ‖∇L(w(t+1))‖²/L² + ‖ŵ‖²/(t+1)²]: eq. 31. *)
  Lemma gd_residual_inc_le (h0 : 0 < L) (hwh : forall i, 0 ≤ dot (X i) wh) (t : nat)
    : dot (r (S t) - r t) (r (S t) - r t)
      ≤ / L * / L * dot (emp_grad X (w (S t))) (emp_grad X (w (S t)))
        + dot wh wh * / (INR (S t) * INR (S t)).
  Proof.
    pose proof (ln_succ_step t) as cu. pose proof (ln_succ_lower t) as cl.
    pose proof (dot_wh_grad_nonpos hwh (w (S t))) as q.
    rewrite gd_residual_step.
    set (g := emp_grad X (w (S t))) in *.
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

  (** The squared increments sum to at most [2 L(w(0))/L + ‖ŵ‖² s],
      with [s = Σ 1/k²]: eq. 34. *)
  Lemma gd_residual_inc_sum `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : forall i, 0 ≤ dot (X i) wh) (s : R)
    (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s) (T : nat)
    : sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
      ≤ 2 * / L * emp_loss X w0 + dot wh wh * s.
  Proof.
    set (gg := fun t => dot (emp_grad X (w t)) (emp_grad X (w t))).
    pose proof (sum_range_le _ _ T (fun t _ => gd_residual_inc_le h0 hwh t)) as k.
    unfold sum_range in k. rewrite fold_range_op in k.
    change (sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T
      ≤ sum_range (fun i => / L * / L * gg (S i)) T
        + sum_range (fun i => dot wh wh * / (INR (S i) * INR (S i))) T) in k.
    rewrite <- !sum_range_mult_l in k.
    pose proof (gd_grad_sum L h0 (emp_loss X) (emp_grad X) (emp_loss_smooth_le X L hL) w0 (S T))
      as gs.
    change (sum_range gg (S T) + 2 * L * emp_loss X (w (S T)) ≤ 2 * L * emp_loss X w0) in gs.
    rewrite sum_range_shift in gs.
    pose proof (emp_loss_nonneg X (w (S T))) as f0.
    assert (g0 : 0 ≤ gg 0%nat) by apply dot_self_nonneg.
    assert (k1 : sum_range (fun i => gg (S i)) T ≤ 2 * L * emp_loss X w0).
    { pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 h0)) f0).
      linarith. }
    assert (k2 : sum_range (fun i => / (INR (S i) * INR (S i))) T ≤ s).
    { refine (sum_range_le_lim _ _ _ hs T). intro i.
      exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos i) (INR_S_pos i)))). }
    pose proof (Rmult_le_compat_l _ _ _ (dot_self_nonneg wh) k2) as k3.
    pose proof (Rinv_pos _ h0) as li.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ li li)) k1) as k4.
    assert (e : / L * / L * (2 * L * emp_loss X w0) = 2 * / L * emp_loss X w0)
      by (field_paths; exact (Rlt_Req_neq' _ h0)).
    rewrite e in k4. linarith.
  Qed.

  (** Theorem 9's bounded residual from eq. 27 in summable form: if
      [⟨r(t+1) - r(t), r(t)⟩ ≤ f(t)] and the partial sums of [f] are
      bounded, then so is [‖r(t)‖²] (eqs. 34-36). *)
  Theorem gd_residual_sq_bounded `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh) (f : nat -> R) (F : R) (hf : forall T, sum_range f T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    : {C : R & forall t, dot (r t) (r t) ≤ C}.
  Proof.
    assert (hw : forall i, 0 ≤ dot (X i) wh)
      by (intro i; pose proof (fst hwh i); pose proof Rlt_0_1; linarith).
    destruct inverse_squares_summable as [s hs].
    exists (dot (r 0%nat) (r 0%nat) + (2 * / L * emp_loss X w0 + dot wh wh * s) + 2 * F).
    exact (residual_sq_le r _ F f (gd_residual_inc_sum hL h0 hw s hs) hin hf).
  Qed.

  (** The same, as [‖w(t) - ŵ ln t - w̃‖ ≤ C] for [t ≥ 1]. *)
  Theorem gd_residual_bounded `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh) (f : nat -> R) (F : R) (hf : forall T, sum_range f T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    : {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    destruct (gd_residual_sq_bounded hL h0 hwh f F hf hin) as [C hC].
    exists (1 + C). intros [|t] ht; [destruct (not_lt_zero_r 0 ht)|].
    exact (norm_le_of_sq_le (r t) C (hC t)).
  Qed.

  (** With one point, the bounded residual gives the direction
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖], through [gd_direction] with [‖w̃‖] folded
      into the constant. *)
  Theorem gd_direction_of_inner `{ExcludedMiddle} (i0 : Fin N) (hL : data_sq X / 4 ≤ L)
    (h0 : 0 < L) (hwh : IsMaxMargin X wh) (f : nat -> R) (F : R)
    (hf : forall T, sum_range f T ≤ F) (hin : forall t, dot (r (S t) - r t) (r t) ≤ f t)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    destruct (gd_residual_bounded hL h0 hwh f F hf hin) as [C hC].
    refine (gd_direction X i0 L w0 wh hwh (C + norm sqrt wt) _ eps he).
    intros t ht.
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

End Descent.
