(** The bounded residual of gradient descent on separable data, from a
    summable inner-product bound. For the gradient-descent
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
    [ℓ'(u) = -σ(-u)] (DeepLearning LogisticTail).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Theorem 9 (p. 15) and its proof in
    Appendix A.2, eqs. 30-36 (pp. 17-18), and eq. 41 of Appendix A.5
    (p. 21), with Lemma 11's eq. 27 taken as a hypothesis in summable
    form; there for any step [η < 2 β⁻¹ σ_max⁻²(X)] and residual
    [w(t) - ŵ log t - w̃], here for step [1/L] and the index shifted by
    one so that [ln] is taken at [t + 1 ≥ 1]. The telescoped eq. 30
    for any sequence of vectors is DeepLearning ResidualSequence's
    [residual_sq_le]. The bounds from [loss_residual_inc_sum] on are
    under [ExcludedMiddle].

    Contents:
    1. Gradient descent on any loss
    2. Eq. 41 point by point

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations OrderedSquares RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt Ln Series AbsoluteSeries HarmonicSeries InverseSquares.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LossRisk MaxMargin ImplicitBias ResidualSequence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Gradient descent on any loss *)

(** The residual [r(t) = w(t+1) - ŵ ln (t+1) - w̃] of eq. 21 for the
    gradient-descent iterates of the risk of a loss with derivative
    [dl], the index shifted by one. *)
Definition loss_residual `{lem : ExcludedMiddle} `{ua : Univalence}
    {d N : nat} (X : Fin N -> fvec (R := R) d) (dl : R -> R) (L : R)
  (w0 wh wt : fvec (R := R) d) (t : nat) : fvec (R := R) d
  := gd_iter L (loss_grad X dl) w0 (S t) - (scalar (ln (INR (S t))) wh + wt).

Section Loss.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (dl : R -> R) (L : R)
    (w0 wh wt : fvec (R := R) d).

  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (loss_residual X dl L w0 wh wt).

  Example loss_residual_at `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
    : r t = gd_iter L (loss_grad X dl) w0 (S t) - (scalar (ln (INR (S t))) wh + wt)
    := idpath.

  (** [r(t+1) - r(t) = -∇L(w(t+1))/L - ŵ (ln (t+2) - ln (t+1))]. *)
  Lemma loss_residual_step `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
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
    cring_paths.
  Qed.

  (** [⟨ŵ, ∇L(v)⟩ ≤ 0] when [ℓ' ≤ 0] and every margin of [ŵ] is
      nonnegative: eq. 32. *)
  Lemma dot_wh_loss_grad_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hdl : forall u, dl u ≤ 0) (hwh : forall i, 0 ≤ dot (X i) wh)
    (v : fvec (R := R) d)
    : dot wh (loss_grad X dl v) ≤ 0.
  Proof.
    rewrite (dot_loss_grad _).
    assert (k : 0 ≤ sum_fin N (fun i => - dl (dot (X i) v) * dot wh (X i))).
    { apply sum_fin_nonneg. intro i. rewrite (dot_comm wh (X i)).
      apply Rmult_le_pos; [pose proof (hdl (dot (X i) v)); linarith | exact (hwh i)]. }
    assert (e : sum_fin N (fun i => dl (dot (X i) v) * dot wh (X i))
                = - sum_fin N (fun i => - dl (dot (X i) v) * dot wh (X i))).
    { rewrite <- sum_fin_neg. apply sum_fin_ext. intro i. cring_paths. }
    rewrite e. linarith.
  Qed.

  (** [‖r(t+1) - r(t)‖² ≤ ‖∇L(w(t+1))‖²/L² + ‖ŵ‖²/(t+1)²]: eq. 31. *)
  Lemma loss_residual_inc_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (h0 : 0 < L) (hdl : forall u, dl u ≤ 0)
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
      by (cfield_paths; repeat split; positivity).
    rewrite e.
    pose proof (Rmult_le_pos _ _ c0 (Rlt_le_incl _ _ (Rinv_pos _ h0))) as cl0.
    pose proof (Rmult_le_compat_l _ _ _ (dot_self_nonneg wh) csq) as k1.
    assert (k2 : 0 ≤ c * / L * - dot wh g) by (apply Rmult_le_pos; [exact cl0 | linarith]).
    assert (ex : - / L * (- / L * dot g g) + - / L * (- c * dot wh g) +
       (- c * (- / L * dot wh g) + - c * (- c * dot wh wh))
       = / L * / L * dot g g + dot wh wh * (c * c) - 2 * (c * / L * - dot wh g)) by cring_paths.
    rewrite ex. linarith.
  Qed.

  (** For a nonnegative [L]-smooth risk [f] with gradient [∇L], the
      squared increments sum to at most [2 f(w(0))/L + ‖ŵ‖² s], with
      [s = Σ 1/k²]: eq. 34. *)
  Lemma loss_residual_inc_sum `{lem : ExcludedMiddle} `{ua : Univalence} (f : fvec (R := R) d -> R)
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
      by (cfield_paths; repeat split; positivity).
    rewrite e in k4. linarith.
  Qed.

  Context (f : fvec (R := R) d -> R) (hf : IsSmoothVec L f (loss_grad X dl)) (f0 : forall v, 0 ≤ f v)
    (h0 : 0 < L) (hdl : forall u, dl u ≤ 0).

  (** Theorem 9's bounded residual from eq. 27 in summable form: if
      [⟨r(t+1) - r(t), r(t)⟩ ≤ g(t)] and the partial sums of [g] are
      bounded, then so is [‖r(t)‖²] (eqs. 34-36). *)
  Theorem loss_residual_sq_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin X wh) (g : nat -> R) (F : R) (hg : forall T, sum_range g T ≤ F)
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
  Theorem loss_residual_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin X wh) (g : nat -> R) (F : R) (hg : forall T, sum_range g T ≤ F)
    (hin : forall t, dot (r (S t) - r t) (r t) ≤ g t)
    : {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    destruct (loss_residual_sq_bounded hwh g F hg hin) as [C hC].
    exists (1 + C). intros [|t] ht; [destruct (not_lt_zero_r 0 ht)|].
    exact (norm_le_of_sq_le (r t) C (hC t)).
  Qed.

  (** With one point, a residual bounded by [C] gives the direction
      [w(t)/‖w(t)‖ → ŵ/‖ŵ‖], with [‖w̃‖] folded into the constant. *)
  Theorem loss_direction_of_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin X wh) (i0 : Fin N) (C : R)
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
        cring_paths. }
      rewrite e. pose proof (hC t ht) as hc. change (inner_norm dot u ≤ C) in hc.
      pose proof (inner_norm_triangle dot u wt) as k.
      change (inner_norm dot (u + wt) ≤ C + inner_norm dot wt).
      linarith.
  Qed.

  (** The direction from eq. 27 in summable form. *)
  Theorem loss_direction_of_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin X wh) (i0 : Fin N) (g : nat -> R) (F : R)
    (hg : forall T, sum_range g T ≤ F) (hin : forall t, dot (r (S t) - r t) (r t) ≤ g t)
    (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    destruct (loss_residual_bounded hwh g F hg hin) as [C hC].
    exact (loss_direction_of_bounded hwh i0 C hC eps he).
  Qed.

End Loss.

(** * 2. Eq. 41 point by point *)

Section Points.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (dl : R -> R) (L : R)
    (w0 wh wt : fvec (R := R) d) (beta : Fin N -> R).

  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (loss_residual X dl L w0 wh wt).

  (** [⟨xᵢ, w(t+1)⟩ = zᵢ + ⟨xᵢ, ŵ⟩ ln τ + ⟨xᵢ, w̃⟩], with
      [zᵢ = ⟨xᵢ, r(t)⟩] and [τ = t + 1]. *)
  Lemma loss_margin_split `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) (i : Fin N)
    : dot (X i) (w (S t)) = dot (X i) (r t) + ln (INR (S t)) * dot (X i) wh + dot (X i) wt.
  Proof.
    assert (e : w (S t) = r t + scalar (ln (INR (S t))) wh + wt).
    { apply path_forall; intro j.
      change (w (S t) j
              = w (S t) j - (ln (INR (S t)) * wh j + wt j) + ln (INR (S t)) * wh j + wt j).
      cring_paths. }
    rewrite e, !dot_plus_r, dot_scalar_r. reflexivity.
  Qed.

  (** Eq. 41: when [ŵ = Σᵢ βᵢ xᵢ], [⟨r(t+1) - r(t), r(t)⟩] is a sum
      over the points. *)
  Lemma loss_inner_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hb : wh = fvec_rec N X beta) (t : nat)
    : dot (r (S t) - r t) (r t)
      = sum_fin N (fun i => - / L * dl (dot (X i) (w (S t))) * dot (X i) (r t)
          + - (ln (INR (S (S t))) - ln (INR (S t))) * (beta i * dot (X i) (r t))).
  Proof.
    rewrite loss_residual_step, dot_plus_l, !dot_scalar_l, (dot_comm _ (r t)), (dot_loss_grad _),
      (ap (fun u => dot u (r t)) hb : dot wh (r t) = _), dot_fvec_rec_l, sum_fin_plus, <- !sum_fin_mult_l.
    assert (e : sum_fin N (fun i => - / L * dl (dot (X i) (w (S t))) * dot (X i) (r t))
                = - / L * sum_fin N (fun i => dl (dot (X i) (w (S t))) * dot (r t) (X i))).
    { rewrite sum_fin_mult_l. apply ap. apply path_forall; intro i.
      rewrite (dot_comm (r t) (X i)). cring_paths. }
    rewrite e. reflexivity.
  Qed.

End Points.
