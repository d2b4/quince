(** Theorem 9 of Soudry et al. for the logistic loss: with its
    genericity conditions as hypotheses, the gradient-descent residual
    [w(t) - ŵ ln t - w̃] is bounded and [w(t)/‖w(t)‖ → ŵ/‖ŵ‖].

    The hypotheses are a support set [S] with [⟨xᵢ, ŵ⟩ = 1] on [S] and
    [> 1] off it, multipliers [αᵢ] with [ŵ = Σ_{i∈S} αᵢ xᵢ], and a [w̃]
    with [exp(-⟨xᵢ, w̃⟩)/L = αᵢ] on [S] (eq. 19 with [η = 1/L]). With
    [τ = t + 1], [zᵢ = ⟨xᵢ, r(t)⟩] and [aᵢ = exp(-⟨xᵢ, w̃⟩)], the inner
    product [⟨r(t+1) - r(t), r(t)⟩] is a sum over the points
    ([gd_inner_sum]) of [(σ(-uᵢ) - c aᵢ) zᵢ / L] on [S] and
    [σ(-uᵢ) zᵢ / L] off it, where [uᵢ = ⟨xᵢ, w(t+1)⟩] and
    [c = ln (τ+1) - ln τ]. Since [exp(-uᵢ) = aᵢ τ^(-⟨xᵢ, ŵ⟩) e^(-zᵢ)]
    ([gd_margin_split]), a support point's term is at most
    [(aᵢ + aᵢ³)/τ²] once [τ ≥ 2 aᵢ] ([support_term_le], by the sign
    of [zᵢ]: [support_pos_le], [support_neg_le]), and another point's
    at most [aᵢ τ^(-⟨xᵢ, ŵ⟩)] ([nonsupport_term_le], as
    [z e^(-z) ≤ 1]). Both are summable in [t] (InverseSquares and
    Analysis PSeries), which is eq. 27 from some [t₁] on; the
    residual's bound for a hypothesis holding from [t₁] on is
    [residual_sq_le_from], and with DeepLearning ResidualBound it gives
    [logistic_residual_bounded] and [logistic_direction].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Theorem 9 (p. 15), whose proof goes
    through Lemma 11 (p. 17, proved in Appendix A.5, pp. 20-25) for any
    loss with an exponential tail; here, for the logistic loss, the
    terms of eq. 41 are bounded point by point with the exact identity
    [ŵ = (1/L) Σ_{i∈S} aᵢ xᵢ], as in the simple proof of A.1 (eqs.
    23-25, p. 16), and the genericity that Lemma 12 gives for almost
    every dataset is assumed.

    Contents:
    1. Bounds on one point's term
    2. A residual bounded from some time on
    3. Gradient descent

    Layer: DeepLearning.
    Dependencies: DeepLearning Sigmoidal, LogisticSeparable,
    LogisticSmooth, MaxMargin, ImplicitBias, ResidualBound;
    Optimization GradientDescent; Topology InnerNorm; Analysis Sqrt,
    Exp, Ln, Rpower, Series, AbsoluteSeries, HarmonicSeries, InverseSquares,
    PSeries;
    LinearAlgebra DotProduct, EuclideanNorm, InnerProduct; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Algebra Module, FreeModule; Reals
    Axioms, Derived, Ring, Order, Inequalities, Archimedean; Numbers
    Linarith; Hierarchy FinSets, Operations, Notations, Orders, RangeSum;
    HoTT Basics, Types, ExcludedMiddle, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt Exp Ln Rpower Series AbsoluteSeries HarmonicSeries
  InverseSquares PSeries.
From Quince.Topology Require Import InnerNorm.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable LogisticSmooth MaxMargin
  ImplicitBias ResidualBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Bounds on one point's term *)

(** [σ(-u) = e^(-u) / (1 + e^(-u))]. *)
Lemma logistic_neg_exp (u : R) : logistic (- u) = exp (- u) * / (1 + exp (- u)).
Proof.
  unfold logistic. rewrite Ropp_involutive.
  pose proof (exp_pos u) as p.
  rewrite exp_Ropp. field_paths. split; apply Rlt_Req_neq'; [exact p|].
  change (0 < exp u + 1). pose proof Rlt_0_1. linarith.
Qed.

(** A support point with [z ≥ 0]: [(aE/(τ + aE) - c a) z ≤ a/τ²] for
    [E = e^(-z)] and [c ≥ 1/(τ + 1)]. *)
Lemma support_pos_le (a t c z : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : / (t + 1) ≤ c) (hz : 0 ≤ z)
  (E : R) (hE : E = exp (- z))
  : (a * E * / (t + a * E) - c * a) * z ≤ a * / (t * t).
Proof.
  assert (t0 : 0 < t) by (pose proof Rlt_0_1; linarith).
  assert (t1 : 0 < t + 1) by (pose proof Rlt_0_1; linarith).
  assert (z1 : 0 < 1 + z) by (pose proof Rlt_0_1; linarith).
  assert (E0 : 0 < E) by (rewrite hE; apply exp_pos).
  assert (E1 : E * (1 + z) ≤ 1).
  { pose proof (exp_ineq1_le z) as k. rewrite hE.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- z))) k) as m.
    rewrite <- exp_plus, Rplus_opp_l, exp_0 in m. exact m. }
  assert (s1 : / (t + a * E) ≤ / t).
  { apply Rinv_le_contravar; [exact t0|].
    pose proof (Rmult_lt_0_compat _ _ ha E0). linarith. }
  assert (s3 : E ≤ / (1 + z)).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ z1)) E1) as m.
    assert (e : E * (1 + z) * / (1 + z) = E) by (field_paths; exact (Rlt_Req_neq' _ z1)).
    assert (e2 : 1 * / (1 + z) = / (1 + z)) by ring_paths. rewrite e, e2 in m. exact m. }
  assert (s2 : a * / (t + 1) ≤ c * a)
    by (rewrite (Rmult_comm c a); exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) hc)).
  assert (aE0 : 0 ≤ a * E) by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ ha E0)).
  pose proof (Rmult_le_compat_l _ _ _ aE0 s1) as m1.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) s3) as m3.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ t0)) m3) as m4.
  assert (k : a * E * / (t + a * E) - c * a ≤ a * / (1 + z) * / t - a * / (t + 1)) by linarith.
  pose proof (Rmult_le_compat_r _ _ _ hz k) as m5.
  assert (e : / (t * t) - (z * / (t * (1 + z)) - z * / (t + 1))
              = (t * t * z * z + t + 1 + z) * / (t * t * (1 + z) * (t + 1)))
    by (field_paths; repeat split; apply Rlt_Req_neq'; assumption).
  assert (n0 : 0 ≤ (t * t * z * z + t + 1 + z) * / (t * t * (1 + z) * (t + 1))).
  { apply Rmult_le_pos.
    - pose proof (Rle_0_sqr (t * z)) as q.
      assert (e' : t * z * (t * z) = t * t * z * z) by ring_paths.
      rewrite e' in q. linarith.
    - apply Rlt_le_incl, Rinv_pos. repeat apply Rmult_lt_0_compat; assumption. }
  assert (k2 : z * / (t * (1 + z)) - z * / (t + 1) ≤ / (t * t)) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) k2) as m6.
  assert (e3 : (a * / (1 + z) * / t - a * / (t + 1)) * z
               = a * (z * / (t * (1 + z)) - z * / (t + 1)))
    by (field_paths; repeat split; apply Rlt_Req_neq'; assumption).
  rewrite e3 in m5. linarith.
Qed.

(** A support point with [z < 0]: [(aE/(τ + aE) - c a) z ≤ a³/τ²] for
    [c ≤ 1/τ] and [τ ≥ 2a]. *)
Lemma support_neg_le (a t c z : R) (ha : 0 < a) (ht : 1 ≤ t) (h2a : 2 * a ≤ t) (hc : c ≤ / t)
  (hz : z < 0) (E : R) (hE : E = exp (- z))
  : (a * E * / (t + a * E) - c * a) * z ≤ a * a * a * / (t * t).
Proof.
  assert (t0 : 0 < t) by (pose proof Rlt_0_1; linarith).
  assert (E0 : 0 < E) by (rewrite hE; apply exp_pos).
  set (y := - z). assert (y0 : 0 < y) by (unfold y; linarith).
  assert (Ey : 1 + y ≤ E) by (rewrite hE; exact (exp_ineq1_le y)).
  assert (D0 : 0 < t + a * E) by (pose proof (Rmult_lt_0_compat _ _ ha E0); linarith).
  set (N := t + a * E - t * E).
  assert (eN : a * / t - a * E * / (t + a * E) = a * N * / (t * (t + a * E)))
    by (unfold N; field_paths; split; apply Rlt_Req_neq'; assumption).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) hc) as hca.
  assert (s1 : (a * E * / (t + a * E) - c * a) * z ≤ a * N * / (t * (t + a * E)) * y).
  { rewrite <- eN.
    assert (k : c * a - a * E * / (t + a * E) ≤ a * / t - a * E * / (t + a * E))
      by (rewrite (Rmult_comm c a); linarith).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ y0) k) as m.
    assert (e1 : (a * E * / (t + a * E) - c * a) * z = (c * a - a * E * / (t + a * E)) * y)
      by (unfold y; ring_paths).
    rewrite e1. exact m. }
  assert (r0 : 0 ≤ a * a * a * / (t * t)).
  { apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]; exact (Rlt_le_incl _ _ ha)|].
    exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ t0 t0))). }
  assert (tD : 0 < t * (t + a * E)) by exact (Rmult_lt_0_compat _ _ t0 D0).
  destruct (Rle_lt_dec N 0) as [n0 | n0].
  - assert (q : 0 ≤ a * (- N) * / (t * (t + a * E)) * y).
    { apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|].
      - exact (Rlt_le_incl _ _ ha).
      - linarith.
      - exact (Rlt_le_incl _ _ (Rinv_pos _ tD)).
      - exact (Rlt_le_incl _ _ y0). }
    assert (e : a * (- N) * / (t * (t + a * E)) * y = - (a * N * / (t * (t + a * E)) * y))
      by ring_paths.
    rewrite e in q. linarith.
  - assert (i1 : / (t * (t + a * E)) ≤ / (t * t)).
    { apply Rinv_le_contravar; [exact (Rmult_lt_0_compat _ _ t0 t0)|].
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ t0)|].
      pose proof (Rmult_lt_0_compat _ _ ha E0). linarith. }
    assert (aNy : 0 ≤ a * N * y)
      by (apply Rmult_le_pos; [apply Rmult_le_pos|]; apply Rlt_le_incl; assumption).
    pose proof (Rmult_le_compat_l _ _ _ aNy i1) as m1.
    assert (ta : 0 ≤ t - a) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ ta Ey) as m2.
    assert (hN : N ≤ a - (t - a) * y).
    { unfold N. assert (e : t + a * E - t * E = t - (t - a) * E) by ring_paths. rewrite e.
      assert (e' : (t - a) * (1 + y) = t - a + (t - a) * y) by ring_paths.
      rewrite e' in m2. linarith. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ y0) hN) as m3.
    pose proof (Rle_0_sqr y) as yy.
    assert (th : 1 ≤ 2 * (t - a)) by linarith.
    pose proof (Rmult_le_compat_r _ _ _ yy th) as m4.
    pose proof (Rle_0_sqr (y - a)) as m5.
    assert (e5 : (y - a) * (y - a) = y * y - 2 * (a * y) + a * a) by ring_paths.
    rewrite e5 in m5.
    assert (e6 : (a - (t - a) * y) * y = a * y - (t - a) * (y * y)) by ring_paths.
    rewrite e6 in m3.
    assert (e7 : 2 * (t - a) * (y * y) = 2 * ((t - a) * (y * y))) by ring_paths.
    rewrite e7 in m4.
    assert (Ny : N * y ≤ a * a) by (pose proof (Rmult_lt_0_compat _ _ ha ha); linarith).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) Ny) as m6.
    pose proof (Rmult_le_compat_r _ _ _
                  (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ t0 t0))) m6) as m7.
    assert (e8 : a * N * / (t * (t + a * E)) * y = a * N * y * / (t * (t + a * E)))
      by ring_paths.
    assert (e9 : a * (N * y) = a * N * y) by ring_paths.
    assert (e10 : a * (a * a) = a * a * a) by ring_paths.
    rewrite e9, e10 in m7. rewrite e8 in s1. linarith.
Qed.

(** A support point's term: [(σ(-u) - c a) z ≤ (a + a³)/τ²] when
    [e^(-u) = (a/τ) e^(-z)], [1/(τ + 1) ≤ c ≤ 1/τ] and [τ ≥ 2a]. *)
Lemma support_term_le (a t c u z : R) (ha : 0 < a) (ht : 1 ≤ t) (h2a : 2 * a ≤ t)
  (hc1 : / (t + 1) ≤ c) (hc2 : c ≤ / t) (hu : exp (- u) = a * / t * exp (- z))
  : (logistic (- u) - c * a) * z ≤ (a + a * a * a) * / (t * t).
Proof.
  assert (t0 : 0 < t) by (pose proof Rlt_0_1; linarith).
  pose proof (exp_pos (- z)) as E0.
  assert (e : logistic (- u) = a * exp (- z) * / (t + a * exp (- z))).
  { rewrite logistic_neg_exp, hu. field_paths.
    split; apply Rlt_Req_neq'; [pose proof (Rmult_lt_0_compat _ _ ha E0); linarith | exact t0]. }
  rewrite e.
  pose proof (Rinv_pos _ (Rmult_lt_0_compat _ _ t0 t0)) as tt.
  assert (p : 0 ≤ a * / (t * t))
    by (apply Rmult_le_pos; apply Rlt_le_incl; assumption).
  assert (p3 : 0 ≤ a * a * a * / (t * t))
    by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos|]|]; apply Rlt_le_incl;
        assumption).
  assert (e2 : (a + a * a * a) * / (t * t) = a * / (t * t) + a * a * a * / (t * t))
    by ring_paths.
  rewrite e2.
  destruct (Rle_lt_dec 0 z) as [hz | hz].
  - pose proof (support_pos_le a t c z ha ht hc1 hz _ idpath). linarith.
  - pose proof (support_neg_le a t c z ha ht h2a hc2 hz _ idpath). linarith.
Qed.

(** Another point's term: [σ(-u) z ≤ K] when [e^(-u) = K e^(-z)],
    as [z e^(-z) ≤ 1]. *)
Lemma nonsupport_term_le (K u z : R) (hK : 0 ≤ K) (hu : exp (- u) = K * exp (- z))
  : logistic (- u) * z ≤ K.
Proof.
  pose proof (logistic_pos (- u)) as p.
  destruct (Rle_lt_dec z 0) as [hz | hz].
  - assert (q : 0 ≤ logistic (- u) * (- z))
      by (apply Rmult_le_pos; [exact (Rlt_le_incl _ _ p) | linarith]).
    assert (e : logistic (- u) * (- z) = - (logistic (- u) * z)) by ring_paths.
    rewrite e in q. linarith.
  - pose proof (exp_pos (- u)) as eu.
    assert (s : logistic (- u) ≤ exp (- u)).
    { rewrite logistic_neg_exp.
      assert (i : / (1 + exp (- u)) ≤ 1).
      { assert (e1 : (1 : R) = / 1) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_1)).
        pose proof (Rinv_le_contravar 1 (1 + exp (- u)) Rlt_0_1 ltac:(linarith)) as k.
        rewrite <- e1 in k. exact k. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ eu) i) as m.
      assert (e2 : exp (- u) * 1 = exp (- u)) by ring_paths. rewrite e2 in m. exact m. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hz) s) as m.
    assert (E1 : exp (- z) * z ≤ 1).
    { pose proof (exp_ineq1_le z) as k.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- z))) k) as m'.
      rewrite <- exp_plus, Rplus_opp_l, exp_0 in m'.
      pose proof (exp_pos (- z)). linarith. }
    pose proof (Rmult_le_compat_l _ _ _ hK E1) as m2.
    rewrite hu in m. linarith.
Qed.

(** * 2. A residual bounded from some time on *)

Section From.

  Context `{Funext} {d : nat}.

  (** [residual_sq_le] with the inner-product bound from [t₁] on and
      [f ≥ 0]: then [‖r(T)‖²] is at most the squares up to [t₁] plus
      the bound from [t₁]. *)
  Lemma residual_sq_le_from (r : nat -> fvec (R := R) d) (t1 : nat) (C0 F : R)
    (f : nat -> R) (f0 : forall t, 0 ≤ f t)
    (hinc : forall T, sum_range (fun t => dot (r (S t) - r t) (r (S t) - r t)) T ≤ C0)
    (hin : forall t, (t1 <= t)%nat -> dot (r (S t) - r t) (r t) ≤ f t)
    (hf : forall T, sum_range f T ≤ F) (T : nat)
    : dot (r T) (r T)
      ≤ sum_range (fun k => dot (r k) (r k)) t1 + (dot (r t1) (r t1) + C0 + 2 * F).
  Proof.
    pose proof (sum_range_nonneg (fun k => dot (r k) (r k)) t1 (fun k _ => dot_self_nonneg (r k)))
      as s0.
    set (r' := fun k => r (k + t1)%nat).
    assert (hinc' : forall T, sum_range (fun t => dot (r' (S t) - r' t) (r' (S t) - r' t)) T
                              ≤ C0).
    { intro T'. refine (Rle_trans _ _ _ _ (hinc (t1 + T')%nat)).
      rewrite sum_range_add.
      pose proof (sum_range_nonneg (fun t => dot (r (S t) - r t) (r (S t) - r t)) t1
                    (fun t _ => dot_self_nonneg (r (S t) - r t))).
      assert (e : sum_range (fun t => dot (r' (S t) - r' t) (r' (S t) - r' t)) T'
                  = sum_range (fun i => dot (r (S (t1 + i)) - r (t1 + i)%nat)
                                          (r (S (t1 + i)) - r (t1 + i)%nat)) T').
      { apply ap10. apply ap. apply path_forall; intro i.
        change (dot (r (S (i + t1)) - r (i + t1)%nat) (r (S (i + t1)) - r (i + t1)%nat)
                = dot (r (S (t1 + i)) - r (t1 + i)%nat) (r (S (t1 + i)) - r (t1 + i)%nat)).
        rewrite (nat_add_comm i t1). reflexivity. }
      rewrite e. linarith. }
    assert (hf' : forall T, sum_range (fun k => f (k + t1)%nat) T ≤ F).
    { intro T'. refine (Rle_trans _ _ _ _ (hf (t1 + T')%nat)).
      rewrite sum_range_add. pose proof (sum_range_nonneg f t1 (fun k _ => f0 k)).
      assert (e : sum_range (fun k => f (k + t1)%nat) T' = sum_range (fun i => f (t1 + i)%nat) T').
      { apply ap10. apply ap. apply path_forall; intro i. rewrite (nat_add_comm i t1).
        reflexivity. }
      rewrite e. linarith. }
    assert (hin' : forall t, dot (r' (S t) - r' t) (r' t) ≤ f (t + t1)%nat)
      by (intro t; exact (hin (t + t1)%nat (leq_add_l t1 t))).
    destruct (Rle_lt_dec (INR t1) (INR T)) as [h | h].
    - pose proof (residual_sq_le r' C0 F _ hinc' hin' hf' (T - t1)%nat) as k.
      unfold r' in k. rewrite (nat_add_sub_l_cancel (INR_le_inv _ _ h)) in k.
      change (dot (r t1) (r t1)) with (dot (r (0 + t1)%nat) (r (0 + t1)%nat)). linarith.
    - pose proof (INR_lt_inv _ _ h) as hT.
      pose proof (sum_range_le_length (fun k => dot (r k) (r k)) (fun k => dot_self_nonneg (r k))
                    (S T) t1 hT) as k.
      unfold sum_range in k. rewrite fold_range_succ in k.
      change (sum_range (fun k => dot (r k) (r k)) T + dot (r T) (r T)
              ≤ sum_range (fun k => dot (r k) (r k)) t1) in k.
      pose proof (sum_range_nonneg (fun k => dot (r k) (r k)) T (fun k _ => dot_self_nonneg (r k))).
      pose proof (residual_sq_le r' C0 F _ hinc' hin' hf' 0%nat) as k0.
      pose proof (dot_self_nonneg (r t1)).
      unfold r' in k0. change (dot (r t1) (r t1) ≤ dot (r t1) (r t1) + C0 + 2 * F) in k0.
      linarith.
  Qed.

End From.

(** * 3. Gradient descent *)

Section Descent.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (L : R)
    (w0 wh wt : fvec (R := R) d) (supp : Fin N -> Bool) (alpha : Fin N -> R).

  Local Notation w := (gd_iter L (emp_grad X) w0).
  Local Notation r := (gd_residual X L w0 wh wt).

  (** [aᵢ = exp(-⟨xᵢ, w̃⟩)]. *)
  Definition kkt_weight (i : Fin N) : R := exp (- dot (X i) wt).

  Example kkt_weight_at (i : Fin N) : kkt_weight i = exp (- dot (X i) wt) := idpath.

  (** The multiplier of point [i], [αᵢ] on [S] and [0] off it. *)
  Definition kkt_mult (i : Fin N) : R := if supp i then alpha i else 0.

  Example kkt_mult_at (i : Fin N) : kkt_mult i = (if supp i then alpha i else 0) := idpath.

  (** [⟨xᵢ, w(t+1)⟩ = zᵢ + ⟨xᵢ, ŵ⟩ ln τ + ⟨xᵢ, w̃⟩]. *)
  Lemma gd_margin_split (t : nat) (i : Fin N)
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
  Lemma dot_wh_kkt (hKKT : wh = sum_fin N (fun i => scalar (kkt_mult i) (X i)))
    (v : fvec (R := R) d)
    : dot wh v = sum_fin N (fun i => kkt_mult i * dot (X i) v).
  Proof.
    rewrite hKKT, dot_sum_fin_l. apply ap. apply path_forall; intro i. apply dot_scalar_l.
  Qed.

  (** Eq. 41: [⟨r(t+1) - r(t), r(t)⟩] point by point. *)
  Lemma gd_inner_sum (hKKT : wh = sum_fin N (fun i => scalar (kkt_mult i) (X i))) (t : nat)
    : dot (r (S t) - r t) (r t)
      = sum_fin N (fun i => / L * logistic (- dot (X i) (w (S t))) * dot (X i) (r t)
          + - (ln (INR (S (S t))) - ln (INR (S t))) * (kkt_mult i * dot (X i) (r t))).
  Proof.
    rewrite gd_residual_step, dot_plus_l, !dot_scalar_l, (dot_comm _ (r t)), dot_emp_grad,
      (dot_wh_kkt hKKT), sum_fin_plus, <- !sum_fin_mult_l.
    assert (e : sum_fin N (fun i => logistic (- dot (X i) (w (S t))) * dot (r t) (X i))
                = sum_fin N (fun i => logistic (- dot (X i) (w (S t))) * dot (X i) (r t))).
    { apply ap. apply path_forall; intro i. rewrite (dot_comm (r t) (X i)). reflexivity. }
    rewrite e.
    assert (e2 : sum_fin N (fun i => / L * logistic (- dot (X i) (w (S t))) * dot (X i) (r t))
                 = / L * sum_fin N (fun i => logistic (- dot (X i) (w (S t))) * dot (X i) (r t))).
    { rewrite sum_fin_mult_l. apply ap. apply path_forall; intro i. ring_paths. }
    rewrite e2. ring_paths.
  Qed.

  (** The bound on point [i]'s term at time [t]. *)
  Definition kkt_bound (t : nat) (i : Fin N) : R
    := / L * (if supp i then (kkt_weight i + kkt_weight i * kkt_weight i * kkt_weight i)
                          * / (INR (S t) * INR (S t))
              else kkt_weight i * Rpower (INR (S t)) (- dot (X i) wh)).

  Example kkt_bound_at (t : nat) (i : Fin N)
    : kkt_bound t i
      = / L * (if supp i then (kkt_weight i + kkt_weight i * kkt_weight i * kkt_weight i)
                           * / (INR (S t) * INR (S t))
               else kkt_weight i * Rpower (INR (S t)) (- dot (X i) wh))
    := idpath.

  Lemma kkt_bound_nonneg (h0 : 0 < L) (t : nat) (i : Fin N) : 0 ≤ kkt_bound t i.
  Proof.
    pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kkt_weight i) in a0.
    apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (Rinv_pos _ h0))|].
    destruct (supp i); apply Rmult_le_pos; apply Rlt_le_incl.
    - pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ a0 a0) a0). linarith.
    - exact (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos t) (INR_S_pos t))).
    - exact a0.
    - apply Rpower_pos.
  Qed.

  Context (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                         * (supp i = false -> 1 < dot (X i) wh))
    (hKKT : wh = sum_fin N (fun i => scalar (kkt_mult i) (X i)))
    (hwt : forall i, supp i = true -> / L * kkt_weight i = alpha i).

  (** Each point's term is at most [kkt_bound] once [τ ≥ 2 aᵢ]. *)
  Lemma gd_term_le (h0 : 0 < L) (t : nat) (i : Fin N)
    (h2a : 2 * kkt_weight i ≤ INR (S t))
    : / L * logistic (- dot (X i) (w (S t))) * dot (X i) (r t)
      + - (ln (INR (S (S t))) - ln (INR (S t))) * (kkt_mult i * dot (X i) (r t))
      ≤ kkt_bound t i.
  Proof.
    pose proof (INR_S_pos t) as tp.
    assert (t1 : 1 ≤ INR (S t)).
    { change (1 ≤ 1 + INR t). pose proof (INR_nonneg t). linarith. }
    set (z := dot (X i) (r t)). set (u := dot (X i) (w (S t))).
    set (a := kkt_weight i). set (c := ln (INR (S (S t))) - ln (INR (S t))).
    pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < a) in a0.
    pose proof (gd_margin_split t i) as hu.
    change (u = z + ln (INR (S t)) * dot (X i) wh + dot (X i) wt) in hu.
    unfold kkt_bound, kkt_mult. change (kkt_weight i) with a.
    destruct (hS i) as [hS1 hS0]. recall (supp i) as b eqn:si. rewrite si. destruct b.
    - rewrite <- (hwt i si). change (kkt_weight i) with a.
      rewrite (hS1 si) in hu.
      assert (eu : exp (- u) = a * / INR (S t) * exp (- z)).
      { assert (e1 : - u = - dot (X i) wt + - ln (INR (S t)) + - z) by (rewrite hu; ring_paths).
        rewrite e1, !exp_plus, (exp_Ropp (ln (INR (S t)))), exp_ln; [|exact tp].
        unfold a, kkt_weight. ring_paths. }
      pose proof (ln_succ_lower t) as cl. pose proof (ln_succ_step t) as cu. fold c in cl, cu.
      assert (cl' : / (INR (S t) + 1) ≤ c).
      { assert (e : INR (S t) + 1 = INR (S (S t)))
          by (change (INR (S t) + 1 = 1 + INR (S t)); ring_paths).
        rewrite e. exact cl. }
      pose proof (support_term_le a (INR (S t)) c u z a0 t1 h2a cl' cu eu) as k.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ h0)) k) as m.
      assert (e : / L * logistic (- u) * z + - c * (/ L * a * z)
                  = / L * ((logistic (- u) - c * a) * z)) by ring_paths.
      rewrite e. exact m.
    - set (m := dot (X i) wh) in *.
      assert (eu : exp (- u) = a * Rpower (INR (S t)) (- m) * exp (- z)).
      { rewrite hu. unfold a, kkt_weight, Rpower. rewrite <- !exp_plus. apply ap. ring_paths. }
      assert (K0 : 0 ≤ a * Rpower (INR (S t)) (- m))
        by (apply Rmult_le_pos; apply Rlt_le_incl; [exact a0 | apply Rpower_pos]).
      pose proof (nonsupport_term_le _ u z K0 eu) as k.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ h0)) k) as m'.
      assert (e : / L * logistic (- u) * z + - c * (0 * z) = / L * (logistic (- u) * z))
        by ring_paths.
      rewrite e. exact m'.
  Qed.

  (** The bounds have bounded partial sums. *)
  Lemma kkt_bound_sum (s : R) (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s)
    (h0 : 0 < L) (T : nat)
    : sum_range (fun t => sum_fin N (kkt_bound t)) T
      ≤ sum_fin N (fun i => / L * (if supp i
          then (kkt_weight i + kkt_weight i * kkt_weight i * kkt_weight i) * s
          else kkt_weight i * (1 + / (dot (X i) wh - 1)))).
  Proof.
    rewrite (sum_fin_hom_pointwise (fun g => sum_range g T)).
    - apply sum_fin_le. intro i.
      pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kkt_weight i) in a0.
      unfold kkt_bound. set (a := kkt_weight i) in *.
      rewrite <- sum_range_mult_l.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rinv_pos _ h0))|].
      destruct (hS i) as [_ hS0]. recall (supp i) as b eqn:si. rewrite si. destruct b.
      + rewrite <- sum_range_mult_l.
        apply Rmult_le_compat_l.
        * pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ a0 a0) a0). linarith.
        * refine (sum_range_le_lim _ _ _ hs T). intro k.
          exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos k) (INR_S_pos k)))).
      + rewrite <- sum_range_mult_l.
        apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ a0)|].
        exact (p_series_le _ (hS0 si) T).
    - induction T as [|T IH]; [reflexivity|].
      unfold sum_range in *. rewrite fold_range_succ, IH. ring_paths.
    - intros f g. unfold sum_range. apply fold_range_op.
  Qed.

  (** Theorem 9 for the logistic loss: the residual
      [w(t) - ŵ ln t - w̃] is bounded. *)
  Theorem logistic_residual_bounded `{ExcludedMiddle} (hL : data_sq X / 4 ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh)
    : merely {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    pose proof (archimedes (2 * sum_fin N kkt_weight)) as hm. strip_truncations.
    destruct hm as [t1 ht1]. apply tr.
    assert (hw : forall i, 0 ≤ dot (X i) wh)
      by (intro i; pose proof (fst hwh i); pose proof Rlt_0_1; linarith).
    destruct inverse_squares_summable as [s hs].
    set (f := fun t => sum_fin N (kkt_bound t)).
    assert (f0 : forall t, 0 ≤ f t)
      by (intro t; apply sum_fin_nonneg; intro i; exact (kkt_bound_nonneg h0 t i)).
    assert (hin : forall t, (t1 <= t)%nat -> dot (r (S t) - r t) (r t) ≤ f t).
    { intros t ht. rewrite (gd_inner_sum hKKT). apply sum_fin_le. intro i.
      apply (gd_term_le h0 t i).
      pose proof (sum_fin_term_le N kkt_weight (fun j => Rlt_le_incl _ _ (exp_pos _)) i) as k.
      pose proof (INR_le _ _ (leq_trans ht (leq_succ_r (leq_refl t)))) as k2.
      linarith. }
    pose proof (residual_sq_le_from r t1 _ _ f f0
                  (gd_residual_inc_sum X L w0 wh wt hL h0 hw s hs) hin
                  (kkt_bound_sum s hs h0)) as hb.
    eexists. intros [|t] ht; [destruct (not_lt_zero_r 0 ht)|].
    exact (norm_le_of_sq_le (r t) _ (hb t)).
  Qed.

  (** With one point, the direction [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem logistic_direction `{ExcludedMiddle} (i0 : Fin N) (hL : data_sq X / 4 ≤ L)
    (h0 : 0 < L) (hwh : IsMaxMargin X wh) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    pose proof (logistic_residual_bounded hL h0 hwh) as hb. strip_truncations.
    destruct hb as [C hC].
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
