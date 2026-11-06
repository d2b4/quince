(** Theorem 9 of Soudry et al. for losses with a tight exponential tail:
    with the genericity conditions as hypotheses, the gradient-descent
    residual [w(t) - ŵ ln t - w̃] is bounded and
    [w(t)/‖w(t)‖ → ŵ/‖ŵ‖].

    The loss [ℓ] satisfies Assumption 2 as in DeepLearning LossDescent,
    and [g = -ℓ'] has a tight exponential tail with [a = c = 1]:
    [g(u) ≤ (1 + e^(-μ₊u)) e^(-u)] for [u > u₊] and
    [g(u) ≥ (1 - e^(-μ₋u)) e^(-u)] for [u > u₋]. With [τ = t + 1],
    [zᵢ = ⟨xᵢ, r(t)⟩], [aᵢ = exp(-⟨xᵢ, w̃⟩)] and
    [uᵢ = ⟨xᵢ, w(t+1)⟩ = zᵢ + ⟨xᵢ, ŵ⟩ ln τ - ln aᵢ], eq. 41
    (DeepLearning ResidualBound) makes [⟨r(t+1) - r(t), r(t)⟩] a sum of
    [(g(uᵢ) - c aᵢ) zᵢ / L] on the support set and [g(uᵢ) zᵢ / L] off
    it, with [c = ln (τ+1) - ln τ]. Once [τ] is large, a support point's
    term is at most [aᵢ/τ² + aᵢ^(1+μ₊) τ^(-1-μ₊)] when [zᵢ ≥ 0]
    ([tail_support_pos_le]); when [zᵢ < 0] it is at most [0] if [uᵢ] is
    below a threshold [M], where [g ≥ δ > 0] by Assumption 2
    ([tail_support_low]), and at most a multiple of [τ^(-1-2μ₋)] above
    it ([tail_support_neg_le]). Another point's term is at most
    [2 aᵢ τ^(-⟨xᵢ, ŵ⟩)] ([tail_nonsupport_le]). All are summable
    (InverseSquares and Analysis PSeries), so the residual is bounded
    ([tail_residual_bounded]) and the direction follows
    ([tail_direction]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Definition 2 and Assumption 3 (p. 3,
    with the normalisation [a = c = 1] stated there), Theorem 9
    (p. 15), and the tail bounds eqs. 39-40 with eq. 41 (Appendix A.5,
    p. 21), whose terms are bounded here point by point with the exact
    identity [ŵ = (1/L) Σ_{i∈S} aᵢ xᵢ] in place of the projection [P₁]
    of A.5; the genericity that Lemma 12 gives for almost every dataset
    is assumed.

    Contents:
    1. Bounds on one point's term
    2. Gradient descent

    Layer: DeepLearning.
    Dependencies: DeepLearning LossRisk, MaxMargin, ResidualBound;
    Optimization GradientDescent; Analysis
    Derivatives, Sqrt, Exp, Ln, Rpower, Series, AbsoluteSeries,
    HarmonicSeries, InverseSquares, PSeries; LinearAlgebra DotProduct,
    EuclideanNorm, InnerProduct; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Algebra Module, FreeModule, FreeModuleRec; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, Archimedean; Numbers Linarith;
    Hierarchy FinSets, Operations, Notations, Orders, RangeSum; HoTT
    Basics, Types, ExcludedMiddle, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Derivatives Sqrt Exp Ln Rpower Series AbsoluteSeries
  HarmonicSeries InverseSquares PSeries.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import LogisticSmooth LossRisk MaxMargin ResidualBound.

Local Open Scope hierarchy_scope.

(** * 1. Bounds on one point's term *)

(** A support point with [z ≥ 0]: [(aE/τ - c a) z ≤ a/τ²] for
    [E = e^(-z)] and [c ≥ 1/(τ + 1)]. *)
Lemma exp_support_pos_le (a t c z : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : / (t + 1) ≤ c)
  (hz : 0 ≤ z) (E : R) (hE : E = exp (- z))
  : (a * E * / t - c * a) * z ≤ a * / (t * t).
Proof.
  assert (t0 : 0 < t) by (pose proof Rlt_0_1; linarith).
  assert (t1 : 0 < t + 1) by (pose proof Rlt_0_1; linarith).
  assert (z1 : 0 < 1 + z) by (pose proof Rlt_0_1; linarith).
  assert (E1 : E * (1 + z) ≤ 1).
  { pose proof (exp_ineq1_le z) as k. rewrite hE.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- z))) k) as m.
    rewrite <- exp_plus, Rplus_opp_l, exp_0 in m. exact m. }
  assert (s3 : E ≤ / (1 + z)).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ z1)) E1) as m.
    assert (e : E * (1 + z) * / (1 + z) = E) by (field_paths; exact (Rlt_Req_neq' _ z1)).
    assert (e2 : 1 * / (1 + z) = / (1 + z)) by ring_paths. rewrite e, e2 in m. exact m. }
  assert (s2 : a * / (t + 1) ≤ c * a)
    by (rewrite (Rmult_comm c a); exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) hc)).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) s3) as m3.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ t0)) m3) as m4.
  assert (k : a * E * / t - c * a ≤ a * / (1 + z) * / t - a * / (t + 1)) by linarith.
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

(** [e^(-u) = (a/τ) e^(-z)] when [u = z + ln τ - ln a]. *)
Lemma exp_margin (a t z u : R) (ha : 0 < a) (t0 : 0 < t) (hu : u = z + ln t - ln a)
  : exp (- u) = a * / t * exp (- z).
Proof.
  assert (e : - u = ln a + - ln t + - z) by (rewrite hu; ring_paths).
  rewrite e, !exp_plus, (exp_Ropp (ln t)), exp_ln, exp_ln; [ring_paths | exact t0 | exact ha].
Qed.

(** A support point with [z ≥ 0], under the upper tail:
    [(g - c a) z ≤ a/τ² + a e^(μ ln a) τ^(-1-μ)]. *)
Lemma tail_support_pos_le (a t c z u mu G : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : / (t + 1) ≤ c)
  (hz : 0 ≤ z) (hu : u = z + ln t - ln a) (hmu : 0 < mu)
  (hG : G ≤ (1 + exp (- (mu * u))) * exp (- u))
  : (G - c * a) * z ≤ a * / (t * t) + a * exp (mu * ln a) * Rpower t (- (1 + mu)).
Proof.
  assert (t0 : 0 < t) by (pose proof Rlt_0_1; linarith).
  pose proof (exp_margin a t z u ha t0 hu) as eu.
  pose proof (exp_support_pos_le a t c z ha ht hc hz _ idpath) as k1.
  set (P := exp (- (mu * u))) in *.
  assert (hP : P ≤ exp (mu * ln a) * exp (- (mu * ln t))).
  { unfold P. rewrite <- exp_plus. apply exp_le. rewrite hu.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hmu) hz).
    assert (e : - (mu * (z + ln t - ln a)) = mu * ln a + - (mu * ln t) - mu * z) by ring_paths.
    rewrite e. linarith. }
  pose proof (Rle_rewrite_l (Rmult_comm _ _) (mul_exp_neg_le_one z)) as Ez.
  pose proof (exp_pos (- (mu * u))) as P0. change (0 < P) in P0.
  assert (k2 : P * exp (- u) * z ≤ exp (mu * ln a) * exp (- (mu * ln t)) * (a * / t)).
  { rewrite eu.
    assert (e : P * (a * / t * exp (- z)) * z = P * (a * / t) * (exp (- z) * z)) by ring_paths.
    rewrite e.
    assert (at0 : 0 ≤ a * / t)
      by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ ha (Rinv_pos _ t0))).
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ P0) at0) Ez) as m.
    pose proof (Rmult_le_compat_r _ _ _ at0 hP) as m2. linarith. }
  assert (e : a * exp (mu * ln a) * Rpower t (- (1 + mu))
              = exp (mu * ln a) * exp (- (mu * ln t)) * (a * / t)).
  { unfold Rpower.
    assert (e1 : - (1 + mu) * ln t = - (mu * ln t) + - ln t) by ring_paths.
    rewrite e1, exp_plus, (exp_Ropp (ln t)), exp_ln; [ring_paths | exact t0]. }
  rewrite e.
  pose proof (Rmult_le_compat_r _ _ _ hz hG) as m.
  assert (e2 : (1 + P) * exp (- u) * z = exp (- u) * z + P * exp (- u) * z) by ring_paths.
  assert (e3 : (exp (- u) - c * a) * z = a * exp (- z) * / t * z - c * a * z)
    by (rewrite eu; ring_paths).
  assert (e4 : (a * exp (- z) * / t - c * a) * z = a * exp (- z) * / t * z - c * a * z)
    by ring_paths.
  assert (e5 : (G - c * a) * z = G * z - c * a * z) by ring_paths.
  rewrite e2 in m. rewrite e5. rewrite e4 in k1.
  assert (e6 : exp (- u) * z = a * exp (- z) * / t * z) by (rewrite eu; ring_paths).
  linarith.
Qed.

(** A support point with [z < 0] where [g ≥ δ] and [a ≤ δ τ]: its term
    is at most [0]. *)
Lemma tail_support_low (a t c z G delta : R) (ha : 0 < a) (t0 : 0 < t) (hc : c ≤ / t)
  (hz : z < 0) (hG : delta ≤ G) (hd : a ≤ delta * t)
  : (G - c * a) * z ≤ 0.
Proof.
  assert (k : a * / t ≤ delta).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ t0)) hd) as m.
    assert (e : delta * t * / t = delta) by (field_paths; exact (Rlt_Req_neq' _ t0)).
    rewrite e in m. exact m. }
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ha) hc) as m.
  assert (q : 0 ≤ (G - c * a) * - z)
    by (apply Rmult_le_pos; [rewrite (Rmult_comm (/ t) a) in m; linarith | linarith]).
  assert (e : (G - c * a) * - z = - ((G - c * a) * z)) by ring_paths.
  rewrite e in q. linarith.
Qed.

(** A support point with [z < 0] under the lower tail, where
    [e^(-μu) ≤ 1/2]: its term is at most
    [2 e^((1+2μ)(ln a + 1)) τ^(-1-2μ)]. *)
Lemma tail_support_neg_le (a t c z u mu G : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : c ≤ / t)
  (hz : z < 0) (hu : u = z + ln t - ln a) (hmu : 0 < mu) (hP : exp (- (mu * u)) ≤ / 2)
  (hG : (1 - exp (- (mu * u))) * exp (- u) ≤ G)
  : (G - c * a) * z
    ≤ 2 * exp ((1 + 2 * mu) * (ln a + 1)) * Rpower t (- (1 + 2 * mu)).
Proof.
  assert (t0 : 0 < t) by (pose proof Rlt_0_1; linarith).
  set (y := - z). assert (y0 : 0 < y) by (unfold y; linarith).
  set (P := exp (- (mu * u))) in *. set (Q := exp (- u)) in *.
  pose proof (exp_pos (- (mu * u))) as P0. change (0 < P) in P0.
  pose proof (exp_pos (- u)) as Q0. change (0 < Q) in Q0.
  assert (eQ : a * / t = Q * exp (- y)).
  { unfold Q. rewrite <- exp_plus.
    assert (e : - u + - y = ln a + - ln t) by (unfold y; rewrite hu; ring_paths).
    rewrite e, exp_plus, (exp_Ropp (ln t)), exp_ln, exp_ln; [reflexivity | exact t0 | exact ha]. }
  assert (Ey : exp (- y) * (1 + y) ≤ 1).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- y))) (exp_ineq1_le y)) as m.
    rewrite <- exp_plus, Rplus_opp_l, exp_0 in m. exact m. }
  pose proof (Rpower_pos t (- (1 + 2 * mu))) as R1.
  pose proof (exp_pos ((1 + 2 * mu) * (ln a + 1))) as R2.
  assert (R0 : 0 ≤ 2 * exp ((1 + 2 * mu) * (ln a + 1)) * Rpower t (- (1 + 2 * mu))).
  { apply Rlt_le_incl. apply Rmult_lt_0_compat; [|exact R1].
    apply Rmult_lt_0_compat; [exact Rlt_0_2 | exact R2]. }
  assert (s1 : (G - c * a) * z ≤ Q * y * (exp (- y) - 1 + P)).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ha) hc) as m.
    rewrite (Rmult_comm (/ t) a), eQ in m.
    assert (k : c * a - G ≤ Q * (exp (- y) - 1 + P)).
    { assert (e : Q * (exp (- y) - 1 + P) = Q * exp (- y) - (1 - P) * Q) by ring_paths.
      rewrite e. linarith. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ y0) k) as m2.
    assert (e : (G - c * a) * z = (c * a - G) * y) by (unfold y; ring_paths).
    assert (e' : Q * (exp (- y) - 1 + P) * y = Q * y * (exp (- y) - 1 + P)) by ring_paths.
    rewrite e, <- e'. exact m2. }
  assert (y1 : 0 < 1 + y) by (pose proof Rlt_0_1; linarith).
  assert (Qy : 0 ≤ Q * y) by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Q0 y0)).
  destruct (Rle_lt_dec P (y * / (1 + y))) as [hy | hy].
  - assert (k : exp (- y) - 1 + P ≤ 0).
    { assert (e : exp (- y) - 1 + y * / (1 + y) = (exp (- y) * (1 + y) - 1) * / (1 + y))
        by (field_paths; exact (Rlt_Req_neq' _ y1)).
      assert (n : (exp (- y) * (1 + y) - 1) * / (1 + y) ≤ 0).
      { assert (q : 0 ≤ (1 - exp (- y) * (1 + y)) * / (1 + y))
          by (apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ y1))]).
        assert (e2 : (1 - exp (- y) * (1 + y)) * / (1 + y)
                     = - ((exp (- y) * (1 + y) - 1) * / (1 + y))) by ring_paths.
        rewrite e2 in q. linarith. }
      linarith. }
    assert (q : 0 ≤ Q * y * - (exp (- y) - 1 + P)) by (apply Rmult_le_pos; [exact Qy | linarith]).
    assert (e : Q * y * - (exp (- y) - 1 + P) = - (Q * y * (exp (- y) - 1 + P))) by ring_paths.
    rewrite e in q. linarith.
  - assert (hy2 : y < P * (1 + y)).
    { pose proof (Rmult_lt_compat_r _ _ _ y1 hy) as m.
      assert (e : y * / (1 + y) * (1 + y) = y) by (field_paths; exact (Rlt_Req_neq' _ y1)).
      rewrite e in m. exact m. }
    assert (Py : P * y ≤ / 2 * y) by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ y0) hP).
    assert (h2 : / 2 * 2 = 1) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (hy3 : y < 2 * P).
    { assert (e : P * (1 + y) = P + P * y) by ring_paths. rewrite e in hy2.
      assert (e2 : y = / 2 * y + / 2 * y)
        by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
      linarith. }
    assert (hy1 : y ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rlt_0_2) hP) as m.
      assert (e : 2 * / 2 = 1) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
      rewrite e in m. linarith. }
    assert (E1 : exp (- y) ≤ 1).
    { rewrite <- exp_0. apply exp_le. linarith. }
    assert (k : Q * y * (exp (- y) - 1 + P) ≤ Q * y * P)
      by (apply Rmult_le_compat_l; [exact Qy | linarith]).
    assert (k2 : Q * y * P ≤ 2 * (P * P * Q)).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Q0 P0))
                    (Rlt_le_incl _ _ hy3)) as m.
      assert (e : Q * y * P = Q * P * y) by ring_paths.
      assert (e2 : Q * P * (2 * P) = 2 * (P * P * Q)) by ring_paths.
      rewrite e, <- e2. exact m. }
    assert (eP : P * P * Q = exp ((1 + 2 * mu) * - u))
      by (unfold P, Q; rewrite <- !exp_plus; apply ap; ring_paths).
    assert (k3 : exp ((1 + 2 * mu) * - u)
                 ≤ exp ((1 + 2 * mu) * (ln a + 1)) * Rpower t (- (1 + 2 * mu))).
    { unfold Rpower. rewrite <- exp_plus. apply exp_le.
      assert (m0 : 0 ≤ 1 + 2 * mu) by (pose proof Rlt_0_1; linarith).
      assert (m1 : - u ≤ ln a + 1 + - ln t) by (unfold y in hy1; rewrite hu; linarith).
      pose proof (Rmult_le_compat_l _ _ _ m0 m1) as m2.
      assert (e : (1 + 2 * mu) * (ln a + 1 + - ln t)
                  = (1 + 2 * mu) * (ln a + 1) + - (1 + 2 * mu) * ln t) by ring_paths.
      rewrite e in m2. exact m2. }
    rewrite eP in k2. linarith.
Qed.

(** Under the upper tail with [u ≥ 0], [g ≤ 2 e^(-u)]. *)
Lemma tail_upper_two (mu u G : R) (hmu : 0 < mu) (hu : 0 ≤ u)
  (hG : G ≤ (1 + exp (- (mu * u))) * exp (- u))
  : G ≤ 2 * exp (- u).
Proof.
  assert (k : exp (- (mu * u)) ≤ 1).
  { rewrite <- exp_0. apply exp_le.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hmu) hu). linarith. }
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos (- u))) k) as m.
  linarith.
Qed.

(** Another point's term: [g z ≤ 2 a τ^(-m)] when
    [u = z + m ln τ - ln a] and [g ≤ 2 e^(-u)] for [z > 0]. *)
Lemma tail_nonsupport_le (a t m z u G : R) (ha : 0 < a) (t0 : 0 < t)
  (hu : u = z + m * ln t - ln a) (G0 : 0 ≤ G) (hG : 0 < z -> G ≤ 2 * exp (- u))
  : G * z ≤ 2 * a * Rpower t (- m).
Proof.
  pose proof (Rpower_pos t (- m)) as R0.
  assert (R1 : 0 ≤ 2 * a * Rpower t (- m))
    by (apply Rlt_le_incl; repeat apply Rmult_lt_0_compat; [exact Rlt_0_2 | exact ha | exact R0]).
  destruct (Rle_lt_dec z 0) as [hz | hz].
  - assert (q : 0 ≤ G * - z) by (apply Rmult_le_pos; [exact G0 | linarith]).
    assert (e : G * - z = - (G * z)) by ring_paths. rewrite e in q. linarith.
  - assert (eu : exp (- u) = a * Rpower t (- m) * exp (- z)).
    { unfold Rpower.
      assert (e : - u = ln a + - m * ln t + - z) by (rewrite hu; ring_paths).
      rewrite e, !exp_plus, exp_ln; [reflexivity | exact ha]. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hz) (hG hz)) as m1.
    pose proof (Rle_rewrite_l (Rmult_comm _ _) (mul_exp_neg_le_one z)) as Ez.
    pose proof (Rmult_le_compat_l _ _ _ R1 Ez) as m2.
    assert (e : 2 * exp (- u) * z = 2 * a * Rpower t (- m) * (exp (- z) * z))
      by (rewrite eu; ring_paths).
    rewrite e in m1. linarith.
Qed.

(** * 2. Gradient descent *)

(** [aᵢ = exp(-⟨xᵢ, w̃⟩)]. *)
Definition kkt_weight {d N : nat} (X : Fin N -> fvec (R := R) d) (wt : fvec (R := R) d)
  (i : Fin N) : R
  := exp (- dot (X i) wt).

Example kkt_weight_at {d N : nat} (X : Fin N -> fvec (R := R) d) (wt : fvec (R := R) d)
  (i : Fin N)
  : kkt_weight X wt i = exp (- dot (X i) wt)
  := idpath.

(** The multiplier of point [i], [αᵢ] on [S] and [0] off it. *)
Definition kkt_mult {N : nat} (supp : Fin N -> Bool) (alpha : Fin N -> R) (i : Fin N) : R
  := if supp i then alpha i else 0.

Example kkt_mult_at {N : nat} (supp : Fin N -> Bool) (alpha : Fin N -> R) (i : Fin N)
  : kkt_mult supp alpha i = (if supp i then alpha i else 0)
  := idpath.

Section Descent.

  Context `{Funext} `{ExcludedMiddle} {d N : nat} (X : Fin N -> fvec (R := R) d)
    (l dl : R -> R) (beta L : R) (w0 wh wt : fvec (R := R) d) (supp : Fin N -> Bool)
    (alpha : Fin N -> R) (mup mum up um : R).

  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (loss_residual X dl L w0 wh wt).
  Local Notation kw := (kkt_weight X wt).

  (** The bound on point [i]'s term at time [t]. *)
  Definition tail_bound (t : nat) (i : Fin N) : R
    := / L * (if supp i
              then kw i * / (INR (S t) * INR (S t))
                   + kw i * exp (mup * ln (kw i)) * Rpower (INR (S t)) (- (1 + mup))
                   + 2 * exp ((1 + 2 * mum) * (ln (kw i) + 1))
                       * Rpower (INR (S t)) (- (1 + 2 * mum))
              else 2 * kw i * Rpower (INR (S t)) (- dot (X i) wh)).

  Example tail_bound_off (t : nat) (i : Fin N) (si : supp i = false)
    : tail_bound t i = / L * (2 * kw i * Rpower (INR (S t)) (- dot (X i) wh)).
  Proof. unfold tail_bound. rewrite si. reflexivity. Qed.

  Lemma tail_bound_nonneg (h0 : 0 < L) (t : nat) (i : Fin N) : 0 ≤ tail_bound t i.
  Proof.
    pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
    apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (Rinv_pos _ h0))|].
    pose proof (INR_S_pos t) as tp.
    destruct (supp i); apply Rlt_le_incl.
    - pose proof (Rmult_lt_0_compat _ _ a0 (Rinv_pos _ (Rmult_lt_0_compat _ _ tp tp))).
      pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ a0 (exp_pos (mup * ln (kw i))))
                    (Rpower_pos (INR (S t)) (- (1 + mup)))).
      pose proof (Rmult_lt_0_compat _ _
                    (Rmult_lt_0_compat _ _ Rlt_0_2 (exp_pos ((1 + 2 * mum) * (ln (kw i) + 1))))
                    (Rpower_pos (INR (S t)) (- (1 + 2 * mum)))).
      linarith.
    - exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 a0) (Rpower_pos _ _)).
  Qed.

  Context (hneg : forall u, dl u < 0) (hmup : 0 < mup) (hmum : 0 < mum)
    (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
    (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
    (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                   * (supp i = false -> 1 < dot (X i) wh))
    (hKKT : wh = fvec_rec N X (kkt_mult supp alpha))
    (hwt : forall i, supp i = true -> / L * kw i = alpha i).

  (** Each point's term is at most [tail_bound] once
      [τ > e^(|u₊|) aᵢ] and [aᵢ ≤ δ τ], where [g ≥ δ] below
      [M = |u₋| + 1/μ₋]. *)
  Lemma tail_term_le (h0 : 0 < L) (delta : R)
    (hdelta : forall u, u ≤ Rabs um + / mum -> delta ≤ - dl u) (t : nat) (i : Fin N)
    (hT1 : exp (Rabs up + ln (kw i)) < INR (S t)) (hT2 : kw i ≤ delta * INR (S t))
    : - / L * dl (dot (X i) (w (S t))) * dot (X i) (r t)
      + - (ln (INR (S (S t))) - ln (INR (S t))) * (kkt_mult supp alpha i * dot (X i) (r t))
      ≤ tail_bound t i.
  Proof.
    pose proof (INR_S_pos t) as tp.
    assert (t1 : 1 ≤ INR (S t)).
    { change (1 ≤ 1 + INR t). pose proof (INR_nonneg t). linarith. }
    pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
    assert (la : ln (kw i) = - dot (X i) wt) by (unfold kkt_weight; apply ln_exp).
    pose proof (loss_margin_split X dl L w0 wh wt t i) as hu.
    assert (hT1' : Rabs up + ln (kw i) < ln (INR (S t)))
      by (apply exp_lt_inv; rewrite exp_ln; [exact hT1 | exact tp]).
    pose proof (ln_le 1 (INR (S t)) Rlt_0_1 t1) as lt0. rewrite ln_1 in lt0.
    pose proof (Rle_abs up) as hup. pose proof (Rabs_pos up) as hup0.
    pose proof (Rinv_pos _ h0) as li.
    set (z := dot (X i) (r t)) in *. set (u := dot (X i) (w (S t))) in *.
    set (c := ln (INR (S (S t))) - ln (INR (S t))). set (tau := INR (S t)) in *.
    set (a := kw i) in *.
    unfold tail_bound, kkt_mult. change (kkt_weight X wt i) with a.
    destruct (hS i) as [hS1 hS0]. recall (supp i) as b eqn:si. rewrite si. destruct b.
    - rewrite <- (hwt i si). change (kkt_weight X wt i) with a.
      rewrite (hS1 si) in hu.
      assert (hu' : u = z + ln tau - ln a) by (rewrite hu, la; ring_paths).
      pose proof (ln_succ_lower t) as cl. pose proof (ln_succ_step t) as cu. fold c in cl, cu.
      assert (cl' : / (tau + 1) ≤ c).
      { assert (e : tau + 1 = INR (S (S t)))
          by (unfold tau; change (INR (S t) + 1 = 1 + INR (S t)); ring_paths).
        rewrite e. exact cl. }
      assert (e : - / L * dl u * z + - c * (/ L * a * z) = / L * ((- dl u - c * a) * z))
        by ring_paths.
      rewrite e. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ li)|].
      pose proof (Rmult_lt_0_compat _ _ a0 (Rinv_pos _ (Rmult_lt_0_compat _ _ tp tp))) as nA.
      pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ a0 (exp_pos (mup * ln a)))
                    (Rpower_pos tau (- (1 + mup)))) as nB.
      pose proof (Rmult_lt_0_compat _ _
                    (Rmult_lt_0_compat _ _ Rlt_0_2 (exp_pos ((1 + 2 * mum) * (ln a + 1))))
                    (Rpower_pos tau (- (1 + 2 * mum)))) as nC.
      destruct (Rle_lt_dec 0 z) as [hz | hz].
      + assert (hup' : up < u) by (rewrite hu'; linarith).
        pose proof (tail_support_pos_le a tau c z u mup (- dl u) a0 t1 cl' hz hu' hmup
                      (htp u hup')).
        linarith.
      + destruct (Rle_lt_dec u (Rabs um + / mum)) as [hM | hM].
        * pose proof (tail_support_low a tau c z (- dl u) delta a0 tp cu hz (hdelta u hM) hT2).
          linarith.
        * pose proof (Rinv_pos _ hmum) as im. pose proof (Rle_abs um) as hum0.
          pose proof (Rabs_pos um) as hum1.
          assert (hum : um < u) by linarith.
          assert (hP : exp (- (mum * u)) ≤ / 2).
          { pose proof (Rmult_lt_compat_l _ _ _ hmum hM) as m.
            assert (e2 : mum * (Rabs um + / mum) = mum * Rabs um + 1)
              by (field_paths; exact (Rlt_Req_neq' _ hmum)).
            rewrite e2 in m. pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hmum) hum1).
            assert (k : exp (- (mum * u)) ≤ exp (- 1)) by (apply exp_le; linarith).
            rewrite (exp_Ropp 1) in k. refine (Rle_trans _ _ _ k _).
            apply Rinv_le_contravar; [exact Rlt_0_2|].
            exact (exp_ineq1_le 1). }
          pose proof (tail_support_neg_le a tau c z u mum (- dl u) a0 t1 cu hz hu' hmum hP
                        (htm u hum)).
          linarith.
    - set (m := dot (X i) wh) in *.
      assert (hu' : u = z + m * ln tau - ln a) by (rewrite hu, la; ring_paths).
      assert (e : - / L * dl u * z + - c * (0 * z) = / L * (- dl u * z)) by ring_paths.
      rewrite e. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ li)|].
      assert (G0 : 0 ≤ - dl u) by (pose proof (hneg u); linarith).
      assert (hG : 0 < z -> - dl u ≤ 2 * exp (- u)).
      { intro hz.
        pose proof (Rmult_le_compat_r _ _ _ lt0 (Rlt_le_incl _ _ (hS0 si))) as k.
        assert (e1 : 1 * ln tau = ln tau) by ring_paths. rewrite e1 in k.
        assert (hu1 : up < u) by (rewrite hu'; linarith).
        assert (hu0 : 0 ≤ u) by (rewrite hu'; linarith).
        exact (tail_upper_two mup u (- dl u) hmup hu0 (htp u hu1)). }
      exact (tail_nonsupport_le a tau m z u (- dl u) a0 tp hu' G0 hG).
  Qed.

  (** The bounds have bounded partial sums. *)
  Lemma tail_bound_sum (s : R) (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s)
    (h0 : 0 < L) (T : nat)
    : sum_range (fun t => sum_fin N (tail_bound t)) T
      ≤ sum_fin N (fun i => / L * (if supp i
          then kw i * s + kw i * exp (mup * ln (kw i)) * (1 + / (1 + mup - 1))
               + 2 * exp ((1 + 2 * mum) * (ln (kw i) + 1)) * (1 + / (1 + 2 * mum - 1))
          else 2 * kw i * (1 + / (dot (X i) wh - 1)))).
  Proof.
    assert (sp : forall f g : nat -> R, forall n,
               sum_range (fun t => f t + g t) n = sum_range f n + sum_range g n)
      by (intros f g n; unfold sum_range; apply fold_range_op).
    rewrite (sum_fin_hom_pointwise (fun g => sum_range g T)).
    - apply sum_fin_le. intro i.
      pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
      unfold tail_bound. set (a := kw i) in *.
      rewrite <- sum_range_mult_l.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rinv_pos _ h0))|].
      destruct (hS i) as [_ hS0]. recall (supp i) as b eqn:si. rewrite si. destruct b.
      + rewrite !sp, <- !sum_range_mult_l.
        assert (k1 : sum_range (fun k => / (INR (S k) * INR (S k))) T ≤ s).
        { refine (sum_range_le_lim _ _ _ hs T). intro k.
          exact (Rlt_le_incl _ _
                   (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos k) (INR_S_pos k)))). }
        assert (p1 : 1 < 1 + mup) by (pose proof Rlt_0_1; linarith).
        assert (p2 : 1 < 1 + 2 * mum) by (pose proof Rlt_0_1; linarith).
        pose proof (p_series_le _ p1 T) as k2. pose proof (p_series_le _ p2 T) as k3.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ a0) k1).
        pose proof (Rmult_le_compat_l _ _ _
                      (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ a0 (exp_pos (mup * ln a)))) k2).
        pose proof (Rmult_le_compat_l _ _ _
                      (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2
                                          (exp_pos ((1 + 2 * mum) * (ln a + 1))))) k3).
        linarith.
      + rewrite <- sum_range_mult_l.
        apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 a0))|].
        exact (p_series_le _ (hS0 si) T).
    - induction T as [|T IH]; [reflexivity|].
      unfold sum_range in *. rewrite fold_range_succ, IH. ring_paths.
    - intros f g. unfold sum_range. apply fold_range_op.
  Qed.

  Context (hd : forall u, derivable_pt_lim l u (dl u)) (hpos : forall u, 0 ≤ l u)
    (hb : 0 ≤ beta) (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
    (hsup : merely {u0 : R & {d0 : R & ((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dl u))%type}}).

  (** Theorem 9 for a loss with a tight exponential tail: the residual
      [w(t) - ŵ ln t - w̃] is bounded. *)
  Theorem tail_residual_bounded (hL : beta * data_sq X ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh)
    : merely {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    pose proof (slope_below dl beta hneg hlip hsup (Rabs um + / mum)) as hm.
    strip_truncations. destruct hm as [delta [hd0 hdelta]].
    set (K := sum_fin N (fun i => exp (Rabs up + ln (kw i)) + kw i * / delta)).
    pose proof (archimedes K) as hm. strip_truncations.
    destruct hm as [t1 ht1]. apply tr.
    assert (hw : forall i, 0 ≤ dot (X i) wh)
      by (intro i; pose proof (fst hwh i); pose proof Rlt_0_1; linarith).
    destruct inverse_squares_summable as [s hs].
    set (f := fun t => sum_fin N (tail_bound t)).
    assert (f0 : forall t, 0 ≤ f t)
      by (intro t; apply sum_fin_nonneg; intro i; exact (tail_bound_nonneg h0 t i)).
    assert (hin : forall t, (t1 <= t)%nat -> dot (r (S t) - r t) (r t) ≤ f t).
    { intros t ht. rewrite (loss_inner_sum X dl L w0 wh wt (kkt_mult supp alpha) hKKT).
      apply sum_fin_le. intro i.
      pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
      assert (q : 0 ≤ kw i * / delta) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ a0 hd0)).
      assert (q0 : forall j, 0 ≤ exp (Rabs up + ln (kw j)) + kw j * / delta).
      { intro j. pose proof (exp_pos (Rabs up + ln (kw j))).
        pose proof (exp_pos (- dot (X j) wt)) as a1. change (0 < kw j) in a1.
        pose proof (Rdiv_pos _ _ a1 hd0). linarith. }
      pose proof (sum_fin_term_le N (fun j => exp (Rabs up + ln (kw j)) + kw j * / delta) q0 i)
        as k.
      change (exp (Rabs up + ln (kw i)) + kw i * / delta ≤ K) in k.
      pose proof (INR_le _ _ (leq_trans ht (leq_succ_r (leq_refl t)))) as k2.
      apply (tail_term_le h0 delta hdelta t i).
      - pose proof (exp_pos (Rabs up + ln (kw i))). linarith.
      - assert (k3 : kw i * / delta < INR (S t))
          by (pose proof (exp_pos (Rabs up + ln (kw i))); linarith).
        pose proof (Rmult_lt_compat_l _ _ _ hd0 k3) as m.
        assert (e : delta * (kw i * / delta) = kw i)
          by (field_paths; exact (Rlt_Req_neq' _ hd0)).
        rewrite e in m. exact (Rlt_le_incl _ _ m). }
    assert (l0 : forall v, 0 ≤ loss_risk X l v)
      by (intro v; apply sum_fin_nonneg; intro i; apply hpos).
    assert (hdl : forall u, dl u ≤ 0) by (intro u; exact (Rlt_le_incl _ _ (hneg u))).
    pose proof (residual_sq_le_from r t1 _ _ f f0
                  (loss_residual_inc_sum X dl L w0 wh wt (loss_risk X l)
                     (loss_risk_smooth X l dl beta hb hd hlip L hL) l0 h0 hdl hw s hs)
                  hin (tail_bound_sum s hs h0)) as hr.
    eexists. intros [|t] ht; [destruct (not_lt_zero_r 0 ht)|].
    exact (norm_le_of_sq_le (r t) _ (hr t)).
  Qed.

  (** With one point, the direction [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem tail_direction (i0 : Fin N) (hL : beta * data_sq X ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    pose proof (tail_residual_bounded hL h0 hwh) as hr. strip_truncations.
    destruct hr as [C hC].
    exact (loss_direction_of_bounded X dl L w0 wh wt h0 hwh i0 C hC eps he).
  Qed.

End Descent.
