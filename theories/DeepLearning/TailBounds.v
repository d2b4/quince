(** One point's term in Theorem 9 of Soudry et al., for losses with a
    tight exponential tail: scalar bounds that DeepLearning TailResidual
    applies point by point.

    Here [g = -ℓ'] has a tight exponential tail with [a = c = 1]:
    [g(u) ≤ (1 + e^(-μ₊u)) e^(-u)] for [u > u₊] and
    [g(u) ≥ (1 - e^(-μ₋u)) e^(-u)] for [u > u₋]. With [τ] the time,
    [z] the residual's product with the point, [a > 0] its weight and
    [u = z + m ln τ - ln a] its margin, where [m = ⟨x, ŵ⟩], a support
    point's term [(g(u) - c a) z] is at most
    [a/τ² + a^(1+μ₊) τ^(-1-μ₊)] when [z ≥ 0]
    ([tail_support_pos_le]); when [z < 0] it is at most [0] if [u] is
    below a threshold, where [g ≥ δ > 0] ([tail_support_low]), and at
    most a multiple of [τ^(-1-2μ₋)] above it ([tail_support_neg_le]).
    Another point's term [g(u) z] is at most [2 a τ^(-m)]
    ([tail_nonsupport_le]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: the tail bounds eqs. 39-40 with eq. 41
    (Appendix A.5, p. 21), whose terms are bounded here point by point.

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower.

Local Open Scope hierarchy_scope.

(** A support point with [z ≥ 0]: [(aE/τ - c a) z ≤ a/τ²] for
    [E = e^(-z)] and [c ≥ 1/(τ + 1)]. *)
Lemma exp_support_pos_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t c z : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : / (t + 1) ≤ c)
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
    assert (e : E * (1 + z) * / (1 + z) = E) by (cfield_paths; repeat split; positivity).
    assert (e2 : 1 * / (1 + z) = / (1 + z)) by cring_paths. rewrite e, e2 in m. exact m. }
  assert (s2 : a * / (t + 1) ≤ c * a)
    by (rewrite (Rmult_comm c a); exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) hc)).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) s3) as m3.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ t0)) m3) as m4.
  assert (k : a * E * / t - c * a ≤ a * / (1 + z) * / t - a * / (t + 1)) by linarith.
  pose proof (Rmult_le_compat_r _ _ _ hz k) as m5.
  assert (e : / (t * t) - (z * / (t * (1 + z)) - z * / (t + 1))
              = (t * t * z * z + t + 1 + z) * / (t * t * (1 + z) * (t + 1)))
    by (cfield_paths; repeat split; apply Rlt_neq; assumption).
  assert (n0 : 0 ≤ (t * t * z * z + t + 1 + z) * / (t * t * (1 + z) * (t + 1))).
  { apply Rmult_le_pos.
    - pose proof (Rle_0_sqr (t * z)) as q.
      assert (e' : t * z * (t * z) = t * t * z * z) by cring_paths.
      rewrite e' in q. linarith.
    - apply Rlt_le_incl, Rinv_pos. repeat apply Rmult_lt_0_compat; assumption. }
  assert (k2 : z * / (t * (1 + z)) - z * / (t + 1) ≤ / (t * t)) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) k2) as m6.
  assert (e3 : (a * / (1 + z) * / t - a * / (t + 1)) * z
               = a * (z * / (t * (1 + z)) - z * / (t + 1)))
    by (cfield_paths; repeat split; apply Rlt_neq; assumption).
  rewrite e3 in m5. linarith.
Qed.

(** [e^(-u) = (a/τ) e^(-z)] when [u = z + ln τ - ln a]. *)
Lemma exp_margin `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t z u : R) (ha : 0 < a) (t0 : 0 < t) (hu : u = z + ln t - ln a)
  : exp (- u) = a * / t * exp (- z).
Proof.
  assert (e : - u = ln a + - ln t + - z) by (rewrite hu; cring_paths).
  rewrite e, !exp_plus, (exp_Ropp (ln t)), exp_ln, exp_ln; [cring_paths | exact t0 | exact ha].
Qed.

(** A support point with [z ≥ 0], under the upper tail:
    [(g - c a) z ≤ a/τ² + a e^(μ ln a) τ^(-1-μ)]. *)
Lemma tail_support_pos_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t c z u mu G : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : / (t + 1) ≤ c)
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
    assert (e : - (mu * (z + ln t - ln a)) = mu * ln a + - (mu * ln t) - mu * z) by cring_paths.
    rewrite e. linarith. }
  pose proof (Rle_rewrite_l (Rmult_comm _ _) (mul_exp_neg_le_one z)) as Ez.
  pose proof (exp_pos (- (mu * u))) as P0. change (0 < P) in P0.
  assert (k2 : P * exp (- u) * z ≤ exp (mu * ln a) * exp (- (mu * ln t)) * (a * / t)).
  { rewrite eu.
    assert (e : P * (a * / t * exp (- z)) * z = P * (a * / t) * (exp (- z) * z)) by cring_paths.
    rewrite e.
    assert (at0 : 0 ≤ a * / t)
      by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ ha (Rinv_pos _ t0))).
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ P0) at0) Ez) as m.
    pose proof (Rmult_le_compat_r _ _ _ at0 hP) as m2. linarith. }
  assert (e : a * exp (mu * ln a) * Rpower t (- (1 + mu))
              = exp (mu * ln a) * exp (- (mu * ln t)) * (a * / t)).
  { unfold Rpower.
    assert (e1 : - (1 + mu) * ln t = - (mu * ln t) + - ln t) by cring_paths.
    rewrite e1, exp_plus, (exp_Ropp (ln t)), exp_ln; [cring_paths | exact t0]. }
  rewrite e.
  pose proof (Rmult_le_compat_r _ _ _ hz hG) as m.
  assert (e2 : (1 + P) * exp (- u) * z = exp (- u) * z + P * exp (- u) * z) by cring_paths.
  assert (e3 : (exp (- u) - c * a) * z = a * exp (- z) * / t * z - c * a * z)
    by (rewrite eu; cring_paths).
  assert (e4 : (a * exp (- z) * / t - c * a) * z = a * exp (- z) * / t * z - c * a * z)
    by cring_paths.
  assert (e5 : (G - c * a) * z = G * z - c * a * z) by cring_paths.
  rewrite e2 in m. rewrite e5. rewrite e4 in k1.
  assert (e6 : exp (- u) * z = a * exp (- z) * / t * z) by (rewrite eu; cring_paths).
  linarith.
Qed.

(** A support point with [z < 0] where [g ≥ δ] and [a ≤ δ τ]: its term
    is at most [0]. *)
Lemma tail_support_low `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t c z G delta : R) (ha : 0 < a) (t0 : 0 < t) (hc : c ≤ / t)
  (hz : z < 0) (hG : delta ≤ G) (hd : a ≤ delta * t)
  : (G - c * a) * z ≤ 0.
Proof.
  assert (k : a * / t ≤ delta).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ t0)) hd) as m.
    assert (e : delta * t * / t = delta) by (cfield_paths; repeat split; positivity).
    rewrite e in m. exact m. }
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ha) hc) as m.
  assert (q : 0 ≤ (G - c * a) * - z)
    by (apply Rmult_le_pos; [rewrite (Rmult_comm (/ t) a) in m; linarith | linarith]).
  assert (e : (G - c * a) * - z = - ((G - c * a) * z)) by cring_paths.
  rewrite e in q. linarith.
Qed.

(** A support point with [z < 0] under the lower tail, where
    [e^(-μu) ≤ 1/2]: its term is at most
    [2 e^((1+2μ)(ln a + 1)) τ^(-1-2μ)]. *)
Lemma tail_support_neg_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t c z u mu G : R) (ha : 0 < a) (ht : 1 ≤ t) (hc : c ≤ / t)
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
    assert (e : - u + - y = ln a + - ln t) by (unfold y; rewrite hu; cring_paths).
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
    { assert (e : Q * (exp (- y) - 1 + P) = Q * exp (- y) - (1 - P) * Q) by cring_paths.
      rewrite e. linarith. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ y0) k) as m2.
    assert (e : (G - c * a) * z = (c * a - G) * y) by (unfold y; cring_paths).
    assert (e' : Q * (exp (- y) - 1 + P) * y = Q * y * (exp (- y) - 1 + P)) by cring_paths.
    rewrite e, <- e'. exact m2. }
  assert (y1 : 0 < 1 + y) by (pose proof Rlt_0_1; linarith).
  assert (Qy : 0 ≤ Q * y) by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Q0 y0)).
  destruct (Rle_lt_dec P (y * / (1 + y))) as [hy | hy].
  - assert (k : exp (- y) - 1 + P ≤ 0).
    { assert (e : exp (- y) - 1 + y * / (1 + y) = (exp (- y) * (1 + y) - 1) * / (1 + y))
        by (cfield_paths; repeat split; positivity).
      assert (n : (exp (- y) * (1 + y) - 1) * / (1 + y) ≤ 0).
      { assert (q : 0 ≤ (1 - exp (- y) * (1 + y)) * / (1 + y))
          by (apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ y1))]).
        assert (e2 : (1 - exp (- y) * (1 + y)) * / (1 + y)
                     = - ((exp (- y) * (1 + y) - 1) * / (1 + y))) by cring_paths.
        rewrite e2 in q. linarith. }
      linarith. }
    assert (q : 0 ≤ Q * y * - (exp (- y) - 1 + P)) by (apply Rmult_le_pos; [exact Qy | linarith]).
    assert (e : Q * y * - (exp (- y) - 1 + P) = - (Q * y * (exp (- y) - 1 + P))) by cring_paths.
    rewrite e in q. linarith.
  - assert (hy2 : y < P * (1 + y)).
    { pose proof (Rmult_lt_compat_r _ _ _ y1 hy) as m.
      assert (e : y * / (1 + y) * (1 + y) = y) by (cfield_paths; repeat split; positivity).
      rewrite e in m. exact m. }
    assert (Py : P * y ≤ / 2 * y) by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ y0) hP).
    assert (h2 : / 2 * 2 = 1) by (cfield_paths; repeat split; positivity).
    assert (hy3 : y < 2 * P).
    { assert (e : P * (1 + y) = P + P * y) by cring_paths. rewrite e in hy2.
      assert (e2 : y = / 2 * y + / 2 * y)
        by (cfield_paths; repeat split; positivity).
      linarith. }
    assert (hy1 : y ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rlt_0_2) hP) as m.
      assert (e : 2 * / 2 = 1) by (cfield_paths; repeat split; positivity).
      rewrite e in m. linarith. }
    assert (E1 : exp (- y) ≤ 1).
    { rewrite <- exp_0. apply exp_le. linarith. }
    assert (k : Q * y * (exp (- y) - 1 + P) ≤ Q * y * P)
      by (apply Rmult_le_compat_l; [exact Qy | linarith]).
    assert (k2 : Q * y * P ≤ 2 * (P * P * Q)).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Q0 P0))
                    (Rlt_le_incl _ _ hy3)) as m.
      assert (e : Q * y * P = Q * P * y) by cring_paths.
      assert (e2 : Q * P * (2 * P) = 2 * (P * P * Q)) by cring_paths.
      rewrite e, <- e2. exact m. }
    assert (eP : P * P * Q = exp ((1 + 2 * mu) * - u))
      by (unfold P, Q; rewrite <- !exp_plus; apply ap; cring_paths).
    assert (k3 : exp ((1 + 2 * mu) * - u)
                 ≤ exp ((1 + 2 * mu) * (ln a + 1)) * Rpower t (- (1 + 2 * mu))).
    { unfold Rpower. rewrite <- exp_plus. apply exp_le.
      assert (m0 : 0 ≤ 1 + 2 * mu) by (pose proof Rlt_0_1; linarith).
      assert (m1 : - u ≤ ln a + 1 + - ln t) by (unfold y in hy1; rewrite hu; linarith).
      pose proof (Rmult_le_compat_l _ _ _ m0 m1) as m2.
      assert (e : (1 + 2 * mu) * (ln a + 1 + - ln t)
                  = (1 + 2 * mu) * (ln a + 1) + - (1 + 2 * mu) * ln t) by cring_paths.
      rewrite e in m2. exact m2. }
    rewrite eP in k2. linarith.
Qed.

(** Under the upper tail with [u ≥ 0], [g ≤ 2 e^(-u)]. *)
Lemma tail_upper_two `{lem : ExcludedMiddle} `{ua : Univalence}
  (mu u G : R) (hmu : 0 < mu) (hu : 0 ≤ u)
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
Lemma tail_nonsupport_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t m z u G : R) (ha : 0 < a) (t0 : 0 < t)
  (hu : u = z + m * ln t - ln a) (G0 : 0 ≤ G) (hG : 0 < z -> G ≤ 2 * exp (- u))
  : G * z ≤ 2 * a * Rpower t (- m).
Proof.
  pose proof (Rpower_pos t (- m)) as R0.
  assert (R1 : 0 ≤ 2 * a * Rpower t (- m))
    by (apply Rlt_le_incl; repeat apply Rmult_lt_0_compat; [exact Rlt_0_2 | exact ha | exact R0]).
  destruct (Rle_lt_dec z 0) as [hz | hz].
  - assert (q : 0 ≤ G * - z) by (apply Rmult_le_pos; [exact G0 | linarith]).
    assert (e : G * - z = - (G * z)) by cring_paths. rewrite e in q. linarith.
  - assert (eu : exp (- u) = a * Rpower t (- m) * exp (- z)).
    { unfold Rpower.
      assert (e : - u = ln a + - m * ln t + - z) by (rewrite hu; cring_paths).
      rewrite e, !exp_plus, exp_ln; [reflexivity | exact ha]. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hz) (hG hz)) as m1.
    pose proof (Rle_rewrite_l (Rmult_comm _ _) (mul_exp_neg_le_one z)) as Ez.
    pose proof (Rmult_le_compat_l _ _ _ R1 Ez) as m2.
    assert (e : 2 * exp (- u) * z = 2 * a * Rpower t (- m) * (exp (- z) * z))
      by (rewrite eu; cring_paths).
    rewrite e in m1. linarith.
Qed.
