(** Le Cam's two-point bound for Bernoulli histories. Two success
    probabilities [p] and [q] give two laws on the histories of [t]
    draws (Probability/BernoulliHistory). For any event [A], a test
    deciding [q] on [A] and [p] off it errs with probability
    [P_p (not A) + P_q A ≥ ρᵗ ρᵗ / 2], [ρ] the affinity of [p] and [q]:
    for each history, the two terms that the test keeps and drops have
    the product of the two masses as their product, so their weighted
    arithmetic mean bounds the square root of that product. For
    [q = p + α] the affinity is at least [1 - h], [h = α² (1/p + 1/(1-q)) / 8],
    so the error is at least [exp (-4th) / 2] when [h ≤ 1/2]. An
    estimator [f] of the histories that is within [ε] of [c₀] under [p]
    and of [c₁] under [q], where [c₀ + 2ε < c₁], is such a test, so it
    misses by more than [ε] with probability at least [exp (-4th) / 4]
    under one of the two laws.

    Original; nothing copied. This is the two-point step of lemma 16 of
    Azar, Munos and Kappen (2013), "Minimax PAC bounds on the sample
    complexity of reinforcement learning with a generative model",
    authors' manuscript hal-00831875v1, pp. 21-23, for one state-action
    pair, with the pair's draws as the history; the paper bounds the
    likelihood ratio on a Chernoff event (its lemma 15), where this file
    uses the Hellinger affinity, which multiplies over the draws. The
    targets [c₀] and [c₁] stand for the two chains' optimal Q-values,
    which MDP/HardChainRate puts in, and the constants are this file's:
    [exp (-4th) / 4] for the paper's [θ / c'₂].

    Contents:
    1. A weighted mean bounds a square root
    2. The two-point bound in the affinity
    3. The affinity of nearby probabilities
    4. The two-point bound at the rate, and for an estimator
    5. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt ExpPolyDecay ProductBounds.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Probability Require Import FiniteSpace BernoulliHistory.
Local Open Scope hierarchy_scope.

(** * 1. A weighted mean bounds a square root *)

(** For [c² = ab] with [a, b ≥ 0], [2μνc ≤ μ²a + ν²b]. *)
Lemma mean_sqrt_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c μ ν : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : c * c = a * b)
  : 2 * μ * ν * c ≤ μ * μ * a + ν * ν * b.
Proof.
  assert (hs : 0 ≤ μ * μ * a + ν * ν * b).
  { pose proof (Rmult_le_pos _ _ (Rle_0_sqr μ) ha).
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr ν) hb). linarith. }
  refine (Rle_trans _ _ _ (Rle_abs _) _).
  rewrite <- (sqrt_square _ hs). apply abs_le_sqrt.
  assert (e' : 2 * μ * ν * c * (2 * μ * ν * c) = 4 * (μ * μ) * (ν * ν) * (a * b)).
  { rewrite <- e. cring_paths. }
  assert (d : (μ * μ * a + ν * ν * b) * (μ * μ * a + ν * ν * b)
              - 4 * (μ * μ) * (ν * ν) * (a * b)
              = (μ * μ * a - ν * ν * b) * (μ * μ * a - ν * ν * b)).
  { cring_paths. }
  pose proof (Rle_0_sqr (μ * μ * a - ν * ν * b)). rewrite e'. linarith.
Qed.

(** * 2. The two-point bound in the affinity *)

Section TwoPoint.

  Context (p q : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : nat).

  Local Notation P := (hist_space p hp0 hp1 t).
  Local Notation Q := (hist_space q hq0 hq1 t).

  (** A test that answers [q] on [A] and [p] off it errs with
      probability at least half the square of the [t]-th power of the
      affinity. *)
  Theorem two_point `{lem : ExcludedMiddle} `{ua : Univalence} (A : hist t -> Bool)
    : pow (affinity p q) t * pow (affinity p q) t
      ≤ 2 * (prob P (ev_not P A) + prob Q A).
  Proof.
    set (B := pow (affinity p q) t).
    pose (s := fun w => if A w then hist_mass q t w else hist_mass p t w).
    pose (s' := fun w => if A w then hist_mass p t w else hist_mass q t w).
    assert (hS : prob P (ev_not P A) + prob Q A = fsum s).
    { unfold prob. refine ((fsum_plus _ _)^ @ _). apply fsum_ext; intro w.
      unfold s, ev_not; cbn. destruct (A w); cbn; cring_paths. }
    assert (hS' : fsum s + fsum s' = 2).
    { refine ((fsum_plus _ _)^ @ _).
      assert (e : fsum (fun w => s w + s' w)
                  = fsum (fun w => hist_mass p t w + hist_mass q t w)).
      { apply fsum_ext; intro w. unfold s, s'. destruct (A w); cring_paths. }
      rewrite e.
      rewrite fsum_plus, !hist_mass_sum. cring_paths. }
    assert (hB : B = fsum (fun w => sqrt (hist_mass p t w * hist_mass q t w)))
      by exact (hist_affinity_sum p q hp0 hp1 hq0 hq1 t)^.
    assert (hB0 : 0 ≤ B) by exact (pow_le _ _ (affinity_nonneg p q)).
    assert (hsum : 2 * 2 * B * fsum (fun w => sqrt (hist_mass p t w * hist_mass q t w))
                   ≤ 2 * 2 * fsum s + B * B * fsum s').
    { rewrite (fsum_mult_l (2 * 2 * B) _), (fsum_mult_l (2 * 2) s),
        (fsum_mult_l (B * B) s'), <- fsum_plus.
      apply fsum_le; intro w.
      pose proof (hist_mass_nonneg p hp0 hp1 t w) as mp.
      pose proof (hist_mass_nonneg q hq0 hq1 t w) as mq.
      assert (e : sqrt (hist_mass p t w * hist_mass q t w)
                  * sqrt (hist_mass p t w * hist_mass q t w) = s w * s' w).
      { rewrite (sqrt_sqrt _ (Rmult_le_pos _ _ mp mq)).
        unfold s, s'; destruct (A w); cring_paths. }
      assert (hs : 0 ≤ s w) by (unfold s; destruct (A w); assumption).
      assert (hs' : 0 ≤ s' w) by (unfold s'; destruct (A w); assumption).
      pose proof (mean_sqrt_le _ _ _ 2 B hs hs' e) as m.
      exact m. }
    rewrite <- hB in hsum. rewrite hS.
    assert (hS0 : 0 ≤ fsum s) by (rewrite <- hS; pose proof (prob_nonneg P (ev_not P A));
      pose proof (prob_nonneg Q A); linarith).
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr B) hS0).
    assert (e2 : B * B * fsum s' = B * B * 2 - B * B * fsum s).
    { rewrite <- hS'. cring_paths. }
    rewrite e2 in hsum. linarith.
  Qed.

End TwoPoint.

(** * 3. The affinity of nearby probabilities *)

(** The rate [(q - p)² (1/p + 1/(1-q)) / 8] of the two-point bound. *)
Definition two_point_rate `{lem : ExcludedMiddle} `{ua : Univalence}
    (p q : R) : R := (q - p) * (q - p) * (/ p + / (1 - q)) / 8.

(** For [0 < p ≤ q < 1], [1 - ρ ≤ (q - p)² (1/p + 1/(1-q)) / 8]. *)
Lemma affinity_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (p q : R) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
  : 1 - two_point_rate p q ≤ affinity p q.
Proof.
  unfold two_point_rate.
  set (a := sqrt p). set (b := sqrt q). set (c := sqrt (1 - p)). set (d := sqrt (1 - q)).
  assert (hp' : 0 < 1 - q) by linarith.
  assert (aa : a * a = p) by exact (sqrt_sqrt _ (Rlt_le_incl _ _ hp)).
  assert (bb : b * b = q) by (apply sqrt_sqrt; linarith).
  assert (cc : c * c = 1 - p) by (apply sqrt_sqrt; linarith).
  assert (dd : d * d = 1 - q) by exact (sqrt_sqrt _ (Rlt_le_incl _ _ hp')).
  assert (a0 : 0 ≤ a) by apply sqrt_pos. assert (d0 : 0 ≤ d) by apply sqrt_pos.
  assert (ab : a ≤ b) by (apply sqrt_le_mono; linarith).
  assert (dc : d ≤ c) by (apply sqrt_le_mono; linarith).
  assert (hρ : affinity p q = a * b + c * d).
  { unfold affinity.
    rewrite (sqrt_mult_nonneg p q ltac:(linarith) ltac:(linarith)),
      (sqrt_mult_nonneg (1 - p) (1 - q) ltac:(linarith) ltac:(linarith)).
    reflexivity. }
  (** [(b - a)² · 4p ≤ (q - p)²], since [(b - a)(b + a) = q - p] and [b + a ≥ 2a]. *)
  assert (k1 : (b - a) * (b - a) * (4 * p) ≤ (q - p) * (q - p)).
  { assert (e : (q - p) * (q - p) = (b - a) * (b - a) * ((b + a) * (b + a))).
    { rewrite <- aa, <- bb. cring_paths. }
    rewrite e. apply Rmult_le_compat_l; [exact (Rle_0_sqr _) |].
    rewrite <- aa.
    assert (e4 : 4 * (a * a) = (2 * a) * (2 * a)) by cring_paths. rewrite e4.
    assert (h2 : 0 ≤ 2 * a) by linarith. assert (h3 : 2 * a ≤ b + a) by linarith.
    exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ h2 h3) (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ h2 h3) h3)). }
  assert (k2 : (c - d) * (c - d) * (4 * (1 - q)) ≤ (q - p) * (q - p)).
  { assert (e : (q - p) * (q - p) = (c - d) * (c - d) * ((c + d) * (c + d))).
    { assert (e0 : q - p = (1 - p) - (1 - q)) by cring_paths.
      rewrite e0, <- cc, <- dd. cring_paths. }
    rewrite e. apply Rmult_le_compat_l; [exact (Rle_0_sqr _) |].
    rewrite <- dd.
    assert (e4 : 4 * (d * d) = (2 * d) * (2 * d)) by cring_paths. rewrite e4.
    assert (h2 : 0 ≤ 2 * d) by linarith. assert (h3 : 2 * d ≤ c + d) by linarith.
    exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ h2 h3) (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ h2 h3) h3)). }
  (** Divided by [p] and [1 - q]. *)
  assert (i1 : (b - a) * (b - a) * 4 ≤ (q - p) * (q - p) * / p).
  { assert (e : (b - a) * (b - a) * 4 = (b - a) * (b - a) * (4 * p) * / p).
    { cfield_paths. exact (Rlt_neq _ hp). }
    rewrite e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hp)) k1). }
  assert (i2 : (c - d) * (c - d) * 4 ≤ (q - p) * (q - p) * / (1 - q)).
  { assert (e : (c - d) * (c - d) * 4 = (c - d) * (c - d) * (4 * (1 - q)) * / (1 - q)).
    { cfield_paths. exact (Rlt_neq _ hp'). }
    rewrite e. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hp')) k2). }
  (** [2 (1 - ρ) = (b - a)² + (c - d)²], as [a² + b² + c² + d² = 2]. *)
  assert (e : 2 * (1 - (a * b + c * d))
              = (b - a) * (b - a) + (c - d) * (c - d) + (2 - (a * a + c * c + b * b + d * d))).
  { cring_paths. }
  rewrite aa, bb, cc, dd in e.
  assert (e3 : (q - p) * (q - p) * (/ p + / (1 - q)) / 8
               = ((q - p) * (q - p) * / p + (q - p) * (q - p) * / (1 - q)) / 8)
    by cring_paths.
  rewrite hρ, e3. linarith.
Qed.

(** * 4. The two-point bound at the rate, and for an estimator *)

(** The histories on which the estimate [f] misses [c] by more than [ε]. *)
Definition miss `{lem : ExcludedMiddle} `{ua : Univalence}
    {t : nat} (f : hist t -> R) (c ε : R) (w : hist t) : Bool
  := if Rle_lt_dec (Rabs (c - f w)) ε then false else true.

Section TwoPointRate.

  Context (p q : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : nat) (hp : 0 < p)
    (hpq : p ≤ q) (hq : q < 1).

  Local Notation P := (hist_space p hp0 hp1 t).
  Local Notation Q := (hist_space q hq0 hq1 t).

  (** With the rate [h] at most [1/2], the error is at least
      [exp (-4th) / 2]. *)
  Theorem two_point_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      (hh : two_point_rate p q ≤ / 2) (A : hist t -> Bool)
    : exp (- (4 * INR t * two_point_rate p q))
      ≤ 2 * (prob P (ev_not P A) + prob Q A).
  Proof.
    set (h := two_point_rate p q) in *.
    refine (Rle_trans _ _ _ _ (two_point p q hp0 hp1 hq0 hq1 t A)).
    assert (h0 : 0 ≤ h).
    { unfold h, two_point_rate. pose proof (Rle_0_sqr (q - p)).
      pose proof (Rlt_le_incl _ _ (Rinv_pos _ hp)).
      assert (hq' : 0 < 1 - q) by linarith. pose proof (Rlt_le_incl _ _ (Rinv_pos _ hq')).
      assert (0 ≤ (q - p) * (q - p) * (/ p + / (1 - q))) by (apply Rmult_le_pos; linarith).
      linarith. }
    assert (r : exp (- (2 * h)) ≤ affinity p q).
    { pose proof (exp_neg_two_le h h0 hh). pose proof (affinity_lower p q hp hpq hq).
      unfold h in *. linarith. }
    assert (pw : exp (INR t * - (2 * h)) ≤ pow (affinity p q) t).
    { rewrite exp_nat_mult. exact (pow_incr _ _ _ (Rlt_le_incl _ _ (exp_pos _)) r). }
    assert (e : exp (- (4 * INR t * h)) = exp (INR t * - (2 * h)) * exp (INR t * - (2 * h))).
    { rewrite <- exp_plus. apply ap. cring_paths. }
    rewrite e. pose proof (Rlt_le_incl _ _ (exp_pos (INR t * - (2 * h)))) as x0.
    exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ x0 pw)
             (Rmult_le_compat_l _ _ _ (pow_le _ _ (affinity_nonneg p q)) pw)).
  Qed.

  (** An estimator of the histories misses [c₀] under [p] or [c₁] under
      [q] by more than [ε], when [c₀ + 2ε < c₁], with the two
      probabilities summing to at least [exp (-4th) / 2]. *)
  Theorem two_point_estimate `{lem : ExcludedMiddle} `{ua : Univalence}
      (hh : two_point_rate p q ≤ / 2) (f : hist t -> R) (c0 c1 ε : R) (gap : c0 + 2 * ε < c1)
    : exp (- (4 * INR t * two_point_rate p q))
      ≤ 2 * (prob P (miss f c0 ε : event P)
             + prob Q (miss f c1 ε : event Q)).
  Proof.
    refine (Rle_trans _ _ _ (two_point_exp hh (ev_not P (miss f c0 ε))) _).
    apply Rmult_le_compat_l; [linarith |].
    apply Rplus_le_compat.
    - apply prob_mono; intros w; unfold ev_not. destruct (miss f c0 ε w); trivial.
    - apply prob_mono; intros w; unfold ev_not, miss.
      destruct (Rle_lt_dec (Rabs (c0 - f w)) ε) as [l0 | _]; [intros _ | intro c; destruct (false_ne_true c)].
      destruct (Rle_lt_dec (Rabs (c1 - f w)) ε) as [l1 | _]; [| reflexivity].
      pose proof (Rle_abs (c1 - f w)). pose proof (Rle_abs (- (c0 - f w))).
      rewrite Rabs_Ropp in *. assert (Empty) by linarith. contradiction.
  Qed.

  (** So under one of the two laws the estimator misses by more than [ε]
      with probability at least [exp (-4th) / 4]: lemma 16's conclusion. *)
  Corollary two_point_one_misses `{lem : ExcludedMiddle} `{ua : Univalence}
      (hh : two_point_rate p q ≤ / 2) (f : hist t -> R) (c0 c1 ε : R) (gap : c0 + 2 * ε < c1)
    : (exp (- (4 * INR t * two_point_rate p q)) / 4
         ≤ prob P (miss f c0 ε))
      + (exp (- (4 * INR t * two_point_rate p q)) / 4
         ≤ prob Q (miss f c1 ε : event Q)).
  Proof.
    pose proof (two_point_estimate hh f c0 c1 ε gap) as b.
    destruct (Rle_lt_dec
                (exp (- (4 * INR t * two_point_rate p q)) / 4)
                (prob P (miss f c0 ε : event P)))
      as [l | l].
    - exact (inl l).
    - right. linarith.
  Qed.

End TwoPointRate.

(** * 5. Examples *)

Example two_point_rate_equal `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) : two_point_rate p p = (p - p) * (p - p) * (/ p + / (1 - p)) / 8
  := idpath.

Example miss_zero_history `{lem : ExcludedMiddle} `{ua : Univalence} (f : hist 0 -> R) (c ε : R)
  : miss f c ε tt = (if Rle_lt_dec (Rabs (c - f tt)) ε then false else true) := idpath.
