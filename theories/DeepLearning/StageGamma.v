(** The scalar bounds behind the third term of eq. 87 in the proof of
    Lemma 14 of Soudry et al. After eqs. 90 and 93-95 that term is a sum
    of two kinds of pieces, over the stages [m] and [n ∈ S_m]:

    - eq. 94's [g · (xₙᵀr) e^{-xₙᵀr} · (e^{-s} - (1 - s))], with [g ≥ 0]
      bounded and [s] the sum [Σ_l xₙᵀw̌_{m,l+1} / ∏_{r=m}^{l} log∘ʳ t];
      since [x e^{-x} ≤ 1] ([mul_exp_neg_le_one]) and
      [0 ≤ e^{-s} - (1 - s) ≤ s²] for [s ≥ -1] ([exp_neg_ge_sub],
      [exp_neg_le_quad]), it is at most [G s²] ([eq94_term_le]);
    - eq. 95's [Γ_{m,n} = B · (γₙ ψ_m e^{-x} - 1) x], [x = xₙᵀr(t)],
      with [0 ≤ B ≤ K/(t ∏_{r=1}^{m-1} log∘ʳ t)] (eq. 96).

    The paper bounds [Γ_{m,n}] by four cases (eqs. 96-100, pp. 35-38),
    and cases 1(a) and 1(b) use eq. 92's [ψ_m ≤ 1], which
    DeepLearning/StageH does not prove (p. 33 gives no reason for it).
    Here one inequality replaces the cases: when [a = γₙψ_m ≥ 1/4],
    [a ≤ 1 + ε] for [x ≥ 0] and [a ≥ 1 - ε] for [-3 ≤ x ≤ 0],

    [(a e^{-x} - 1) x ≤ 2ε²]  ([exp_shift_mul_le]).

    For [x ≥ 0] the product is positive only when [e^x < a ≤ 1 + ε], so
    [x < ε]; for [x < 0] only when [a e^{-x} < 1], which forces
    [x ≥ -3] (else [a e^{-x} ≥ (1 - x)/4 > 1]) and then [(1 - ε)(1 - x) <
    1], so [-x < 2ε]. With [|γₙ - 1| ≤ δ] and [exp(-c) ≤ ψ_m ≤ exp(c)]
    (StageH's [psi_stage_bounds]), [ε = 3(δ + c)] serves
    ([gamma_psi_eps]), so the case analysis needs only the two-sided
    bound on [ψ_m]. Then [Γ_{m,n} ≤ 2Kε²/(t ∏ log∘ʳ t)]
    ([stage_gamma_le]), and with [c] of order [1/log∘ᵐ⁻¹ t] such terms
    are summable ([level_sq_series], from Lemma 16 through
    Analysis/IteratedLogRecip).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, the proof of Lemma 14,
    eqs. 93-100 (pp. 33-38); the bound [exp_shift_mul_le] is this file's
    own, in place of the paper's cases.

    Contents:
    1. Exponential inequalities
    2. The product [(a e^{-x} - 1) x]: eqs. 96-100
    3. Eq. 94's term
    4. Summability

    Layer: DeepLearning.
    Dependencies: Analysis Exp, ExpBernsteinBound, IteratedLog,
    IteratedLogRecip; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, Archimedean; Hierarchy Operations,
    Notations, RangeSum; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpBernsteinBound IteratedLog IteratedLogRecip.

Local Open Scope hierarchy_scope.

(** * 1. Exponential inequalities *)

(** [x e^{-x} ≤ 1], from [x ≤ e^x]; the step [(2)] of eq. 88 and [(1)]
    of eq. 94. *)
Lemma mul_exp_neg_le_one (x : R) : x * exp (- x) ≤ 1.
Proof.
  pose proof (exp_upper x) as u. pose proof (exp_pos (- x)) as p.
  rewrite <- (exp_mult_opp x).
  apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ p) | exact u].
Qed.

(** [e^{-s} ≥ 1 - s]: the bracket of eq. 94 is nonnegative. *)
Lemma exp_neg_ge_sub (s : R) : 0 ≤ exp (- s) - (1 - s).
Proof. pose proof (exp_ineq1_le (- s)). linarith. Qed.

(** [e^{-s} ≤ 1 - s + s²] for [s ≥ -1], the step [(2)] of eq. 94: for
    [|s| ≤ 1] from Analysis/ExpBernsteinBound, whose remainder is then
    at most [(3/4) s²]; for [s > 1] since [e^{-s} ≤ 1 ≤ 1 + s(s - 1)]. *)
Lemma exp_neg_le_quad (s : R) (hs : - 1 ≤ s) : exp (- s) ≤ 1 - s + s * s.
Proof.
  destruct (Rle_lt_dec s 1) as [h1 | h1].
  - assert (a : Rabs (- s) ≤ 1) by (apply Rabs_le; linarith).
    pose proof (exp_bernstein_bound (- s) ltac:(linarith)) as b.
    set (D := 1 - Rabs (- s) / 3) in b.
    assert (D0 : 2 / 3 ≤ D) by (unfold D; linarith).
    assert (iD : / D ≤ / (2 / 3)) by (apply Rinv_le_contravar; linarith).
    assert (e : / (2 / 3) = 3 / 2).
    { field_paths.
      split; apply Rlt_Req_neq'; [change (0 < 1 + 1) | change (0 < 1 + (1 + 1))]; linarith. }
    rewrite e in iD.
    pose proof (Rle_0_sqr s) as sq.
    assert (e2 : ((- s * - s) / 2) / D = (s * s / 2) * / D) by ring_paths.
    rewrite e2 in b.
    assert (m : (s * s / 2) * / D ≤ (s * s / 2) * (3 / 2))
      by (apply Rmult_le_compat_l; [|exact iD]; linarith).
    linarith.
  - assert (p : 0 ≤ s * (s - 1)) by (apply Rmult_le_pos; linarith).
    assert (q : exp (- s) ≤ 1) by (rewrite <- exp_0; apply exp_le; linarith).
    assert (e3 : s * (s - 1) = s * s - s) by ring_paths.
    linarith.
Qed.

(** [e^c ≤ 1 + 2c] for [0 ≤ c ≤ 1/2]: [(1 + 2c) e^{-c} ≥ (1 + 2c)(1 - c)
    ≥ 1 = e^c e^{-c}]. *)
Lemma exp_le_two_lin (c : R) (h0 : 0 ≤ c) (h1 : c ≤ / 2) : exp c ≤ 1 + 2 * c.
Proof.
  pose proof (exp_ineq1_le (- c)) as l. pose proof (exp_pos (- c)) as p.
  pose proof (exp_mult_opp c) as eo.
  assert (m1 : (1 + 2 * c) * (1 - c) ≤ (1 + 2 * c) * exp (- c))
    by (apply Rmult_le_compat_l; linarith).
  assert (m2 : 0 ≤ c * (1 - 2 * c)) by (apply Rmult_le_pos; linarith).
  assert (e1 : (1 + 2 * c) * (1 - c) = 1 + c * (1 - 2 * c)) by ring_paths.
  apply (Rmult_le_reg_r _ _ (exp (- c)) p). linarith.
Qed.

(** * 2. The product [(a e^{-x} - 1) x]: eqs. 96-100 *)

(** The bound that replaces the cases of eqs. 96-100: with [a = γₙψ_m]
    and [x = xₙᵀr(t)], [(a e^{-x} - 1) x ≤ 2ε²] as soon as [a ≥ 1/4],
    [a ≤ 1 + ε] for [x ≥ 0] and [a ≥ 1 - ε] for [-3 ≤ x ≤ 0]. *)
Theorem exp_shift_mul_le (a x eps : R) (he0 : 0 ≤ eps) (he1 : eps ≤ / 2) (ha : / 4 ≤ a)
  (hp : 0 ≤ x -> a ≤ 1 + eps) (hm : - 3 ≤ x -> x ≤ 0 -> 1 - eps ≤ a)
  : (a * exp (- x) - 1) * x ≤ 2 * (eps * eps).
Proof.
  pose proof (Rle_0_sqr eps) as sq.
  assert (q4 : 0 < / 4) by (apply Rinv_pos; linarith).
  pose proof (exp_pos (- x)) as ep.
  pose proof (exp_mult_opp x) as eo.
  destruct (Rle_lt_dec 0 x) as [x0 | x0].
  - destruct (Rle_lt_dec (a * exp (- x)) 1) as [u | u].
    + assert (m : (a * exp (- x) - 1) * x ≤ 0 * x)
        by (apply Rmult_le_compat_r; linarith).
      assert (z : 0 * x = 0) by ring_paths. linarith.
    + pose proof (hp x0) as a1.
      assert (e1 : exp (- x) ≤ 1) by (rewrite <- exp_0; apply exp_le; linarith).
      assert (ae : a * exp (- x) ≤ a * 1) by (apply Rmult_le_compat_l; linarith).
      assert (ex : exp x * 1 ≤ exp x * (a * exp (- x)))
        by (apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (exp_pos x)) | linarith]).
      assert (ex2 : exp x * (a * exp (- x)) = a * (exp x * exp (- x))) by ring_paths.
      rewrite eo in ex2.
      pose proof (exp_ineq1_le x) as l.
      assert (x1 : x ≤ eps) by linarith.
      assert (m1 : (a * exp (- x) - 1) * x ≤ eps * x)
        by (apply Rmult_le_compat_r; linarith).
      assert (m2 : eps * x ≤ eps * eps) by (apply Rmult_le_compat_l; linarith).
      linarith.
  - destruct (Rle_lt_dec 1 (a * exp (- x))) as [u | u].
    + assert (m : (a * exp (- x) - 1) * x ≤ (a * exp (- x) - 1) * 0)
        by (apply Rmult_le_compat_l; linarith).
      assert (z : (a * exp (- x) - 1) * 0 = 0) by ring_paths. linarith.
    + pose proof (exp_ineq1_le (- x)) as l.
      assert (x3 : - 3 ≤ x).
      { destruct (Rle_lt_dec (- 3) x) as [h | h]; [exact h |].
        assert (m1 : a * 4 ≤ a * exp (- x)) by (apply Rmult_le_compat_l; linarith).
        assert (m2 : / 4 * 4 ≤ a * 4) by (apply Rmult_le_compat_r; linarith).
        assert (z : / 4 * 4 = 1) by linarith.
        linarith. }
      pose proof (hm x3 (Rlt_le_incl _ _ x0)) as a1.
      assert (m1 : (1 - eps) * (1 + - x) ≤ a * (1 + - x))
        by (apply Rmult_le_compat_r; linarith).
      assert (m : a * (1 + - x) ≤ a * exp (- x)) by (apply Rmult_le_compat_l; linarith).
      assert (e3 : (1 - eps) * (1 + - x) = 1 - x - eps + eps * x) by ring_paths.
      assert (m2 : 0 ≤ (- x) * (/ 2 - eps)) by (apply Rmult_le_pos; linarith).
      assert (e4 : (- x) * (/ 2 - eps) = - x * / 2 + eps * x) by ring_paths.
      assert (xb : - x ≤ 2 * eps) by linarith.
      assert (e1 : 1 ≤ exp (- x)) by (rewrite <- exp_0; apply exp_le; linarith).
      assert (ae : a * 1 ≤ a * exp (- x)) by (apply Rmult_le_compat_l; linarith).
      assert (m3 : (1 - a * exp (- x)) * (- x) ≤ eps * (- x))
        by (apply Rmult_le_compat_r; linarith).
      assert (m4 : eps * (- x) ≤ eps * (2 * eps)) by (apply Rmult_le_compat_l; linarith).
      assert (e5 : (a * exp (- x) - 1) * x = (1 - a * exp (- x)) * (- x)) by ring_paths.
      assert (e6 : eps * (2 * eps) = 2 * (eps * eps)) by ring_paths.
      linarith.
Qed.

(** [ε] from the bounds on the two factors: with [|γ - 1| ≤ δ ≤ 1] and
    [exp(-c) ≤ ψ ≤ exp(c)], [c ≤ 1/2] (StageH's [psi_stage_bounds]),
    [|γψ - 1| ≤ 3(δ + c)]. *)
Lemma gamma_psi_eps (dl c g p : R) (hd0 : 0 ≤ dl) (hd1 : dl ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ / 2)
  (hg0 : 1 - dl ≤ g) (hg1 : g ≤ 1 + dl) (hp0 : exp (- c) ≤ p) (hp1 : p ≤ exp c)
  : 1 - 3 * (dl + c) ≤ g * p /\ g * p ≤ 1 + 3 * (dl + c).
Proof.
  pose proof (exp_ineq1_le (- c)) as l. pose proof (exp_le_two_lin c hc0 hc1) as u.
  assert (m0 : 0 ≤ dl * c) by (apply Rmult_le_pos; linarith).
  assert (m1 : dl * c ≤ dl * / 2) by (apply Rmult_le_compat_l; linarith).
  split.
  - assert (a1 : (1 - dl) * p ≤ g * p) by (apply Rmult_le_compat_r; linarith).
    assert (a2 : (1 - dl) * (1 - c) ≤ (1 - dl) * p) by (apply Rmult_le_compat_l; linarith).
    assert (e : (1 - dl) * (1 - c) = 1 - dl - c + dl * c) by ring_paths.
    linarith.
  - assert (a1 : g * p ≤ (1 + dl) * p) by (apply Rmult_le_compat_r; linarith).
    assert (a2 : (1 + dl) * p ≤ (1 + dl) * (1 + 2 * c)) by (apply Rmult_le_compat_l; linarith).
    assert (e : (1 + dl) * (1 + 2 * c) = 1 + dl + 2 * c + 2 * (dl * c)) by ring_paths.
    linarith.
Qed.

(** Eq. 96 with the bound above in place of eqs. 97-100: for a weight
    [0 ≤ B ≤ K], [B (a e^{-x} - 1) x ≤ 2Kε²]. *)
Theorem stage_gamma_le (B K a x eps : R) (hB0 : 0 ≤ B) (hB : B ≤ K)
  (he0 : 0 ≤ eps) (he1 : eps ≤ / 2) (ha : / 4 ≤ a)
  (hp : 0 ≤ x -> a ≤ 1 + eps) (hm : - 3 ≤ x -> x ≤ 0 -> 1 - eps ≤ a)
  : B * ((a * exp (- x) - 1) * x) ≤ 2 * (K * (eps * eps)).
Proof.
  pose proof (exp_shift_mul_le a x eps he0 he1 ha hp hm) as s.
  pose proof (Rle_0_sqr eps) as sq.
  assert (m1 : B * ((a * exp (- x) - 1) * x) ≤ B * (2 * (eps * eps)))
    by (apply Rmult_le_compat_l; assumption).
  assert (m2 : B * (2 * (eps * eps)) ≤ K * (2 * (eps * eps)))
    by (apply Rmult_le_compat_r; [linarith | exact hB]).
  assert (e : K * (2 * (eps * eps)) = 2 * (K * (eps * eps))) by ring_paths.
  linarith.
Qed.

(** * 3. Eq. 94's term *)

(** Eq. 94: for [0 ≤ g ≤ G] and [s ≥ -1],
    [g (x e^{-x}) (e^{-s} - (1 - s)) ≤ G s²]; the term is at most [0]
    when [x < 0]. *)
Theorem eq94_term_le (g G x s : R) (hg0 : 0 ≤ g) (hg : g ≤ G) (hs : - 1 ≤ s)
  : g * (x * exp (- x)) * (exp (- s) - (1 - s)) ≤ G * (s * s).
Proof.
  pose proof (exp_neg_ge_sub s) as b0. pose proof (exp_neg_le_quad s hs) as b1.
  pose proof (mul_exp_neg_le_one x) as y1. pose proof (Rle_0_sqr s) as sq.
  destruct (Rle_lt_dec (x * exp (- x)) 0) as [y0 | y0].
  - assert (m1 : g * (x * exp (- x)) ≤ g * 0) by (apply Rmult_le_compat_l; assumption).
    assert (z : g * 0 = 0) by ring_paths.
    assert (m2 : g * (x * exp (- x)) * (exp (- s) - (1 - s)) ≤ 0 * (exp (- s) - (1 - s)))
      by (apply Rmult_le_compat_r; linarith).
    assert (z2 : 0 * (exp (- s) - (1 - s)) = 0) by ring_paths.
    assert (m3 : 0 ≤ G * (s * s)) by (apply Rmult_le_pos; linarith).
    linarith.
  - assert (m1 : g * (x * exp (- x)) ≤ g * 1) by (apply Rmult_le_compat_l; assumption).
    assert (m2 : g * (x * exp (- x)) * (exp (- s) - (1 - s)) ≤ G * (exp (- s) - (1 - s)))
      by (apply Rmult_le_compat_r; linarith).
    assert (m3 : G * (exp (- s) - (1 - s)) ≤ G * (s * s))
      by (apply Rmult_le_compat_l; linarith).
    linarith.
Qed.

(** * 4. Summability *)

(** With [ε] of order [C/ln∘ᴷ t], the bound [ε²/∏_{r≤K} ln∘ʳ t] that
    [stage_gamma_le] leaves (the paper's [1/(t ∏_{r=1}^{m-1} log∘ʳ t)]
    with [K = m - 1]) has bounded partial sums along [a + t + 1]: each
    term is at most [C²/(∏_{r≤K} ln∘ʳ · ln∘ᴷ)], which
    Analysis/IteratedLogRecip's [iter_ln_level_series] sums. *)
Theorem level_sq_series (K : nat) (a C : R) (ha : forall r, (r <= K)%nat -> 1 ≤ iter_ln r a)
  (T : nat)
  : sum_range (fun t => (C * / iter_ln K (a + INR (S t))) * (C * / iter_ln K (a + INR (S t)))
      * / iter_ln_prod (S K) (a + INR (S t))) T
    ≤ C * C * / iter_ln K a.
Proof.
  pose proof (iter_ln_level_series K a ha T) as s.
  assert (sq : 0 ≤ C * C) by apply Rle_0_sqr.
  assert (m : C * C * sum_range (fun t => / (iter_ln_prod (S K) (a + INR (S t))
      * iter_ln K (a + INR (S t)))) T ≤ C * C * / iter_ln K a)
    by (apply Rmult_le_compat_l; assumption).
  rewrite sum_range_mult_l in m.
  refine (Rle_trans _ _ _ (sum_range_le _ _ T _) m).
  intros t _.
  set (y := a + INR (S t)).
  assert (y1 : forall r, (r <= K)%nat -> 1 ≤ iter_ln r y).
  { intros r hr. pose proof (ha r hr). pose proof (INR_S_pos t).
    pose proof (iter_ln_mono K a y ha ltac:(unfold y; linarith) r hr). linarith. }
  pose proof (y1 K (leq_refl _)) as L1.
  pose proof (iter_ln_prod_ge_1 (S K) y (fun r hr => y1 r (leq_pred' hr))) as P1.
  set (L := iter_ln K y) in *. set (P := iter_ln_prod (S K) y) in *.
  assert (L0 : 0 < L) by linarith. assert (P0 : 0 < P) by linarith.
  assert (e : (C / L * (C / L)) / P = (C * C) / (P * L) * / L)
    by (field_paths; split; apply Rlt_Req_neq'; assumption).
  rewrite e.
  assert (iL : / L ≤ 1).
  { pose proof (Rinv_pos _ L0) as iL0.
    assert (h : / L * 1 ≤ / L * L) by (apply Rmult_le_compat_l; linarith).
    assert (h2 : / L * L = 1) by (field_paths; apply Rlt_Req_neq'; exact L0).
    assert (h3 : / L * 1 = / L) by ring_paths.
    linarith. }
  assert (q : 0 ≤ (C * C) / (P * L))
    by (apply Rmult_le_pos;
        [exact sq | exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ P0 L0)))]).
  assert (m2 : (C * C) / (P * L) * / L ≤ (C * C) / (P * L) * 1)
    by (apply Rmult_le_compat_l; assumption).
  assert (e2 : (C * C) / (P * L) * 1 = (C * C) / (P * L)) by ring_paths.
  linarith.
Qed.

