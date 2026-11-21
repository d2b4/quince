(** One cycle of Reddi, Kale and Kumar's second counterexample: with the
    gradient [C = p + r] once every [C] rounds and [-1] otherwise, a
    cycle from round [Ck], [k ≥ 1], moves Adam's iterate up by at least
    [λ/√(Ck + 1)], [λ > 0], or to [1] ([adam_cycle_progress]).

    Inside a cycle the moments have closed forms
    ([adam_cycle_moments]): [m_{Ck+i+1} = β₁ⁱ m_{Ck+1} - (1 - β₁ⁱ)] and
    [v_{Ck+i+1} = β₂ⁱ v_{Ck+1} + (1 - β₂ⁱ)]; at a cycle's start
    [m ≤ C] and [(1 - β₂) C² ≤ v ≤ C²] ([adam_cycle_start]). Writing
    [β₂ = q²] and [γ = β₁/q < 1], the round [Ck + i] moves [x] by
    [α(1 - β₁ⁱ)/(√(Ck+i+1) √v)] up and at most [α γⁱ/(√(Ck+1) √(1 - q²))]
    down. Once [q^p C ≤ 1], [v ≤ 2] from round [p] of a cycle on, and
    [√(Ck + i + 1) ≤ 2 √(Ck + 1)] for [k ≥ 1]; so the [r] late rounds
    gain [α r (1 - β₁^p)/(4 √(Ck+1))] and the whole cycle loses at most
    [α/((1 - γ) √(1 - q²) √(Ck+1))], which [adam_lambda_pos] makes
    smaller. [Learning/AdamMoment]'s [clamp_walk_min] then bounds the
    clamped walk.

    The proof departs from the source's Appendix B: it uses [m ≤ C]
    where the source proves [m_{kC} ≤ 0] from its first condition on
    [C], and compares [√(Ck + i + 1)] with [2 √(Ck + 1)] for every
    [k ≥ 1] where the source takes [t ≥ T'] with [√(t + C) ≤ τ √t],
    [τ ≤ 3/2]. Its conditions on [C] become [q^p C ≤ 1], the source's
    second at [p = C/2] up to a factor, and [adam_lambda_pos]'s
    hypothesis, in place of its third. Its period is [C] with the large
    gradient at [t mod C = 1], rounds counted from [1]; here rounds are
    counted from [0] and the large gradient is at [t mod C = 0].

    Written here, following Reddi, Kale and Kumar, *On the Convergence
    of Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, the proof of
    Theorem 2 in Appendix B (pp. 12-14).

    Contents:
    1. Moments inside a cycle
    2. One round's move
    3. One cycle
    4. Examples

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Learning Require Import AdamMoment.

Local Open Scope hierarchy_scope.

(** A convex combination of two numbers below [M] is below [M]. *)
Local Lemma convex_le `{lem : ExcludedMiddle} `{ua : Univalence} (w a b M : R)
  (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : a ≤ M) (hb : b ≤ M)
  : w * a + (1 - w) * b ≤ M.
Proof.
  assert (0 ≤ w * (M - a)) by (apply Rmult_le_pos; linarith).
  assert (0 ≤ (1 - w) * (M - b)) by (apply Rmult_le_pos; linarith).
  linarith.
Qed.

(** A late round's move up, against [α/(2√(Ck+1))] and [v ≤ 4]. *)
Local Lemma late_up_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a u w B Bp : R)
  (ha0 : 0 ≤ a) (hau : a ≤ u) (hw0 : 0 < w) (hw : w ≤ 2) (hB0 : 0 ≤ B) (hB : B ≤ Bp)
  (hBp : Bp ≤ 1)
  : a * ((1 - Bp) / 2) ≤ u * (1 - B) / w.
Proof.
  assert (h2 : 0 < 2) by (pose proof Rlt_0_1; linarith).
  pose proof (Rinv_le_contravar _ _ hw0 hw) as hi.
  assert (h1 : a * (1 - Bp) ≤ u * (1 - B)).
  { assert (a * (1 - Bp) ≤ u * (1 - Bp)) by (apply Rmult_le_compat_r; linarith).
    assert (u * (1 - Bp) ≤ u * (1 - B)) by (apply Rmult_le_compat_l; linarith).
    linarith. }
  assert (h3 : a * (1 - Bp) * / 2 ≤ u * (1 - B) * / 2)
    by (apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ h2)) | exact h1]).
  assert (h4 : u * (1 - B) * / 2 ≤ u * (1 - B) * / w).
  { apply Rmult_le_compat_l; [|exact hi].
    apply Rmult_le_pos; linarith. }
  refine (Rle_rewrite_l (x := a * (1 - Bp) * / 2) _ (Rle_trans _ _ _ h3 h4)). cring_paths.
Qed.

(** A round's move down, from [m_{Ck+1} ≤ C] and [√v ≥ qⁱ C √(1 - q²)]. *)
Local Lemma down_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a u w B M K Cr c : R)
  (hu0 : 0 < u) (hua : u ≤ a) (hB : 0 ≤ B) (hK : 0 < K) (hCr : 0 < Cr) (hc : 0 < c)
  (hM : M ≤ Cr) (hw : K * (Cr * c) ≤ w)
  : u * (B * M) / w ≤ a * (B * / K) * / c.
Proof.
  assert (hKc : 0 < K * (Cr * c)) by (repeat apply Rmult_lt_0_compat; assumption).
  assert (hw0 : 0 < w) by linarith.
  pose proof (Rinv_pos _ hw0) as hiw. pose proof (Rinv_pos _ hK) as hiK.
  pose proof (Rinv_pos _ hc) as hic.
  assert (hR : 0 ≤ a * (B * / K) * / c).
  { repeat apply Rmult_le_pos; try linarith; apply Rlt_le_incl; assumption. }
  destruct (Rle_lt_dec M 0) as [hM0 | hM0].
  - assert (e : u * (B * M) / w = - (u * (B * (- M)) * / w)) by cring_paths.
    assert (0 ≤ u * (B * (- M)) * / w).
    { repeat apply Rmult_le_pos; try linarith; apply Rlt_le_incl; assumption. }
    rewrite e. linarith.
  - assert (h1 : u * (B * M) ≤ a * (B * Cr)).
    { assert (u * (B * M) ≤ a * (B * M))
        by (apply Rmult_le_compat_r; [apply Rmult_le_pos; linarith | exact hua]).
      assert (a * (B * M) ≤ a * (B * Cr))
        by (apply Rmult_le_compat_l; [linarith | apply Rmult_le_compat_l; linarith]).
      linarith. }
    assert (h2 : u * (B * M) * / w ≤ a * (B * Cr) * / w)
      by (apply Rmult_le_compat_r; [apply Rlt_le_incl; exact hiw | exact h1]).
    assert (h3 : a * (B * Cr) * / w ≤ a * (B * Cr) * / (K * (Cr * c))).
    { apply Rmult_le_compat_l; [repeat apply Rmult_le_pos; linarith|].
      exact (Rinv_le_contravar _ _ hKc hw). }
    refine (Rle_trans _ _ _ h2 (Rle_trans _ _ _ h3 (Rle_rewrite_l (x := a * (B * / K) * / c) _ (Rle_refl _)))).
    cfield_paths. repeat split; apply Rlt_neq; assumption.
Qed.

(** [(1 - γ) Σ_{i<n} A γⁱ = A (1 - γⁿ)]. *)
Local Lemma geom_scaled `{ua : Univalence} (A gam : R) (n : nat)
  : (1 - gam) * sum_range (fun i => A * pow gam i) n = A * (1 - pow gam n).
Proof.
  induction n as [|n IH].
  - rewrite pow_0. change (sum_range (fun i => A * pow gam i) 0) with 0. cring_paths.
  - rewrite sum_range_succ, pow_S.
    refine (_ @ ap (fun z => z + (1 - gam) * (A * pow gam n)) IH @ _); cring_paths.
Qed.

(** [Σ_{i<n} (c - f i) = n c - Σ_{i<n} f i]. *)
Local Lemma sum_const_sub `{ua : Univalence} (c : R) (f : nat -> R) (n : nat)
  : sum_range (fun i => c - f i) n = INR n * c - sum_range f n.
Proof.
  induction n as [|n IH].
  - change (0 = 0 * c - 0). cring_paths.
  - rewrite !sum_range_succ, IH. change (INR (S n)) with (1 + INR n). cring_paths.
Qed.

(** [Σ_{i<p+r} f i] splits after [p] terms. *)
Local Lemma sum_split `{ua : Univalence} (f : nat -> R) (p r : nat)
  : sum_range f (p + r) = sum_range f p + sum_range (fun j => f (p + j)%nat) r.
Proof. exact (fold_range_add f p r). Qed.

(** [(1/q)ⁱ = 1/qⁱ]. *)
Local Lemma pow_inv_pos `{lem : ExcludedMiddle} `{ua : Univalence} (q : R) (hq : 0 < q) (i : nat)
  : pow (/ q) i = / pow q i.
Proof.
  induction i as [|i IH].
  - rewrite !pow_0. cfield_paths.
  - rewrite !pow_S, IH. pose proof (pow_lt q i hq).
    cfield_paths. split; apply Rlt_neq; assumption.
Qed.

Section AdamMomentCycle.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (b1 q alpha x0 : R) (g : nat -> R) (p r : nat)
    (hb1 : 0 ≤ b1) (hbq : b1 < q) (hq1 : q < 1) (ha : 0 < alpha)
    (hx0 : -1 ≤ x0) (hx1 : x0 ≤ 1)
    (hgC : forall k, g ((p + r) * k)%nat = INR (p + r))
    (hg1 : forall k i, (0 < i)%nat -> (i < p + r)%nat -> g ((p + r) * k + i)%nat = -1)
    (hr : (0 < r)%nat).

  Local Notation C := (p + r)%nat.
  Local Notation m1 := (adam_m1 b1 g).
  Local Notation m2 := (adam_m2 (q * q) g).
  Local Notation x := (adam_iter b1 (q * q) alpha x0 g).
  Local Notation d := (adam_step b1 (q * q) alpha g).

  Local Lemma q_pos : 0 < q.
  Proof. linarith. Qed.

  Local Lemma qq_bounds : (0 ≤ q * q) * (q * q ≤ 1) * (0 < 1 - q * q).
  Proof.
    pose proof q_pos.
    assert (h : q * q < 1).
    { assert (q * q ≤ q * 1) by (apply Rmult_le_compat_l; linarith). linarith. }
    refine (_, _, _); [apply Rle_0_sqr | linarith | linarith].
  Qed.

  Local Lemma C_ge_one : 1 ≤ INR C.
  Proof.
    rewrite INR_add. pose proof (INR_nonneg p).
    pose proof (INR_le 1 r hr) as h. change (INR 1) with (1 + 0) in h. linarith.
  Qed.

  Local Lemma C_succ : {c : nat & C = S c}.
  Proof.
    destruct r as [|r']; [destruct (not_lt_zero_r _ hr)|].
    exact (_; nat_add_succ_r p r').
  Qed.

  (** * 1. Moments inside a cycle *)

  Lemma adam_cycle_moments (k i : nat) (hi : (i < C)%nat)
    : (m1 (S (C * k + i)) = pow b1 i * m1 (S (C * k)) - (1 - pow b1 i))
      * (m2 (S (C * k + i)) = pow (q * q) i * m2 (S (C * k)) + (1 - pow (q * q) i)).
  Proof.
    induction i as [|i IH].
    - rewrite nat_add_zero_r, !pow_0. split; cring_paths.
    - destruct (IH (leq_succ_l hi)) as [e1 e2].
      pose proof (hg1 k (S i) _ hi) as hg.
      rewrite nat_add_succ_r in hg |- *.
      change (m1 (S (S (C * k + i)))) with (b1 * m1 (S (C * k + i)) + (1 - b1) * g (S (C * k + i))).
      change (m2 (S (S (C * k + i))))
        with (q * q * m2 (S (C * k + i)) + (1 - q * q) * (g (S (C * k + i)) * g (S (C * k + i)))).
      rewrite e1, e2, hg, !pow_S. split; cring_paths.
  Qed.

  (** The moments at a cycle's start: [m ≤ C] and [0 ≤ v ≤ C²]. *)
  Local Lemma adam_cycle_start_raw (k : nat)
    : (m1 (C * k) ≤ INR C) * (0 ≤ m2 (C * k)) * (m2 (C * k) ≤ INR C * INR C).
  Proof.
    destruct qq_bounds as [[hq0 hq1'] _]. pose proof C_ge_one as hC1.
    assert (hCC : 1 ≤ INR C * INR C).
    { assert (INR C * 1 ≤ INR C * INR C) by (apply Rmult_le_compat_l; linarith). linarith. }
    induction k as [|k [[IH1 IH2] IH3]].
    - rewrite nat_mul_zero_r. refine (_, _, _); simpl; linarith.
    - assert (hs1 : m1 (S (C * k)) ≤ INR C).
      { change (b1 * m1 (C * k) + (1 - b1) * g (C * k) ≤ INR C). rewrite hgC.
        apply convex_le; linarith. }
      assert (hs2 : m2 (S (C * k)) ≤ INR C * INR C).
      { change (q * q * m2 (C * k) + (1 - q * q) * (g (C * k) * g (C * k)) ≤ INR C * INR C).
        rewrite hgC. apply convex_le; linarith. }
      assert (hs0 : 0 ≤ m2 (S (C * k))) by (apply adam_m2_nonneg; assumption).
      destruct C_succ as [c eC].
      assert (hc : (c < C)%nat) by (rewrite eC; exact (leq_refl _)).
      destruct (adam_cycle_moments k c hc) as [e1 e2].
      assert (et : (C * S k = S (C * k + c))%nat).
      { rewrite nat_mul_succ_r, <- nat_add_succ_r, <- eC. reflexivity. }
      rewrite et.
      rewrite e1, e2.
      pose proof (pow_le b1 c hb1). pose proof (pow_le_one b1 c hb1 ltac:(linarith)).
      pose proof (pow_le (q * q) c hq0). pose proof (pow_le_one (q * q) c hq0 hq1').
      refine (_, _, _).
      + refine (Rle_rewrite_l (x := pow b1 c * m1 (S (C * k)) + (1 - pow b1 c) * (-1))
                  _ (convex_le _ _ _ _ _ _ hs1 _)); [cring_paths | assumption | assumption | linarith].
      + assert (0 ≤ pow (q * q) c * m2 (S (C * k))) by (apply Rmult_le_pos; assumption).
        linarith.
      + refine (Rle_rewrite_l (x := pow (q * q) c * m2 (S (C * k)) + (1 - pow (q * q) c) * 1)
                  _ (convex_le _ _ _ _ _ _ hs2 hCC)); [cring_paths | assumption | assumption].
  Qed.

  (** The moments after a cycle's first round. *)
  Lemma adam_cycle_start (k : nat)
    : (m1 (S (C * k)) ≤ INR C) * ((1 - q * q) * (INR C * INR C) ≤ m2 (S (C * k)))
      * (m2 (S (C * k)) ≤ INR C * INR C).
  Proof.
    destruct qq_bounds as [[hq0 hq1'] hq2]. pose proof C_ge_one.
    destruct (adam_cycle_start_raw k) as [[h1 h2] h3].
    change (m1 (S (C * k))) with (b1 * m1 (C * k) + (1 - b1) * g (C * k)).
    change (m2 (S (C * k))) with (q * q * m2 (C * k) + (1 - q * q) * (g (C * k) * g (C * k))).
    rewrite hgC. refine (_, _, _).
    - apply convex_le; linarith.
    - assert (0 ≤ q * q * m2 (C * k)) by (apply Rmult_le_pos; assumption). linarith.
    - apply convex_le; linarith.
  Qed.

  (** Inside a cycle, [v ≥ q²ⁱ (1 - q²) C²]. *)
  Local Lemma adam_cycle_v_lower (k i : nat) (hi : (i < C)%nat)
    : (pow q i * (INR C * sqrt (1 - q * q))) * (pow q i * (INR C * sqrt (1 - q * q)))
      ≤ m2 (S (C * k + i)).
  Proof.
    destruct qq_bounds as [[hq0 hq1'] hq2].
    destruct (adam_cycle_start k) as [[_ hv] _].
    rewrite (snd (adam_cycle_moments k i hi)).
    pose proof (pow_le (q * q) i hq0). pose proof (pow_le_one (q * q) i hq0 hq1').
    pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hq2)) as es.
    assert (e : (pow q i * (INR C * sqrt (1 - q * q))) * (pow q i * (INR C * sqrt (1 - q * q)))
                = pow (q * q) i * ((1 - q * q) * (INR C * INR C))).
    { rewrite pow_mult_distrib. set (s := sqrt (1 - q * q)) in *. rewrite <- es. cring_paths. }
    rewrite e.
    assert (pow (q * q) i * ((1 - q * q) * (INR C * INR C)) ≤ pow (q * q) i * m2 (S (C * k)))
      by (apply Rmult_le_compat_l; assumption).
    linarith.
  Qed.

  Local Lemma adam_cycle_w_lower (k i : nat) (hi : (i < C)%nat)
    : (0 < pow q i * (INR C * sqrt (1 - q * q)))
      * (pow q i * (INR C * sqrt (1 - q * q)) ≤ sqrt (m2 (S (C * k + i)))).
  Proof.
    destruct qq_bounds as [_ hq2]. pose proof C_ge_one.
    assert (hz : 0 < pow q i * (INR C * sqrt (1 - q * q))).
    { apply Rmult_lt_0_compat; [exact (pow_lt q i q_pos)|].
      apply Rmult_lt_0_compat; [linarith | exact (sqrt_lt_pos _ hq2)]. }
    refine (hz, _).
    rewrite <- (sqrt_square _ (Rlt_le_incl _ _ hz)).
    apply sqrt_le_mono; [apply Rle_0_sqr | exact (adam_cycle_v_lower k i hi)].
  Qed.

  Context (H1 : pow q p * INR C ≤ 1).

  (** From round [p] of a cycle on, [v ≤ 2], so [√v ≤ 2]. *)
  Local Lemma adam_cycle_w_upper (k i : nat) (hi : (i < C)%nat) (hpi : (p <= i)%nat)
    : sqrt (m2 (S (C * k + i))) ≤ 2.
  Proof.
    destruct qq_bounds as [[hq0 hq1'] hq2].
    destruct (adam_cycle_start k) as [_ hv].
    rewrite (snd (adam_cycle_moments k i hi)).
    pose proof (pow_le (q * q) i hq0). pose proof (pow_le_one (q * q) i hq0 hq1').
    pose proof (pow_le_pow_le_one (q * q) p i hq0 hq1' hpi) as hpp.
    pose proof (pow_le q p (Rlt_le_incl _ _ q_pos)) as hqp. pose proof C_ge_one.
    assert (hz : pow (q * q) p * (INR C * INR C) ≤ 1).
    { assert (e : pow (q * q) p * (INR C * INR C) = (pow q p * INR C) * (pow q p * INR C))
        by (rewrite pow_mult_distrib; cring_paths).
      rewrite e.
      assert ((pow q p * INR C) * (pow q p * INR C) ≤ (pow q p * INR C) * 1)
        by (apply Rmult_le_compat_l; [apply Rmult_le_pos; linarith | exact H1]).
      linarith. }
    assert (h1 : pow (q * q) i * m2 (S (C * k)) ≤ pow (q * q) i * (INR C * INR C))
      by (apply Rmult_le_compat_l; assumption).
    assert (h2 : pow (q * q) i * (INR C * INR C) ≤ pow (q * q) p * (INR C * INR C))
      by (apply Rmult_le_compat_r; [apply Rle_0_sqr | exact hpp]).
    assert (h22 : 0 ≤ 2) by (pose proof Rlt_0_1; linarith).
    rewrite <- (sqrt_square 2 h22).
    apply sqrt_le_mono; [|linarith].
    assert (0 ≤ pow (q * q) i * m2 (S (C * k))).
    { apply Rmult_le_pos; [assumption|].
      destruct (adam_cycle_start k) as [[_ hv'] _].
      assert (0 ≤ (1 - q * q) * (INR C * INR C)) by (apply Rmult_le_pos; [linarith | apply Rle_0_sqr]).
      linarith. }
    linarith.
  Qed.

  (** * 2. One round's move *)

  (** For [k ≥ 1] the step size [α/√(Ck+i+1)] inside a cycle is between
      [α/(2√(Ck+1))] and [α/√(Ck+1)]. *)
  Local Lemma adam_cycle_rate (k i : nat) (hk : (1 <= k)%nat) (hi : (i < C)%nat)
    : (alpha * / (2 * sqrt (INR (S (C * k)))) ≤ alpha / sqrt (INR (S (C * k + i))))
      * (alpha / sqrt (INR (S (C * k + i))) ≤ alpha / sqrt (INR (S (C * k))))
      * (0 < sqrt (INR (S (C * k + i)))) * (0 < sqrt (INR (S (C * k)))).
  Proof.
    change (INR (S (C * k + i))) with (1 + INR (C * k + i)).
    change (INR (S (C * k))) with (1 + INR (C * k)).
    rewrite INR_add, INR_mul_nat.
    pose proof (INR_nonneg i). pose proof (INR_nonneg C). pose proof C_ge_one.
    pose proof (INR_le _ _ hk) as hk'. change (INR 1) with (1 + 0) in hk'.
    pose proof (INR_le _ _ (leq_succ_l hi)) as hiC.
    assert (hCk : INR C * 1 ≤ INR C * INR k) by (apply Rmult_le_compat_l; linarith).
    assert (hD0 : 0 < 1 + INR C * INR k) by linarith.
    assert (hU0 : 0 < 1 + (INR C * INR k + INR i)) by linarith.
    pose proof (sqrt_lt_pos _ hD0) as hD. pose proof (sqrt_lt_pos _ hU0) as hU.
    assert (h22 : 0 ≤ 2 * 2) by (pose proof Rlt_0_1; linarith).
    assert (hUD : sqrt (1 + (INR C * INR k + INR i)) ≤ 2 * sqrt (1 + INR C * INR k)).
    { assert (e : 2 * sqrt (1 + INR C * INR k) = sqrt ((2 * 2) * (1 + INR C * INR k))).
      { rewrite (sqrt_mult_nonneg _ _ h22 (Rlt_le_incl _ _ hD0)).
        rewrite (sqrt_square 2) by (pose proof Rlt_0_1; linarith). reflexivity. }
      rewrite e. apply sqrt_le_mono; linarith. }
    assert (hDU : sqrt (1 + INR C * INR k) ≤ sqrt (1 + (INR C * INR k + INR i)))
      by (apply sqrt_le_mono; linarith).
    refine (_, _, hU, hD).
    - apply Rmult_le_compat_l; [linarith|]. exact (Rinv_le_contravar _ _ hU hUD).
    - apply Rmult_le_compat_l; [linarith|]. exact (Rinv_le_contravar _ _ hD hDU).
  Qed.

  Local Notation D k := (sqrt (INR (S (C * k)))).
  Local Notation gam := (b1 / q).

  (** The bound on a round's move down. *)
  Local Definition down (k i : nat) : R
    := alpha / D k * / sqrt (1 - q * q) * pow gam i.

  (** One round's move: at least [-down], and from round [p] on at least
      [α (1 - β₁^p)/(4 √(Ck+1))] more. *)
  Local Lemma adam_round (k i : nat) (hk : (1 <= k)%nat) (hi : (i < C)%nat)
    : (0 - down k i ≤ d (C * k + i))
      * ((p <= i)%nat -> alpha * / (2 * D k) * ((1 - pow b1 p) / 2) - down k i ≤ d (C * k + i)).
  Proof.
    destruct qq_bounds as [_ hq2]. pose proof C_ge_one.
    destruct (adam_cycle_rate k i hk hi) as [[[hr1 hr2] hU] hD].
    destruct (adam_cycle_w_lower k i hi) as [hz hw].
    destruct (adam_cycle_start k) as [[hM _] _].
    pose proof (pow_le b1 i hb1) as hB0. pose proof (pow_le_one b1 i hb1 ltac:(linarith)) as hB1.
    assert (hw0 : 0 < sqrt (m2 (S (C * k + i)))) by linarith.
    assert (hu0 : 0 < alpha / sqrt (INR (S (C * k + i))))
      by (apply Rmult_lt_0_compat; [exact ha | exact (Rinv_pos _ hU)]).
    assert (e : d (C * k + i)
                = alpha / sqrt (INR (S (C * k + i))) * (1 - pow b1 i) / sqrt (m2 (S (C * k + i)))
                  - alpha / sqrt (INR (S (C * k + i))) * (pow b1 i * m1 (S (C * k)))
                    / sqrt (m2 (S (C * k + i)))).
    { unfold adam_step. rewrite (fst (adam_cycle_moments k i hi)). cring_paths. }
    assert (hdown : alpha / sqrt (INR (S (C * k + i))) * (pow b1 i * m1 (S (C * k)))
                      / sqrt (m2 (S (C * k + i))) ≤ down k i).
    { unfold down. rewrite (pow_mult_distrib b1 (/ q) i), (pow_inv_pos q q_pos i).
      refine (Rle_trans _ _ _ (down_bound _ _ _ _ _ (pow q i) (INR C) (sqrt (1 - q * q))
                hu0 hr2 hB0 (pow_lt q i q_pos) ltac:(linarith) (sqrt_lt_pos _ hq2) hM hw) _).
      refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths. }
    assert (hup0 : 0 ≤ alpha / sqrt (INR (S (C * k + i))) * (1 - pow b1 i)
                         / sqrt (m2 (S (C * k + i)))).
    { apply Rmult_le_pos; [apply Rmult_le_pos; linarith | apply Rlt_le_incl, Rinv_pos, hw0]. }
    rewrite e. split; [linarith|]. intros hpi.
    assert (hc0 : 0 ≤ alpha * / (2 * D k)).
    { apply Rmult_le_pos; [linarith | apply Rlt_le_incl, Rinv_pos].
      pose proof Rlt_0_1. apply Rmult_lt_0_compat; [linarith | exact hD]. }
    pose proof (late_up_bound _ _ _ (pow b1 i) (pow b1 p) hc0 hr1 hw0
                  (adam_cycle_w_upper k i hi hpi) hB0
                  (pow_le_pow_le_one b1 p i hb1 ltac:(linarith) hpi)
                  (pow_le_one b1 p hb1 ltac:(linarith))).
    linarith.
  Qed.

  (** * 3. One cycle *)

  Local Lemma gam_bounds : (0 ≤ gam) * (gam < 1).
  Proof.
    pose proof q_pos as hq. pose proof (Rinv_pos _ hq).
    assert (e : gam = 1 - (q - b1) * / q) by (cfield_paths; exact (Rlt_neq _ hq)).
    assert (0 < (q - b1) * / q) by (apply Rmult_lt_0_compat; [linarith | assumption]).
    split; [apply Rmult_le_pos; [exact hb1 | apply Rlt_le_incl; assumption] | linarith].
  Qed.

  Context (H2 : 4 < INR r * (1 - pow b1 p) * (1 - b1 / q) * sqrt (1 - q * q)).

  (** The gain of a cycle, in units of [α/√(Ck+1)]. *)
  Definition adam_lambda : R
    := INR r * (1 - pow b1 p) / 4 - / ((1 - b1 / q) * sqrt (1 - q * q)).

  Lemma adam_lambda_pos : 0 < adam_lambda.
  Proof.
    destruct qq_bounds as [_ hq2]. destruct gam_bounds as [_ hg].
    assert (hE : 0 < (1 - b1 / q) * sqrt (1 - q * q))
      by (apply Rmult_lt_0_compat; [linarith | exact (sqrt_lt_pos _ hq2)]).
    set (E := (1 - b1 / q) * sqrt (1 - q * q)) in *.
    assert (h4 : 0 < 4) by (pose proof Rlt_0_1; linarith).
    assert (e' : INR r * (1 - pow b1 p) * E = INR r * (1 - pow b1 p) * (1 - b1 / q) * sqrt (1 - q * q))
      by (unfold E; cring_paths).
    change adam_lambda with (INR r * (1 - pow b1 p) / 4 - / E).
    clearbody E.
    assert (e : INR r * (1 - pow b1 p) / 4 - / E = (INR r * (1 - pow b1 p) * E - 4) * / (4 * E)).
    { cfield_paths. split; apply Rlt_neq; assumption. }
    rewrite e. apply Rmult_lt_0_compat; [linarith|].
    apply Rinv_pos, Rmult_lt_0_compat; assumption.
  Qed.

  (** A cycle's moves add up to at least [α λ/√(Ck+1)]. *)
  Lemma adam_cycle_sum (k : nat) (hk : (1 <= k)%nat)
    : alpha * adam_lambda / D k ≤ sum_range (fun i => d (C * k + i)%nat) C.
  Proof.
    destruct qq_bounds as [_ hq2]. destruct gam_bounds as [hg0 hg1'].
    assert (h0C : (0 < C)%nat) by (destruct C_succ as [c eC]; rewrite eC; exact _).
    destruct (adam_cycle_rate k 0 hk h0C) as [_ hD].
    rewrite sum_split.
    set (c0 := alpha * / (2 * D k) * ((1 - pow b1 p) / 2)).
    assert (h1 : sum_range (fun i => 0 - down k i) p ≤ sum_range (fun i => d (C * k + i)%nat) p).
    { apply sum_range_le. intros i hi.
      exact (fst (adam_round k i hk (lt_lt_leq_trans hi (leq_add_r p r)))). }
    assert (h2 : sum_range (fun j => c0 - down k (p + j)%nat) r
                 ≤ sum_range (fun j => d (C * k + (p + j))%nat) r).
    { apply sum_range_le. intros j hj.
      exact (snd (adam_round k (p + j) hk (nat_add_l_strictly_monotone p hj)) (leq_add_r p j)). }
    rewrite !sum_const_sub in h1, h2.
    pose proof (sum_split (down k) p r) as h3.
    assert (hA : 0 ≤ alpha / D k * / sqrt (1 - q * q)).
    { repeat apply Rmult_le_pos; [linarith | |]; apply Rlt_le_incl, Rinv_pos;
        [exact hD | exact (sqrt_lt_pos _ hq2)]. }
    set (A := alpha / D k * / sqrt (1 - q * q)) in *.
    pose proof (geom_scaled A gam C) as h4. change (fun i => A * pow gam i) with (down k) in h4.
    assert (hS : sum_range (down k) C ≤ A * / (1 - gam)).
    { pose proof (pow_le gam C hg0).
      assert (h5 : sum_range (down k) C = (1 - gam) * sum_range (down k) C * / (1 - gam))
        by (cfield_paths; split; apply Rlt_neq; [exact q_pos | linarith]).
      rewrite h5. apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos; linarith|].
      rewrite h4. assert (0 ≤ A * pow gam C) by (apply Rmult_le_pos; assumption).
      assert (e : A * (1 - pow gam C) = A - A * pow gam C) by cring_paths. linarith. }
    assert (e : alpha * adam_lambda / D k = INR r * c0 - A * / (1 - gam)).
    { unfold adam_lambda, c0, A. cfield_paths.
      repeat split; apply Rlt_neq; try linarith; try exact hD; try exact (sqrt_lt_pos _ hq2);
        pose proof Rlt_0_1; linarith. }
    rewrite e. change (INR 0) with 0 in h1. linarith.
  Qed.

  (** Inside a cycle a move is down exactly when the first moment is
      positive. *)
  Local Lemma adam_step_sign (k j : nat) (hj : (j < C)%nat)
    : (0 < m1 (S (C * k + j)) -> d (C * k + j) < 0)
      * (m1 (S (C * k + j)) ≤ 0 -> 0 ≤ d (C * k + j)).
  Proof.
    destruct (adam_cycle_w_lower k j hj) as [hz hw].
    assert (hW : 0 < sqrt (m2 (S (C * k + j)))) by linarith.
    assert (hU : 0 < sqrt (INR (S (C * k + j)))).
    { apply sqrt_lt_pos. change (0 < 1 + INR (C * k + j)).
      pose proof (INR_nonneg (C * k + j)). pose proof Rlt_0_1. linarith. }
    assert (hu : 0 < alpha / sqrt (INR (S (C * k + j))))
      by (apply Rmult_lt_0_compat; [exact ha | exact (Rinv_pos _ hU)]).
    pose proof (Rinv_pos _ hW) as hiW.
    unfold adam_step. split; intros hm.
    - assert (0 < alpha / sqrt (INR (S (C * k + j))) * m1 (S (C * k + j)) / sqrt (m2 (S (C * k + j))))
        by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact hu | exact hm] | exact hiW]).
      linarith.
    - assert (e : - (alpha / sqrt (INR (S (C * k + j))) * m1 (S (C * k + j)) / sqrt (m2 (S (C * k + j))))
                  = alpha / sqrt (INR (S (C * k + j))) * (- m1 (S (C * k + j))) * / sqrt (m2 (S (C * k + j))))
        by cring_paths.
      rewrite e. apply Rmult_le_pos; [apply Rmult_le_pos; linarith | linarith].
  Qed.

  (** One cycle from round [Ck], [k ≥ 1]: [x_{C(k+1)} ≥ min(1, x_{Ck} + α λ/√(Ck+1))]. *)
  Theorem adam_cycle_progress (k : nat) (hk : (1 <= k)%nat)
    : Rmin 1 (x (C * k) + alpha * adam_lambda / D k) ≤ x (C * S k).
  Proof.
    pose proof (clamp_walk_min (fun j => x (C * k + j)%nat) (fun j => d (C * k + j)%nat) C) as hw.
    cbv beta in hw. rewrite nat_add_zero_r in hw. rewrite nat_mul_succ_r.
    refine (Rle_trans _ _ _ _ (hw _ (adam_iter_le_one _ _ _ _ _ hx1 _) _)).
    - apply Rmin_mono; [exact (Rle_refl _)|].
      pose proof (adam_cycle_sum k hk). linarith.
    - intros j hj. rewrite nat_add_succ_r. reflexivity.
    - intros j hj hd.
      pose proof (leq_succ_l hj) as hj'.
      destruct (Rle_lt_dec (m1 (S (C * k + j))) 0) as [hm | hm].
      2: exact (fst (adam_step_sign k j hj') hm).
      assert (hm' : m1 (S (C * k + S j)) ≤ 0).
      { rewrite nat_add_succ_r.
        change (b1 * m1 (S (C * k + j)) + (1 - b1) * g (S (C * k + j)) ≤ 0).
        pose proof (hg1 k (S j) _ hj) as hg. rewrite nat_add_succ_r in hg. rewrite hg.
        assert (b1 * m1 (S (C * k + j)) ≤ b1 * 0) by (apply Rmult_le_compat_l; assumption).
        assert (e : b1 * 0 = 0) by cring_paths.
        linarith. }
      pose proof (snd (adam_step_sign k (S j) hj) hm'). linarith.
  Qed.

End AdamMomentCycle.

(** * 4. Examples *)

(** With no early rounds, [p = 0], the gain is only the loss
    [-1/((1 - γ) √(1 - q²))]. *)
Example adam_lambda_p_zero `{lem : ExcludedMiddle} `{ua : Univalence} (b1 q : R) (r : nat)
  : adam_lambda b1 q 0 r = - / ((1 - b1 / q) * sqrt (1 - q * q)).
Proof. unfold adam_lambda. rewrite pow_0. cring_paths. Qed.
