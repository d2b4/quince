(** The moments inside one cycle of Reddi, Kale and Kumar's second
    counterexample: the gradient is [C = p + r] once every [C] rounds and
    [-1] otherwise. Inside a cycle the moments have closed forms
    ([adam_cycle_moments]): [m_{Ck+i+1} = β₁ⁱ m_{Ck+1} - (1 - β₁ⁱ)] and
    [v_{Ck+i+1} = β₂ⁱ v_{Ck+1} + (1 - β₂ⁱ)]; at a cycle's start
    [m ≤ C] and [(1 - β₂) C² ≤ v ≤ C²] ([adam_cycle_start]). Writing
    [β₂ = q²], [√v ≥ qⁱ C √(1 - q²)] in round [i] of a cycle
    ([adam_cycle_w_lower]), and once [q^p C ≤ 1], [v ≤ 2] from round [p]
    of a cycle on, so [√v ≤ 2] ([adam_cycle_w_upper]).
    [Learning/AdamMomentRound] bounds a cycle's move with these.

    The proof departs from the source's Appendix B: it uses [m ≤ C]
    where the source proves [m_{kC} ≤ 0] from its first condition on
    [C]. Its period is [C] with the large gradient at [t mod C = 1],
    rounds counted from [1]; here rounds are counted from [0] and the
    large gradient is at [t mod C = 0].

    Written here, following Reddi, Kale and Kumar, *On the Convergence
    of Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, the proof of
    Theorem 2 in Appendix B (pp. 12-14).

    Contents:
    1. Moments inside a cycle

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Pow.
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

  Lemma adam_cycle_q_pos : 0 < q.
  Proof. linarith. Qed.

  Lemma adam_cycle_qq_bounds : (0 ≤ q * q) * (q * q ≤ 1) * (0 < 1 - q * q).
  Proof.
    pose proof adam_cycle_q_pos.
    assert (h : q * q < 1).
    { assert (q * q ≤ q * 1) by (apply Rmult_le_compat_l; linarith). linarith. }
    refine (_, _, _); [apply Rle_0_sqr | linarith | linarith].
  Qed.

  Lemma adam_cycle_C_ge_one : 1 ≤ INR C.
  Proof.
    rewrite INR_add. pose proof (INR_nonneg p).
    pose proof (INR_le 1 r hr) as h. change (INR 1) with (1 + 0) in h. linarith.
  Qed.

  Lemma adam_cycle_C_succ : {c : nat & C = S c}.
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
    destruct adam_cycle_qq_bounds as [[hq0 hq1'] _]. pose proof adam_cycle_C_ge_one as hC1.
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
      destruct adam_cycle_C_succ as [c eC].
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
    destruct adam_cycle_qq_bounds as [[hq0 hq1'] hq2]. pose proof adam_cycle_C_ge_one.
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
    destruct adam_cycle_qq_bounds as [[hq0 hq1'] hq2].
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

  Lemma adam_cycle_w_lower (k i : nat) (hi : (i < C)%nat)
    : (0 < pow q i * (INR C * sqrt (1 - q * q)))
      * (pow q i * (INR C * sqrt (1 - q * q)) ≤ sqrt (m2 (S (C * k + i)))).
  Proof.
    destruct adam_cycle_qq_bounds as [_ hq2]. pose proof adam_cycle_C_ge_one.
    assert (hz : 0 < pow q i * (INR C * sqrt (1 - q * q))).
    { apply Rmult_lt_0_compat; [exact (pow_lt q i adam_cycle_q_pos)|].
      apply Rmult_lt_0_compat; [linarith | exact (sqrt_lt_pos _ hq2)]. }
    refine (hz, _).
    rewrite <- (sqrt_square _ (Rlt_le_incl _ _ hz)).
    apply sqrt_le_mono; [apply Rle_0_sqr | exact (adam_cycle_v_lower k i hi)].
  Qed.

  Context (H1 : pow q p * INR C ≤ 1).

  (** From round [p] of a cycle on, [v ≤ 2], so [√v ≤ 2]. *)
  Lemma adam_cycle_w_upper (k i : nat) (hi : (i < C)%nat) (hpi : (p <= i)%nat)
    : sqrt (m2 (S (C * k + i))) ≤ 2.
  Proof.
    destruct adam_cycle_qq_bounds as [[hq0 hq1'] hq2].
    destruct (adam_cycle_start k) as [_ hv].
    rewrite (snd (adam_cycle_moments k i hi)).
    pose proof (pow_le (q * q) i hq0). pose proof (pow_le_one (q * q) i hq0 hq1').
    pose proof (pow_le_pow_le_one (q * q) p i hq0 hq1' hpi) as hpp.
    pose proof (pow_le q p (Rlt_le_incl _ _ adam_cycle_q_pos)) as hqp. pose proof adam_cycle_C_ge_one.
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
End AdamMomentCycle.
