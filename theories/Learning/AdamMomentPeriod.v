(** Theorem 2 of Reddi, Kale and Kumar: for constant [β₁, β₂ ∈ [0, 1)]
    with [β₁ < √β₂] there is an online convex problem on [[-1, 1]] on
    which Adam's average regret does not tend to [0]
    ([adam_moment_nonconvergence]). The problem is
    [Learning/AdamMomentCycle]'s, with a period [C = p + r] that
    [adam_period_exists] chooses.

    With [q = √β₂], the period needs [q^p C ≤ 1] and
    [4 < r (1 - β₁^p)(1 - β₁/q) √(1 - q²)]. The second holds once [r] is
    large and [p ≥ 1], since [β₁^p ≤ β₁]. For the first, Bernoulli's
    inequality gives [(1/q)^j ≥ j h], [h = 1/q - 1], so at [p = 2j] and
    [r ≤ j], [q^p C ≤ 3j/(jh)² ≤ 1] once [j h² ≥ 3]. The source states
    its three conditions on [C] and says they "hold for large constant
    [C]"; this is that step for the conditions used here.

    The conclusion is that after [Ck] rounds, for all large [k], the
    average regret against [-1] is at least [1/C]; by
    [adam_moment_comparator] no other fixed point of [[-1, 1]] does
    better over whole cycles.

    Written here, following Reddi, Kale and Kumar, *On the Convergence
    of Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, Theorem 2 (p. 4)
    and its proof in Appendix B (pp. 12-14).

    Contents:
    1. The period
    2. Theorem 2

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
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
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Learning Require Import AdamMoment.
From Quince.Learning Require Import AdamMomentCycle.
From Quince.Learning Require Import AdamMomentRegret.

Local Open Scope hierarchy_scope.

(** * 1. The period *)

(** [qʲ (1/q)ʲ = 1]. *)
Local Lemma pow_mul_inv `{lem : ExcludedMiddle} `{ua : Univalence} (q : R) (hq : 0 < q) (j : nat)
  : pow q j * pow (/ q) j = 1.
Proof.
  rewrite <- pow_mult_distrib.
  assert (e : q * / q = 1) by (cfield_paths; exact (Rlt_neq _ hq)).
  rewrite e. exact (pow_1_l j).
Qed.

Lemma adam_period_exists `{lem : ExcludedMiddle} `{ua : Univalence} (b1 q : R)
  (hb1 : 0 ≤ b1) (hbq : b1 < q) (hq1 : q < 1)
  : merely {p : nat & {r : nat & prod (0 < r)%nat
      (prod (pow q p * INR (p + r) ≤ 1)
            (4 < INR r * (1 - pow b1 p) * (1 - b1 / q) * sqrt (1 - q * q)))}}.
Proof.
  assert (hq : 0 < q) by linarith.
  pose proof (Rinv_pos _ hq) as hiq.
  assert (hgam : 0 < 1 - b1 / q).
  { assert (e : 1 - b1 / q = (q - b1) * / q) by (cfield_paths; exact (Rlt_neq _ hq)).
    rewrite e. apply Rmult_lt_0_compat; [linarith | exact hiq]. }
  assert (hqq : 0 < 1 - q * q).
  { assert (q * q ≤ q * 1) by (apply Rmult_le_compat_l; linarith). linarith. }
  pose proof (sqrt_lt_pos _ hqq) as hs.
  set (F := (1 - b1 / q) * sqrt (1 - q * q)).
  assert (hF : 0 < F) by (apply Rmult_lt_0_compat; assumption).
  assert (hE : 0 < (1 - b1) * F) by (apply Rmult_lt_0_compat; [linarith | exact hF]).
  set (h := / q - 1).
  assert (hh : 0 < h).
  { unfold h. assert (e : / q - 1 = (1 - q) * / q) by (cfield_paths; exact (Rlt_neq _ hq)).
    rewrite e. apply Rmult_lt_0_compat; [linarith | exact hiq]. }
  assert (hhh : 0 < h * h) by (apply Rmult_lt_0_compat; exact hh).
  pose proof (archimedes (4 * / ((1 - b1) * F))) as hr0.
  pose proof (archimedes (3 * / (h * h))) as hN.
  strip_truncations. destruct hr0 as [r0 hr0]. destruct hN as [N hN].
  set (r := S r0). set (j := S (N + r)).
  apply tr. exists (j + j)%nat, r.
  pose proof (INR_nonneg r0). pose proof (INR_nonneg N).
  assert (hrI : INR r = 1 + INR r0) by reflexivity.
  assert (hjI : INR j = 1 + (INR N + INR r)) by (unfold j; change (INR (S (N + r))) with (1 + INR (N + r)); rewrite INR_add; reflexivity).
  refine (_ : (0 < r)%nat, (_, _)).
  - (* [q^(2j) (2j + r) ≤ 1] *)
    set (A := pow (/ q) j).
    assert (hA : INR j * h ≤ A).
    { assert (e : / q = 1 + h) by (unfold h; cring_paths).
      unfold A. rewrite e. pose proof (pow_bernoulli h j (Rlt_le_incl _ _ hh)). linarith. }
    assert (hjh : 3 ≤ INR j * (h * h)).
    { assert (e3 : 3 = h * h * (3 * / (h * h)))
        by (cfield_paths; exact (Rlt_neq _ hh)).
      rewrite e3. assert (INR N ≤ INR j) by linarith.
      assert (h * h * (3 * / (h * h)) ≤ h * h * INR N) by (apply Rmult_le_compat_l; linarith).
      assert (h * h * INR N ≤ h * h * INR j) by (apply Rmult_le_compat_l; linarith).
      assert (e' : INR j * (h * h) = h * h * INR j) by cring_paths. linarith. }
    assert (hX : INR (j + j + r) ≤ A * A).
    { rewrite !INR_add.
      assert (h0 : 0 ≤ INR j * h) by (apply Rmult_le_pos; linarith).
      assert (hAA : (INR j * h) * (INR j * h) ≤ A * A).
      { assert ((INR j * h) * (INR j * h) ≤ (INR j * h) * A) by (apply Rmult_le_compat_l; assumption).
        assert ((INR j * h) * A ≤ A * A) by (apply Rmult_le_compat_r; linarith). linarith. }
      assert (e : (INR j * h) * (INR j * h) = INR j * (INR j * (h * h))) by cring_paths.
      assert (INR j * 3 ≤ INR j * (INR j * (h * h))) by (apply Rmult_le_compat_l; linarith).
      linarith. }
    rewrite pow_plus.
    pose proof (pow_mul_inv q hq j) as e1. fold A in e1.
    pose proof (pow_le q j (Rlt_le_incl _ _ hq)) as hqj.
    assert (hqq' : 0 ≤ pow q j * pow q j) by (apply Rmult_le_pos; assumption).
    assert (pow q j * pow q j * INR (j + j + r) ≤ pow q j * pow q j * (A * A))
      by (apply Rmult_le_compat_l; assumption).
    assert (e2 : pow q j * pow q j * (A * A) = (pow q j * A) * (pow q j * A)) by cring_paths.
    rewrite e1 in e2. assert (e3 : (1 : R) * 1 = 1) by cring_paths. linarith.
  - (* [4 < r (1 - β₁^p) F] *)
    assert (hp1 : (1 <= j + j)%nat) by exact _.
    pose proof (pow_le_pow_le_one b1 1 (j + j) hb1 ltac:(linarith) hp1) as hb.
    rewrite pow_1 in hb.
    assert (e : INR r * (1 - pow b1 (j + j)) * (1 - b1 / q) * sqrt (1 - q * q)
                = INR r * ((1 - pow b1 (j + j)) * F)) by (unfold F; cring_paths).
    rewrite e.
    assert (h4 : 4 < INR r * ((1 - b1) * F)).
    { assert (e4 : 4 = (1 - b1) * F * (4 * / ((1 - b1) * F)))
        by (cfield_paths; split; apply Rlt_neq; [linarith | exact hF]).
      rewrite e4. assert (e5 : INR r * ((1 - b1) * F) = (1 - b1) * F * INR r) by cring_paths.
      rewrite e5. apply Rmult_lt_compat_l; [exact hE | linarith]. }
    assert (INR r * ((1 - b1) * F) ≤ INR r * ((1 - pow b1 (j + j)) * F)).
    { apply Rmult_le_compat_l; [linarith|]. apply Rmult_le_compat_r; linarith. }
    linarith.
Qed.

(** * 2. Theorem 2 *)

(** Theorem 2: for [0 ≤ β₁ < √β₂], [β₂ < 1], every step size [α > 0]
    and every start [x₀ ∈ [-1, 1]], there is a period [C] such that on
    every loss sequence with gradient [C] at the rounds [Ck] and [-1]
    at the others, Adam's average regret against [-1] after [Ck] rounds
    is at least [1/C] for all large [k]. *)
Theorem adam_moment_nonconvergence `{lem : ExcludedMiddle} `{ua : Univalence}
  (b1 b2 alpha x0 : R) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb2' : b2 < 1) (hb : b1 < sqrt b2)
  (ha : 0 < alpha) (hx0 : -1 ≤ x0) (hx1 : x0 ≤ 1)
  : merely {C : nat & prod (0 < C)%nat
      (forall g : nat -> R,
        (forall k, g (C * k)%nat = INR C) ->
        (forall k i, (0 < i)%nat -> (i < C)%nat -> g (C * k + i)%nat = -1) ->
        merely {K : nat & forall k, (K <= k)%nat ->
          / INR C ≤ sum_range (fun t => g t * adam_iter b1 b2 alpha x0 g t - g t * (-1)) (C * k)
                    / INR (C * k)})}.
Proof.
  set (q := sqrt b2).
  assert (eb : b2 = q * q) by (unfold q; exact (sqrt_sqrt b2 hb2)^).
  assert (hq1 : q < 1).
  { destruct (Rle_lt_dec 1 q) as [h | h]; [|exact h].
    assert (q * 1 ≤ q * q) by (apply Rmult_le_compat_l; linarith). linarith. }
  pose proof (adam_period_exists b1 q hb1 hb hq1) as hP.
  strip_truncations. destruct hP as [p [r [hr [H1 H2]]]].
  apply tr. exists (p + r)%nat. split; [exact _|].
  intros g hgC hg1. rewrite eb.
  pose proof (adam_cycle_reaches_one b1 q alpha x0 g p r hb1 hb hq1 ha hx0 hx1 hgC hg1 hr H1 H2)
    as hK.
  strip_truncations. destruct hK as [K [hK hxK]].
  apply tr. exists ((p + r) * K + (p + r) * K)%nat. intros k hk.
  exact (adam_moment_average_regret b1 q alpha x0 g p r hb1 hb hq1 ha hx0 hx1 hgC hg1 hr H1 H2
           K hK hxK k hk).
Qed.
