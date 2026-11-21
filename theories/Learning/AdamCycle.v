(** The induction of Reddi, Kale and Kumar's counterexample: Adam with
    [β₁ = 0], [β₂ = 1/(1 + C²)] and steps [α/√t], [α < √(1 - β₂)], on
    [[-1, 1]] against gradients [C, -1, -1] repeated, [C > 2], from
    [x = 1], is back at [1] every third round, and the two iterates
    between are positive ([adam_cycle]); the second moment stays in
    [[0, C²]] at the start of each cycle ([adam_cycle_inv]).

    The gradients are any sequence [g] with the source's pattern
    ([hg]), rounds counted from [0], so round [3c] has the gradient [C].
    Each cycle's step down, [αC/√((3c + 1) v_{3c+1})], is at most
    [α/√((3c + 1)(1 - β₂))] and below [1]; its two steps up together
    reach it, so [x̂_{3c+3} ≥ 1]. The source shows the last through
    [v ≤ C²] and [1/√(3t + 3) ≥ 1/√(2(3t + 1))] ((6), p. 11), which
    fails at [t = 0]: with [v ≤ C²] alone the first cycle's steps up
    reach only about [0.91] of the bound on its step down. Here the
    steps are compared through [inv_sqrt_sum] of [Learning/AdamStep],
    whose hypothesis [A + B ≤ 8K] holds after the first cycle from
    [v ≤ C²] and in the first from [v_0 = 0] and [β₂ < 1/4]. The case
    [x̂_{3t+3} ≥ 1] or [< 1] of the source is not needed:
    [x_{3c+2} ≥ min(x̂_{3c+2}, 1)]. The appendix assumes [C ≥ 2]
    (p. 10); [C > 2] is the body's hypothesis (p. 4).

    Original, following Reddi, Kale and Kumar, *On the Convergence of
    Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, section 3 (p. 4)
    and the proof of Theorem 1 in Appendix A (pp. 10-11).

    Contents:
    1. One cycle
    2. The induction

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Learning Require Import AdamStep.

Local Open Scope hierarchy_scope.

Section AdamCycle.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (C alpha : R) (hC : 2 < C) (ha : 0 < alpha)
    (ha' : alpha < sqrt (1 - / (1 + C * C))) (g : nat -> R)
    (hg : forall c, prod (g (3 * c)%nat = C)
                         (prod (g (S (3 * c)) = -1) (g (S (S (3 * c))) = -1))).

  Local Notation b := (/ (1 + C * C)).
  Local Notation adam_x := (adam_x C alpha g).
  Local Notation adam_v := (adam_v C alpha g).

  (** * 1. One cycle *)

  (** Rounds [3c], [3c + 1] and [3c + 2], from [x_{3c} = 1] and
      [0 ≤ v_{3c} ≤ C²]. In the first cycle, where [v_0 = 0], the two
      steps up are bounded through [v_0] itself; in the later ones,
      through [v ≤ C²] as in the source's (6). *)
  Local Lemma adam_cycle_step (c : nat) (hx : adam_x (3 * c) = 1)
    (hw0 : 0 ≤ adam_v (3 * c)) (hwC : adam_v (3 * c) ≤ C * C)
    (hcase : (1 ≤ INR (3 * c)) + ((INR (3 * c) = 0) * (adam_v (3 * c) = 0)))
    : prod (0 < adam_x (S (3 * c)))
        (prod (0 < adam_x (S (S (3 * c))))
           (prod (adam_x (S (S (S (3 * c)))) = 1)
              (prod (0 ≤ adam_v (S (S (S (3 * c)))))
                 (adam_v (S (S (S (3 * c)))) ≤ C * C)))).
  Proof.
    destruct (hg c) as [g0 [g1 g2]].
    pose proof (adam_beta_quarter C hC) as hb4. pose proof (adam_beta_pos C) as hb0.
    pose proof (adam_beta_C C) as hbC.
    assert (hq0 : 0 < 1 - b) by linarith.
    assert (hC4 : 4 < C * C).
    { assert (0 < (C - 2) * (C + 2)) by (apply Rmult_lt_0_compat; linarith). linarith. }
    assert (hN0 : 0 ≤ INR (3 * c)).
    { destruct hcase as [h|[h _]]; [pose proof Rlt_0_1; linarith | rewrite h; apply Rle_refl]. }
    set (N := INR (3 * c)) in *. set (w := adam_v (3 * c)) in *.
    (* The second moments of the cycle. *)
    assert (ev1 : adam_v (3 * c).+1 = b * w + (1 - b) * (C * C)).
    { change (b * w + (1 - b) * (g (3 * c) * g (3 * c)) = b * w + (1 - b) * (C * C)).
      rewrite g0. reflexivity. }
    set (v1 := b * w + (1 - b) * (C * C)) in *.
    assert (ev2 : adam_v (3 * c).+2 = b * v1 + (1 - b)).
    { change (b * adam_v (3 * c).+1 + (1 - b) * (g (3 * c).+1 * g (3 * c).+1)
              = b * v1 + (1 - b)).
      rewrite ev1, g1. cring_paths. }
    set (v2 := b * v1 + (1 - b)) in *.
    assert (ev3 : adam_v (3 * c).+3 = b * v2 + (1 - b)).
    { change (b * adam_v (3 * c).+2 + (1 - b) * (g (3 * c).+2 * g (3 * c).+2)
              = b * v2 + (1 - b)).
      rewrite ev2, g2. cring_paths. }
    set (v3 := b * v2 + (1 - b)) in *.
    assert (hbw : 0 ≤ b * w) by (apply Rmult_le_pos; linarith).
    assert (hbwC : b * w ≤ b * (C * C)) by (apply Rmult_le_compat_l; linarith).
    assert (hv1lo : (1 - b) * (C * C) ≤ v1) by (unfold v1; linarith).
    assert (hv1hi : v1 ≤ C * C) by (unfold v1; linarith).
    assert (hv1 : 0 < v1).
    { assert (0 < (1 - b) * (C * C)) by (apply Rmult_lt_0_compat; linarith). linarith. }
    assert (hbv1 : b * v1 ≤ b * (C * C)) by (apply Rmult_le_compat_l; linarith).
    assert (hbv10 : 0 ≤ b * v1) by (apply Rmult_le_pos; linarith).
    assert (hv2hi : v2 ≤ 2 * (1 - b)) by (unfold v2; linarith).
    assert (hv2 : 0 < v2) by (unfold v2; linarith).
    assert (hbv2 : b * v2 ≤ b * (C * C)) by (apply Rmult_le_compat_l; linarith).
    assert (hbv20 : 0 ≤ b * v2) by (apply Rmult_le_pos; linarith).
    assert (hv3hi : v3 ≤ 2 * (1 - b)) by (unfold v3; linarith).
    assert (hv3 : 0 < v3) by (unfold v3; linarith).
    (* [A + B ≤ 8K] for [inv_sqrt_sum]: after the first cycle from
       [v ≤ C²]; in the first, from [v_0 = 0] and [β₂ < 1/4]. *)
    assert (hAB : (1 + (1 + N)) * v2 + (1 + (1 + (1 + N))) * v3
                  ≤ 8 * ((1 + N) * (1 - b))).
    { destruct hcase as [hN1 | [hN hw]].
      - assert (N * v2 ≤ N * (2 * (1 - b))) by (apply Rmult_le_compat_l; linarith).
        assert (N * v3 ≤ N * (2 * (1 - b))) by (apply Rmult_le_compat_l; linarith).
        assert (0 ≤ (1 - b) * (N - 1)) by (apply Rmult_le_pos; linarith).
        clearbody v1 v2 v3. clear - hv2hi hv3hi hq0 hN1 X X0 X1. linarith.
      - rewrite hN.
        assert (e1 : v1 = (1 - b) * (C * C)) by (unfold v1; rewrite hw; cring_paths).
        assert (e2 : v2 = (1 - b) * (2 - b)).
        { unfold v2. rewrite e1.
          assert (b * ((1 - b) * (C * C)) = (1 - b) * (b * (C * C))) as -> by cring_paths.
          rewrite hbC. cring_paths. }
        assert (e3 : v3 = b * ((1 - b) * (2 - b)) + (1 - b))
          by (unfold v3; rewrite e2; reflexivity).
        rewrite e2, e3.
        assert (0 ≤ (1 - b) * (1 - 4 * b + 3 * (b * b))).
        { apply Rmult_le_pos; [linarith | pose proof (Rle_0_sqr b); linarith]. }
        clearbody v1 v2 v3. clear - X hb0. linarith. }
    assert (hN1 : 0 < 1 + N) by (pose proof Rlt_0_1; linarith).
    assert (hN2 : 0 < 1 + (1 + N)) by (pose proof Rlt_0_1; linarith).
    assert (hN3 : 0 < 1 + (1 + (1 + N))) by (pose proof Rlt_0_1; linarith).
    pose proof (adam_step_down_le C alpha hC ha N v1 hN0 hv1lo) as hD.
    pose proof (adam_step_down_lt_one C alpha hC ha' N hN0) as hD1.
    assert (hA : 0 < (1 + (1 + N)) * v2) by (apply Rmult_lt_0_compat; assumption).
    assert (hB : 0 < (1 + (1 + (1 + N))) * v3) by (apply Rmult_lt_0_compat; assumption).
    assert (hK : 0 < (1 + N) * (1 - b)) by (apply Rmult_lt_0_compat; assumption).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha)
                  (inv_sqrt_sum _ _ _ hA hB hK hAB)) as hcov.
    (* The three updates. *)
    assert (ex1 : adam_x (3 * c).+1 = clamp (-1) 1 (1 - alpha / sqrt (1 + N) * C / sqrt v1)).
    { change (clamp (-1) 1 (adam_x (3 * c) - alpha / sqrt (1 + N) * g (3 * c)
                             / sqrt (adam_v (3 * c).+1))
              = clamp (-1) 1 (1 - alpha / sqrt (1 + N) * C / sqrt v1)).
      rewrite hx, g0, ev1. reflexivity. }
    assert (hD0 : 0 < alpha / sqrt (1 + N) * C / sqrt v1).
    { repeat apply Rmult_lt_0_compat; try apply Rinv_pos; try apply sqrt_lt_pos; linarith. }
    assert (ex2 : adam_x (3 * c).+2
                  = clamp (-1) 1 (adam_x (3 * c).+1 + alpha / sqrt ((1 + (1 + N)) * v2))).
    { change (clamp (-1) 1 (adam_x (3 * c).+1 - alpha / sqrt (1 + (1 + N)) * g (3 * c).+1
                             / sqrt (adam_v (3 * c).+2))
              = clamp (-1) 1 (adam_x (3 * c).+1 + alpha / sqrt ((1 + (1 + N)) * v2))).
      rewrite g1, ev2, (adam_step_up alpha _ _ _ hN2 hv2). reflexivity. }
    assert (ex3 : adam_x (3 * c).+3
                  = clamp (-1) 1 (adam_x (3 * c).+2
                                  + alpha / sqrt ((1 + (1 + (1 + N))) * v3))).
    { change (clamp (-1) 1 (adam_x (3 * c).+2 - alpha / sqrt (1 + (1 + (1 + N)))
                             * g (3 * c).+2 / sqrt (adam_v (3 * c).+3))
              = clamp (-1) 1 (adam_x (3 * c).+2
                              + alpha / sqrt ((1 + (1 + (1 + N))) * v3))).
      rewrite g2, ev3, (adam_step_up alpha _ _ _ hN3 hv3). reflexivity. }
    assert (hU1 : 0 < alpha / sqrt ((1 + (1 + N)) * v2))
      by (apply Rmult_lt_0_compat; [exact ha | apply inv_sqrt_pos, hA]).
    assert (hU2 : 0 < alpha / sqrt ((1 + (1 + (1 + N))) * v3))
      by (apply Rmult_lt_0_compat; [exact ha | apply inv_sqrt_pos, hB]).
    assert (hcov' : alpha / sqrt ((1 + N) * (1 - b))
                    ≤ alpha / sqrt ((1 + (1 + N)) * v2)
                      + alpha / sqrt ((1 + (1 + (1 + N))) * v3)).
    { refine (Rle_rewrite_r _ hcov). cring_paths. }
    set (D := alpha / sqrt (1 + N) * C / sqrt v1) in *.
    set (Dk := alpha / sqrt ((1 + N) * (1 - b))) in *.
    set (U1 := alpha / sqrt ((1 + (1 + N)) * v2)) in *.
    set (U2 := alpha / sqrt ((1 + (1 + (1 + N))) * v3)) in *.
    clearbody D Dk U1 U2.
    assert (hx1 : adam_x (3 * c).+1 = 1 - D) by (rewrite ex1; apply clamp_id; linarith).
    assert (hy : 0 < 1 - D + U1) by linarith.
    assert (hx2 : 0 < adam_x (3 * c).+2).
    { rewrite ex2, hx1. unfold clamp. refine (Rlt_le_trans _ _ _ _ (Rmax_r _ _)).
      apply Rmin_glb_lt; [exact Rlt_0_1 | exact hy]. }
    assert (hx2lo : 1 - U2 ≤ adam_x (3 * c).+2).
    { rewrite ex2, hx1. unfold clamp. refine (Rle_trans _ _ _ _ (Rmax_r _ _)).
      apply Rmin_glb; linarith. }
    refine (_, (hx2, (_, (_, _)))).
    - rewrite hx1. linarith.
    - rewrite ex3. apply clamp_above; [pose proof Rlt_0_1; linarith | linarith].
    - rewrite ev3. linarith.
    - rewrite ev3. linarith.
  Qed.

  (** * 2. The induction *)

  (** [3(c + 1) = 3c + 3]. *)
  Lemma three_mul_succ (n : nat) : (3 * S n = S (S (S (3 * n))))%nat.
  Proof. rewrite nat_mul_succ_r. exact (nat_add_comm _ 3). Qed.

  (** The first cycle starts from [v_0 = 0]; every later one at a round
      [3c ≥ 3]. *)
  Local Lemma cycle_case (c : nat)
    : (1 ≤ INR (3 * c)) + ((INR (3 * c) = 0) * (adam_v (3 * c) = 0)).
  Proof.
    destruct c as [|c].
    - right. exact (idpath, idpath).
    - left. rewrite three_mul_succ. pose proof (INR_nonneg (3 * c)).
      change (1 ≤ 1 + (1 + (1 + INR (3 * c)))). pose proof Rlt_0_1. linarith.
  Qed.

  (** The induction, with the invariant [0 ≤ v_{3c} ≤ C²]. *)
  Local Lemma adam_cycle_inv (c : nat)
    : prod (adam_x (3 * c) = 1)
        (prod (0 ≤ adam_v (3 * c)) (adam_v (3 * c) ≤ C * C)).
  Proof.
    induction c as [|c IH].
    - exact (idpath, (Rle_refl _, Rle_0_sqr C)).
    - destruct IH as [hx [hw0 hwC]].
      destruct (adam_cycle_step c hx hw0 hwC (cycle_case c)) as [_ [_ [h1 [h2 h3]]]].
      rewrite three_mul_succ. exact (h1, (h2, h3)).
  Qed.

  (** The induction of Reddi, Kale and Kumar's proof (Appendix A): every
      third iterate is [1], and the two between are positive. *)
  Lemma adam_cycle (c : nat)
    : prod (adam_x (3 * c) = 1)
        (prod (0 < adam_x (S (3 * c))) (0 < adam_x (S (S (3 * c))))).
  Proof.
    destruct (adam_cycle_inv c) as [hx [hw0 hwC]].
    destruct (adam_cycle_step c hx hw0 hwC (cycle_case c)) as [h1 [h2 _]].
    exact (hx, (h1, h2)).
  Qed.

End AdamCycle.
