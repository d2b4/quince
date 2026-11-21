(** Adam with [β₁ = 0] in one dimension on [[-1, 1]] ([adam0]), and the
    bounds on one step that Reddi, Kale and Kumar's counterexample
    uses: for [β₂ = 1/(1 + C²)] and [C > 2], [β₂ C² = 1 - β₂] and
    [β₂ < 1/4]; a step down against the gradient [C] from a second
    moment [v ≥ (1 - β₂) C²] is at most [α/√((N + 1)(1 - β₂))] at round
    [N] ([adam_step_down_le]), which is below [1] when [α < √(1 - β₂)]
    ([adam_step_down_lt_one]); and [1/√A + 1/√B ≥ 1/√K] when
    [A + B ≤ 8K] ([inv_sqrt_sum]), which compares two steps up with one
    step down.

    [adam0] is Algorithm 1 with [β₁ = 0] in one dimension, without the
    debiasing step (the source's footnote 1): the moment is [m_t = g_t],
    the second moment [v_t = β₂ v_{t-1} + (1 - β₂) g_t²] from [v_0 = 0],
    and the projection [Π_{F, √V_t}] is in one dimension the projection
    onto [F], here [clamp (-1) 1] of [Reals/Clamp]. Rounds are counted
    from [0], so round [t] has the step [α/√(t + 1)]; the start is
    [x = 1], where the source translates coordinates to put it there.
    [inv_sqrt_sum] is not in the source, whose (6) compares the steps
    term by term; see [Learning/AdamCycle].

    Original, following Reddi, Kale and Kumar, *On the Convergence of
    Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, Algorithm 1 and
    (1) (pp. 2-3), and the proof of Theorem 1 in Appendix A
    (pp. 10-11).

    Contents:
    1. Adam with [β₁ = 0] on [[-1, 1]]
    2. Inverse square roots
    3. One step
    4. Examples

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.

Local Open Scope hierarchy_scope.

(** * 1. Adam with [β₁ = 0] on [[-1, 1]] *)

(** Adam with [β₁ = 0] in one dimension on [[-1, 1]], from [x = 1] and
    [v = 0]: round [t] (counted from 0) uses the gradient [g t] and the
    step [α/√(t+1)]. The state after [t] rounds is [(x_t, v_t)]. *)
Fixpoint adam0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (beta2 alpha : R) (g : nat -> R) (t : nat) : R * R
  := match t with
     | 0%nat => (1, 0)
     | S t => let s := adam0 beta2 alpha g t in
              let v := beta2 * snd s + (1 - beta2) * (g t * g t) in
              (clamp (-1) 1 (fst s - alpha / sqrt (INR (S t)) * g t / sqrt v), v)
     end.

(** * 2. Inverse square roots *)

Lemma inv_sqrt_sum `{lem : ExcludedMiddle} `{ua : Univalence} (A B K : R)
  (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (h : A + B ≤ 8 * K)
  : / sqrt K ≤ / sqrt A + / sqrt B.
Proof.
  pose proof (sqrt_lt_pos _ hA) as ha0. pose proof (sqrt_lt_pos _ hB) as hb0.
  pose proof (sqrt_lt_pos _ hK) as hk0.
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hA)) as haa.
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hB)) as hbb.
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ hK)) as hkk.
  set (a := sqrt A) in *. set (s := sqrt B) in *. set (k := sqrt K) in *.
  pose proof (Rle_0_sqr (a - s)) as hd.
  assert (hsq : (a + s) * (a + s) ≤ (4 * k) * (4 * k)) by linarith.
  assert (h4 : a + s ≤ 4 * k).
  { pose proof (sqrt_le_mono _ _ (Rle_0_sqr _) hsq) as e.
    rewrite (sqrt_square (a + s)) in e by linarith.
    rewrite (sqrt_square (4 * k)) in e by linarith. exact e. }
  assert (hm : (a + s) * (a + s) ≤ (a + s) * (4 * k))
    by (apply Rmult_le_compat_l; linarith).
  assert (hkey : a * s ≤ k * s + k * a) by linarith.
  assert (e : / a + / s - / k = (k * s + k * a - a * s) * / (a * s * k)).
  { cfield_paths. repeat split; apply Rlt_neq; assumption. }
  assert (hp : 0 ≤ (k * s + k * a - a * s) * / (a * s * k)).
  { apply Rmult_le_pos; [linarith | apply Rlt_le_incl, Rinv_pos].
    repeat apply Rmult_lt_0_compat; assumption. }
  linarith.
Qed.

(** * 3. One step *)

Section AdamStep.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (C : R).

  (** The iterates and the second moments at [β₂ = 1/(1 + C²)]. *)
  Definition adam_x (alpha : R) (g : nat -> R) (t : nat) : R
    := fst (adam0 (/ (1 + C * C)) alpha g t).
  Definition adam_v (alpha : R) (g : nat -> R) (t : nat) : R
    := snd (adam0 (/ (1 + C * C)) alpha g t).

  Local Notation b := (/ (1 + C * C)).

  Lemma adam_denom_pos : 0 < 1 + C * C.
  Proof. pose proof (Rle_0_sqr C); pose proof Rlt_0_1; linarith. Qed.

  Lemma adam_beta_pos : 0 < b.
  Proof. exact (Rinv_pos _ adam_denom_pos). Qed.

  (** [β₂ C² = 1 - β₂], so [β₂ C² + (1 - β₂) = 2(1 - β₂)]. *)
  Lemma adam_beta_C : b * (C * C) = 1 - b.
  Proof. cfield_paths. exact (Rlt_neq _ adam_denom_pos). Qed.

  (** [C > 2] gives [β₂ < 1/4]. *)
  Lemma adam_beta_quarter (hC : 2 < C) : 4 * b < 1.
  Proof.
    pose proof adam_beta_C. pose proof adam_beta_pos.
    assert (h4 : 0 < (C - 2) * (C + 2)) by (apply Rmult_lt_0_compat; linarith).
    assert (h3 : 0 < b * (C * C - 3)) by (apply Rmult_lt_0_compat; linarith).
    linarith.
  Qed.

  (** The step down at round [3c], from [1], is less than [1] and at most
      [α/√((N + 1)(1 - β₂))]. *)
  Lemma adam_step_down_le (alpha : R) (hC : 2 < C) (ha : 0 < alpha) (N v : R) (hN : 0 ≤ N) (hv : (1 - b) * (C * C) ≤ v)
    : alpha / sqrt (1 + N) * C / sqrt v ≤ alpha / sqrt ((1 + N) * (1 - b)).
  Proof.
    pose proof (adam_beta_quarter hC) as hb4. pose proof adam_beta_pos as hb0.
    assert (hq0 : 0 < 1 - b) by linarith.
    assert (hN1 : 0 < 1 + N) by (pose proof Rlt_0_1; linarith).
    assert (hC0 : 0 < C) by linarith.
    assert (hqC : sqrt (1 - b) * C ≤ sqrt v).
    { refine (Rle_rewrite_l (x := sqrt ((1 - b) * (C * C))) _ _).
      { rewrite (sqrt_mult_nonneg _ _ (Rlt_le_incl _ _ hq0) (Rle_0_sqr C)).
        rewrite (sqrt_square C) by linarith. reflexivity. }
      apply sqrt_le_mono; [|exact hv].
      apply Rlt_le_incl, Rmult_lt_0_compat; [exact hq0 | apply Rmult_lt_0_compat; linarith]. }
    rewrite (sqrt_mult _ _ hN1 hq0).
    pose proof (sqrt_lt_pos _ hN1) as hr. pose proof (sqrt_lt_pos _ hq0) as hq.
    set (r := sqrt (1 + N)) in *. set (q := sqrt (1 - b)) in *.
    assert (hqC0 : 0 < q * C) by (apply Rmult_lt_0_compat; assumption).
    pose proof (Rinv_le_contravar _ _ hqC0 hqC) as hi.
    assert (hc : 0 ≤ alpha / r * C).
    { apply Rlt_le_incl; repeat apply Rmult_lt_0_compat; try apply Rinv_pos; assumption. }
    pose proof (Rmult_le_compat_l _ _ _ hc hi) as hm.
    refine (Rle_trans _ _ _ hm (Rle_rewrite_l (x := alpha / (r * q)) _ (Rle_refl _))).
    cfield_paths. repeat split; apply Rlt_neq; assumption.
  Qed.

  (** That bound is below [1], since [α < √(1 - β₂)]. *)
  Lemma adam_step_down_lt_one (alpha : R) (hC : 2 < C) (ha' : alpha < sqrt (1 - b))
    (N : R) (hN : 0 ≤ N)
    : alpha / sqrt ((1 + N) * (1 - b)) < 1.
  Proof.
    pose proof (adam_beta_quarter hC) as hb4. pose proof adam_beta_pos as hb0.
    assert (hq0 : 0 < 1 - b) by linarith.
    assert (hle : sqrt (1 - b) ≤ sqrt ((1 + N) * (1 - b))).
    { apply sqrt_le_mono; [linarith|].
      assert (0 ≤ N * (1 - b)) by (apply Rmult_le_pos; linarith). linarith. }
    assert (hK : 0 < (1 + N) * (1 - b))
      by (apply Rmult_lt_0_compat; [pose proof Rlt_0_1|]; linarith).
    pose proof (sqrt_lt_pos _ hK) as hs.
    set (s := sqrt ((1 + N) * (1 - b))) in *.
    assert (e : alpha / s = 1 - (s - alpha) * / s)
      by (cfield_paths; exact (Rlt_neq _ hs)).
    assert (0 < (s - alpha) * / s)
      by (apply Rmult_lt_0_compat; [linarith | exact (Rinv_pos _ hs)]).
    linarith.
  Qed.

  (** A step up, against the gradient [-1]. *)
  Lemma adam_step_up (alpha x M v : R) (hM : 0 < M) (hv : 0 < v)
    : x - alpha / sqrt M * (-1) / sqrt v = x + alpha / sqrt (M * v).
  Proof.
    rewrite (sqrt_mult _ _ hM hv).
    pose proof (sqrt_lt_pos _ hM). pose proof (sqrt_lt_pos _ hv).
    cfield_paths. split; apply Rlt_neq; assumption.
  Qed.

End AdamStep.

(** * 4. Examples *)

(** The first state, and the first second moment [(1 - β₂) g_0²]. *)
Example adam0_zero `{lem : ExcludedMiddle} `{ua : Univalence} (beta2 alpha : R) (g : nat -> R)
  : adam0 beta2 alpha g 0 = (1, 0) := idpath.

Example adam0_one_v `{lem : ExcludedMiddle} `{ua : Univalence} (beta2 alpha : R) (g : nat -> R)
  : snd (adam0 beta2 alpha g 1) = (1 - beta2) * (g 0%nat * g 0%nat).
Proof. change (beta2 * 0 + (1 - beta2) * (g 0%nat * g 0%nat) = (1 - beta2) * (g 0%nat * g 0%nat)).
  cring_paths. Qed.

Example adam_x_zero `{lem : ExcludedMiddle} `{ua : Univalence} (C alpha : R) (g : nat -> R)
  : adam_x C alpha g 0 = 1 := idpath.

Example adam_v_zero `{lem : ExcludedMiddle} `{ua : Univalence} (C alpha : R) (g : nat -> R)
  : adam_v C alpha g 0 = 0 := idpath.
