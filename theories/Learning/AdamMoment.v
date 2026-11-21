(** Adam in one dimension on [[-1, 1]] with both moving averages
    ([adam_iter]), its iterates in [[-1, 1]], and a lower bound for a
    walk of clamped steps that turn once from down to up
    ([clamp_walk_min]).

    [adam_m1] and [adam_m2] are Algorithm 1's moving averages
    [m_t = β₁ m_{t-1} + (1 - β₁) g_t] and [v_t = β₂ v_{t-1} + (1 - β₂) g_t²]
    from [m_0 = v_0 = 0], with constant [β₁] and [β₂] as in Theorem 2,
    and without the debiasing step (the source's footnote 1); in one
    dimension the projection [Π_{F, √V_t}] is the projection onto [F],
    here [clamp (-1) 1] of [Reals/Clamp]. Rounds are counted from [0]:
    round [t] uses the gradient [g t], the moments [m_{t+1}] and
    [v_{t+1}] and the step size [α/√(t+1)], and moves [x_t] by
    [adam_step t] before clamping. At [β₁ = 0] and [x_0 = 1] the iterates
    and second moments are [Learning/AdamStep]'s [adam0]
    ([adam_iter_beta1_zero]). [clamp_walk_min] is the source's Lemma 6
    on [[-1, 1]], with its hypothesis on the signs of the steps read as
    "a step down comes only after steps down".

    Written here, following Reddi, Kale and Kumar, *On the Convergence
    of Adam and Beyond*, ICLR 2018, arXiv 1904.09237v1, Algorithm 1 and
    (1) (pp. 2-3), and Lemma 6 of Appendix G (p. 23).

    Contents:
    1. Adam with both moments
    2. A walk of clamped steps
    3. Examples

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
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Learning Require Import AdamStep.

Local Open Scope hierarchy_scope.

(** * 1. Adam with both moments *)

Section AdamMoment.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  (** The first moment [m_t], from [m_0 = 0]. *)
  Fixpoint adam_m1 (beta1 : R) (g : nat -> R) (t : nat) : R
    := match t with
       | 0%nat => 0
       | S t => beta1 * adam_m1 beta1 g t + (1 - beta1) * g t
       end.

  (** The second moment [v_t], from [v_0 = 0]. *)
  Fixpoint adam_m2 (beta2 : R) (g : nat -> R) (t : nat) : R
    := match t with
       | 0%nat => 0
       | S t => beta2 * adam_m2 beta2 g t + (1 - beta2) * (g t * g t)
       end.

  (** The move of round [t], [-(α/√(t+1)) m_{t+1}/√v_{t+1}]. *)
  Definition adam_step (beta1 beta2 alpha : R) (g : nat -> R) (t : nat) : R
    := - (alpha / sqrt (INR (S t)) * adam_m1 beta1 g (S t) / sqrt (adam_m2 beta2 g (S t))).

  (** The iterates [x_t], from [x_0]. *)
  Fixpoint adam_iter (beta1 beta2 alpha x0 : R) (g : nat -> R) (t : nat) : R
    := match t with
       | 0%nat => x0
       | S t => clamp (-1) 1 (adam_iter beta1 beta2 alpha x0 g t + adam_step beta1 beta2 alpha g t)
       end.

  Context (beta1 beta2 alpha x0 : R) (g : nat -> R).

  Local Notation x := (adam_iter beta1 beta2 alpha x0 g).

  Lemma adam_iter_le_one (hx0 : x0 ≤ 1) (t : nat) : x t ≤ 1.
  Proof.
    destruct t as [|t]; [exact hx0|].
    apply clamp_hi. pose proof Rlt_0_1. linarith.
  Qed.

  Lemma adam_iter_ge_neg_one (hx0 : -1 ≤ x0) (t : nat) : -1 ≤ x t.
  Proof. destruct t as [|t]; [exact hx0 | apply clamp_lo]. Qed.

  Lemma adam_m2_nonneg (hb0 : 0 ≤ beta2) (hb1 : beta2 ≤ 1) (t : nat) : 0 ≤ adam_m2 beta2 g t.
  Proof.
    induction t as [|t IH]; [exact (Rle_refl _)|].
    change (0 ≤ beta2 * adam_m2 beta2 g t + (1 - beta2) * (g t * g t)).
    assert (0 ≤ beta2 * adam_m2 beta2 g t) by (apply Rmult_le_pos; assumption).
    assert (0 ≤ (1 - beta2) * (g t * g t)) by (apply Rmult_le_pos; [linarith | apply Rle_0_sqr]).
    linarith.
  Qed.

End AdamMoment.

(** At [β₁ = 0] and [x_0 = 1], [adam0]'s states. *)
Lemma adam_iter_beta1_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (beta2 alpha : R) (g : nat -> R) (t : nat)
  : (adam_iter 0 beta2 alpha 1 g t = fst (adam0 beta2 alpha g t))
    * (adam_m2 beta2 g t = snd (adam0 beta2 alpha g t)).
Proof.
  induction t as [|t [IHx IHv]]; [exact (idpath, idpath)|].
  assert (ev : adam_m2 beta2 g (S t) = snd (adam0 beta2 alpha g (S t))).
  { change (beta2 * adam_m2 beta2 g t + (1 - beta2) * (g t * g t)
            = beta2 * snd (adam0 beta2 alpha g t) + (1 - beta2) * (g t * g t)).
    rewrite IHv. reflexivity. }
  refine (_, ev).
  change (clamp (-1) 1 (adam_iter 0 beta2 alpha 1 g t + adam_step 0 beta2 alpha g t)
          = clamp (-1) 1 (fst (adam0 beta2 alpha g t)
              - alpha / sqrt (INR (S t)) * g t / sqrt (snd (adam0 beta2 alpha g (S t))))).
  unfold adam_step. rewrite IHx, ev.
  change (adam_m1 0 g (S t)) with (0 * adam_m1 0 g t + (1 - 0) * g t).
  apply ap. cring_paths.
Qed.

(** * 2. A walk of clamped steps *)

(** Clamping to [[-1, 1]] never goes below [min(1, y)]. *)
Lemma clamp_ge_min `{lem : ExcludedMiddle} `{ua : Univalence} (y : R)
  : Rmin 1 y ≤ clamp (-1) 1 y.
Proof. exact (Rmax_r _ _). Qed.

Section ClampWalk.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (y e : nat -> R) (N : nat)
    (hy : forall j, (j < N)%nat -> y (S j) = clamp (-1) 1 (y j + e j))
    (hy0 : y 0%nat ≤ 1)
    (he : forall j, (S j < N)%nat -> e (S j) < 0 -> e j < 0).

  (** Before a step down, every step was down. *)
  Local Lemma clamp_walk_down (n : nat) (hn : (n < N)%nat) (hd : e n < 0)
    : sum_range e n ≤ 0.
  Proof.
    induction n as [|n IH]; [exact (Rle_refl _)|].
    rewrite sum_range_succ.
    pose proof (he n hn hd) as hd'.
    pose proof (IH (leq_succ_l hn) hd'). linarith.
  Qed.

  (** Lemma 6: the walk ends at least at [min(1, y_0 + Σ e)]. *)
  Lemma clamp_walk_min : Rmin 1 (y 0%nat + sum_range e N) ≤ y N.
  Proof.
    assert (h : forall n, (n <= N)%nat -> Rmin 1 (y 0%nat + sum_range e n) ≤ y n).
    2: exact (h N (leq_refl N)).
    intros n; induction n as [|n IH]; intros hn.
    - pose proof (Rmin_r 1 (y 0%nat + 0)). change (sum_range e 0) with 0. linarith.
    - rewrite (hy n hn), sum_range_succ.
      pose proof (IH (leq_succ_l hn)) as hIH.
      set (a := y 0%nat + sum_range e n) in *.
      refine (Rle_trans _ _ _ _ (clamp_ge_min _)).
      refine (Rle_trans _ (Rmin 1 (Rmin 1 a + e n)) _ _ _).
      2: { apply Rmin_mono; [exact (Rle_refl _) | linarith]. }
      destruct (Rle_lt_dec 0 (e n)) as [hpos | hneg].
      + apply Rmin_glb; [exact (Rmin_l _ _)|].
        apply (Rmin_case (fun z => Rmin 1 (y 0%nat + (sum_range e n + e n)) ≤ z + e n)).
        * pose proof (Rmin_l 1 (y 0%nat + (sum_range e n + e n))). linarith.
        * pose proof (Rmin_r 1 (y 0%nat + (sum_range e n + e n))). unfold a. linarith.
      + pose proof (clamp_walk_down n hn hneg).
        rewrite (Rmin_right 1 a) by (unfold a; linarith).
        unfold a. apply Rmin_mono; [exact (Rle_refl _) | linarith].
  Qed.

End ClampWalk.

(** * 3. Examples *)

(** The first moments after one round, [(1 - β₁) g_0] and
    [(1 - β₂) g_0²]. *)
Example adam_m1_one `{lem : ExcludedMiddle} `{ua : Univalence} (beta1 : R) (g : nat -> R)
  : adam_m1 beta1 g 1 = (1 - beta1) * g 0%nat.
Proof. change (beta1 * 0 + (1 - beta1) * g 0%nat = (1 - beta1) * g 0%nat). cring_paths. Qed.

Example adam_m2_one `{lem : ExcludedMiddle} `{ua : Univalence} (beta2 : R) (g : nat -> R)
  : adam_m2 beta2 g 1 = (1 - beta2) * (g 0%nat * g 0%nat).
Proof.
  change (beta2 * 0 + (1 - beta2) * (g 0%nat * g 0%nat) = (1 - beta2) * (g 0%nat * g 0%nat)).
  cring_paths.
Qed.

(** Against the gradient [0] Adam does not move. *)
Example adam_step_zero `{lem : ExcludedMiddle} `{ua : Univalence} (beta1 beta2 alpha : R) (t : nat)
  : adam_step beta1 beta2 alpha (fun _ => 0) t = 0.
Proof.
  unfold adam_step.
  assert (e : forall n, adam_m1 beta1 (fun _ => 0) n = 0).
  { intros n; induction n as [|n IH]; [reflexivity|].
    change (beta1 * adam_m1 beta1 (fun _ => 0) n + (1 - beta1) * 0 = 0).
    rewrite IH. cring_paths. }
  rewrite e. cring_paths.
Qed.

Example adam_iter_zero `{lem : ExcludedMiddle} `{ua : Univalence} (beta1 beta2 alpha x0 : R)
  (g : nat -> R) : adam_iter beta1 beta2 alpha x0 g 0 = x0 := idpath.
