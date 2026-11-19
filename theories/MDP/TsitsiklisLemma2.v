(** Tsitsiklis's lemma 2. The averaging recursion
    [W_{t+1}(t₀) = (1 - α_{t+t₀}) W_t(t₀) + β_{t+t₀} w_{t+t₀}], started at
    [W_0(t₀) = 0], is the run of the same recursion from time [t₀]. The
    run from [0] splits at [t₀] into its value at [t₀], carried forward
    by the product of the [1 - αₖ], and the run restarted at [t₀]; with
    [0 ≤ αₖ ≤ 1] the product lies in [[0, 1]], so
    [|W_t(t₀)| ≤ |W_{t+t₀}(0)| + |W_{t₀}(0)|]. Once the run from [0]
    tends to [0], the restarted runs are uniformly small from late
    starts. When only [αₜ → 0] with [αₜ ≥ 0], and every run tends to
    [0], the same holds by restarting the clock where [αₜ ≤ 1]. Both
    forms hold almost surely for random sequences. Example: with
    [α = 1] the run from [0] forgets its past.

    Re-proved from FormalML QLearn/Tsitsiklis ([lemma2_part1],
    [lemma2_part2], [lemma2], [lemma2_alpha_pos], [lemma2_almost],
    [lemma2_almost_alpha_pos] and their [_beta] forms; lines 1110-1491
    read; the module names no author; IBM's FormalML project).
    Changes: one statement for the step sizes [α] and [β], upstream's
    forms with [β = α] being instances, since the bounds on [β] are
    unused; the product over [t] factors, so the split holds at every
    [t] rather than at successors; the index [T] merely exists for each
    [ε] at each point, rather than a function [T] of the point chosen
    by [exists_almost], which needs choice over the sample space; over
    any measure.
    Against Lemma 2 of the paper (Tsitsiklis, Machine Learning 16, 1994,
    p. 192): the step of its proof by lemma 1, that the run from [0]
    tends to [0], is a hypothesis here; the noise any sequence, the
    paper's [w̃ᵢ(t) = wᵢ(t)/G(t)] an instance.

    Contents:
    1. The restart split
    2. Lemma 2
    3. Almost surely

    Layer: MDP.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure AlmostEverywhere AELimit.

Local Open Scope hierarchy_scope.

(** * 1. The restart split *)

Section Restart.

  (** The run from [0] at [t + t₀] is its value at [t₀] carried forward, plus the run restarted
      at [t₀]. *)
  Lemma restart_split `{ua : Univalence}
      (W : nat -> nat -> R) (alpha beta w : nat -> R) (h0 : forall t0, W 0%nat t0 = 0)
      (hrec : forall t0 t, W (S t) t0 = (1 - alpha (t + t0)%nat) * W t t0
                                      + beta (t + t0)%nat * w (t + t0)%nat)
      (t0 t : nat)
    : W (t + t0)%nat 0%nat = prod_range (fun k => 1 - alpha (k + t0)%nat) t * W t0 0%nat + W t t0.
  Proof.
    induction t as [| t IH].
    - rewrite h0. change (W t0 0%nat = 1 * W t0 0%nat + 0). cring_paths.
    - change (W (S (t + t0)) 0%nat
              = prod_range (fun k => 1 - alpha (k + t0)%nat) t * (1 - alpha (t + t0)%nat) * W t0 0%nat
                + W (S t) t0).
      rewrite (hrec 0%nat), (hrec t0), nat_add_zero_r, IH. cring_paths.
  Qed.

  Lemma restart_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : nat -> nat -> R) (alpha beta w : nat -> R) (h0 : forall t0, W 0%nat t0 = 0)
      (hrec : forall t0 t, W (S t) t0 = (1 - alpha (t + t0)%nat) * W t t0
                                      + beta (t + t0)%nat * w (t + t0)%nat)
      (ha0 : forall t, 0 ≤ alpha t) (ha1 : forall t, alpha t ≤ 1) (t0 t : nat)
    : Rabs (W t t0) ≤ Rabs (W (t + t0)%nat 0%nat) + Rabs (W t0 0%nat).
  Proof.
    set (p := prod_range (fun k => 1 - alpha (k + t0)%nat) t).
    assert (p0 : 0 ≤ p).
    { apply prod_range_nonneg. intros k. pose proof (ha1 (k + t0)%nat). linarith. }
    assert (p1 : p ≤ 1).
    { apply prod_range_le_1; intros k; [pose proof (ha1 (k + t0)%nat) | pose proof (ha0 (k + t0)%nat)];
        linarith. }
    assert (e : W t t0 = W (t + t0)%nat 0%nat + - (p * W t0 0%nat)).
    { rewrite (restart_split W alpha beta w h0 hrec t0 t). unfold p. cring_paths. }
    rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq p p0).
    pose proof (Rabs_pos (W t0 0%nat)).
    assert (p * Rabs (W t0 0%nat) ≤ Rabs (W t0 0%nat)).
    { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ p1) _); [assumption |].
      rewrite Rmult_1_l. exact (Rle_refl _). }
    linarith.
  Qed.

  (** * 2. Lemma 2 *)

  (** Once the run from [0] tends to [0], the runs restarted at [t₀ ≥ T] stay within [ε]. *)
  Theorem tsitsiklis_lemma2 `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : nat -> nat -> R) (alpha beta w : nat -> R) (h0 : forall t0, W 0%nat t0 = 0)
      (hrec : forall t0 t, W (S t) t0 = (1 - alpha (t + t0)%nat) * W t t0
                                      + beta (t + t0)%nat * w (t + t0)%nat)
      (ha0 : forall t, 0 ≤ alpha t) (ha1 : forall t, alpha t ≤ 1)
    (hc : Un_cv (fun n => W n 0%nat) 0) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t0 t, (T <= t0)%nat -> Rabs (W t t0) ≤ eps}.
  Proof.
    refine (Trunc_functor (-1) _ (hc (eps / 2) (Rhalf_pos _ he))). intros [N hN]. exists N.
    intros t0 t ht.
    pose proof (hN (t + t0)%nat (leq_trans ht (leq_add_l t0 t))) as h1.
    pose proof (hN t0 ht) as h2. rewrite Rdist_0_r in h1, h2.
    pose proof (restart_abs_le W alpha beta w h0 hrec ha0 ha1 t0 t). pose proof (Rhalf_sum eps). linarith.
  Qed.
End Restart.

(** When [αₜ → 0] the bound [αₜ ≤ 1] holds from some [N] on, and the runs restarted at
    [t₀ + N] are those of the recursion shifted by [N]. *)
Theorem tsitsiklis_lemma2_alpha_lim `{lem : ExcludedMiddle} `{ua : Univalence}
    (W : nat -> nat -> R) (alpha beta w : nat -> R)
  (h0 : forall t0, W 0%nat t0 = 0)
  (hrec : forall t0 t, W (S t) t0 = (1 - alpha (t + t0)%nat) * W t t0
                                    + beta (t + t0)%nat * w (t + t0)%nat)
  (ha0 : forall t, 0 ≤ alpha t) (hal : Un_cv alpha 0)
  (hc : forall t0, Un_cv (fun n => W n t0) 0) (eps : R) (he : 0 < eps)
  : merely {T : nat & forall t0 t, (T <= t0)%nat -> Rabs (W t t0) ≤ eps}.
Proof.
  pose proof (hal 1 Rlt_0_1) as hN. strip_truncations. destruct hN as [N hN].
  assert (ha1 : forall t, alpha (t + N)%nat ≤ 1).
  { intros t. pose proof (hN (t + N)%nat (leq_add_l N t)) as h. rewrite Rdist_0_r in h.
    pose proof (Rle_abs (alpha (t + N)%nat)). linarith. }
  refine (Trunc_functor (-1) _ (tsitsiklis_lemma2 (fun t t0 => W t (t0 + N)%nat)
            (fun k => alpha (k + N)%nat) (fun k => beta (k + N)%nat) (fun k => w (k + N)%nat)
            (fun t0 => h0 _) _ (fun t => ha0 _) ha1 (hc N) eps he)).
  - intros [T hT]. exists (T + N)%nat. intros t0 t ht.
    rewrite <- (nat_add_sub_l_cancel (leq_trans (leq_add_l N T) ht)).
    exact (hT (t0 - N)%nat t (leq_moveL_nV N ht)).
  - intros t0 t. rewrite hrec, nat_add_assoc. reflexivity.
Qed.

(** With [α = 1] the run from [0] forgets its past: after [t₀] it is the run restarted at
    [t₀]. *)
Example restart_alpha_one `{ua : Univalence} (W : nat -> nat -> R) (beta w : nat -> R)
  (h0 : forall t0, W 0%nat t0 = 0)
  (hrec : forall t0 t, W (S t) t0 = (1 - 1) * W t t0 + beta (t + t0)%nat * w (t + t0)%nat)
  (t0 t : nat)
  : W (S t + t0)%nat 0%nat = W (S t) t0.
Proof.
  rewrite (restart_split W (fun _ => 1) beta w h0 hrec t0 (S t)), prod_range_S. cring_paths.
Qed.

(** * 3. Almost surely *)

Section AlmostSurely.

  Theorem tsitsiklis_lemma2_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (W : nat -> nat -> X -> R)
      (alpha beta w : nat -> X -> R) (h0 : forall t0 x, W 0%nat t0 x = 0)
      (hrec : forall t0 t x, W (S t) t0 x = (1 - alpha (t + t0)%nat x) * W t t0 x
                                          + beta (t + t0)%nat x * w (t + t0)%nat x)
      (ha0 : forall t, ae mu (fun x => 0 ≤ alpha t x))
    (ha1 : forall t, ae mu (fun x => alpha t x ≤ 1))
    (hc : ae mu (fun x => Un_cv (fun n => W n 0%nat x) 0))
    : ae mu (fun x => forall eps, 0 < eps
                      -> merely {T : nat & forall t0 t, (T <= t0)%nat -> Rabs (W t t0 x) ≤ eps}).
  Proof.
    refine (ae_mono mu _ _ _
              (ae_and mu _ _ (ae_and mu _ _ (ae_countable mu _ ha0) (ae_countable mu _ ha1)) hc)).
    intros x [[a0 a1] c].
    exact (tsitsiklis_lemma2 (fun t t0 => W t t0 x) (fun t => alpha t x) (fun t => beta t x)
             (fun t => w t x) (fun t0 => h0 t0 x) (fun t0 t => hrec t0 t x) a0 a1 c).
  Qed.

  Theorem tsitsiklis_lemma2_alpha_lim_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (W : nat -> nat -> X -> R)
      (alpha beta w : nat -> X -> R) (h0 : forall t0 x, W 0%nat t0 x = 0)
      (hrec : forall t0 t x, W (S t) t0 x = (1 - alpha (t + t0)%nat x) * W t t0 x
                                          + beta (t + t0)%nat x * w (t + t0)%nat x)
      (ha0 : forall t, ae mu (fun x => 0 ≤ alpha t x))
    (hal : ae mu (fun x => Un_cv (fun t => alpha t x) 0))
    (hc : forall t0, ae mu (fun x => Un_cv (fun n => W n t0 x) 0))
    : ae mu (fun x => forall eps, 0 < eps
                      -> merely {T : nat & forall t0 t, (T <= t0)%nat -> Rabs (W t t0 x) ≤ eps}).
  Proof.
    refine (ae_mono mu _ _ _
              (ae_and mu _ _ (ae_and mu _ _ (ae_countable mu _ ha0) hal) (ae_countable mu _ hc))).
    intros x [[a0 al] c].
    exact (tsitsiklis_lemma2_alpha_lim (fun t t0 => W t t0 x) (fun t => alpha t x)
             (fun t => beta t x) (fun t => w t x) (fun t0 => h0 t0 x) (fun t0 t => hrec t0 t x)
             a0 al c).
  Qed.
End AlmostSurely.
