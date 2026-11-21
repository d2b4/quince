(** Tsitsiklis's lemma 3 (Machine Learning 16, 1994, p. 192), with the
    contradiction after it that ends the proof of his theorem 1. A process [x] over an index set [I] with
    [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + Gₜ wₜ(i))], where
    [|Fₜ(i)| ≤ Gₜ] and [0 ≤ β ≤ α ≤ 1], stays within
    [(W_t(i) - 1) G_{t₀}] and [(1 + W_t(i)) G_{t₀}] from a start [t₀]
    where the running maximum [M] is below the scale [G] and every
    restarted run [W(i)] of the noise is within [ε], while [G] stays
    fixed: [G] moves only when [M] passes [(1 + ε) G]. Over a finite
    index set such starts exist late when [M] diverges
    ([MDP/TsitsiklisStarts]), so [G] is eventually constant; since
    [M ≤ (1 + ε) G], [M] cannot diverge. The same holds almost surely.

    Re-proved from FormalML QLearn/Tsitsiklis ([lemma3],
    [lemma3_Jaakkola_beta], [lemma3_almost],
    [lemma3_almost_Jaakkola_beta]; lines 2825-3238 read; the module
    names no author; IBM's FormalML project).
    Changes: any index set, finite where indices are bounded together,
    in place of vectors of length [n + 1]; one statement for the step
    sizes [α] and [β], upstream's form with [β = α] an instance; the
    drift [Fₜ] any sequence below [Gₜ] rather than a map of [xₜ]; the
    running maximum through its one property used, that it stays below
    a level the next iterate stays below; the late start found here
    rather than assumed, so [G] is eventually constant and [M] does not
    diverge.

    Contents:
    1. Lemma 3
    2. The running maximum cannot diverge
    3. Almost surely

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (`lemma3`,
    `lemma3_Jaakkola_beta`, `lemma3_almost`, `lemma3_almost_Jaakkola_beta`,
    lines 2825-3238 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    11973 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure
  AlmostEverywhere.
From Quince.MDP Require Import TsitsiklisStarts.

Local Open Scope hierarchy_scope.

(** * 1. Lemma 3 *)

Section Lemma3.

  (** From a start [t₀] with [|x_{t₀}| ≤ M_{t₀} ≤ G_{t₀}] and every restarted run within [ε],
      [x] stays between [(W - 1) G_{t₀}] and [(1 + W) G_{t₀}], and [G] stays fixed. *)
  Theorem tsitsiklis_lemma3 `{lem : ExcludedMiddle} `{ua : Univalence}
      {I : Type} (x : nat -> I -> R) (alpha beta ww F : nat -> I -> R) (M G : nat -> R)
      (W : I -> nat -> nat -> R) (eps : R)
      (hx : forall t i, x (S t) i = (1 - alpha t i) * x t i + beta t i * (F t i + G t * ww t i))
      (hF : forall t i, Rabs (F t i) ≤ G t) (hb0 : forall t i, 0 ≤ beta t i)
      (hba : forall t i, beta t i ≤ alpha t i) (ha1 : forall t i, alpha t i ≤ 1)
      (hW : forall i t0 t, W i (S t) t0 = (1 - alpha (t + t0)%nat i) * W i t t0
                                        + beta (t + t0)%nat i * ww (t + t0)%nat i)
      (hMG : forall t, M t ≤ (1 + eps) * G t)
      (hMS : forall t c, M t ≤ c -> (forall i, Rabs (x (S t) i) ≤ c) -> M (S t) ≤ c)
      (hfix : forall t, M (S t) ≤ (1 + eps) * G t -> G (S t) = G t)
      (t0 : nat) (hW0 : forall i, W i 0%nat t0 = 0)
    (hx0 : forall i, Rabs (x t0 i) ≤ M t0) (hMG0 : M t0 ≤ G t0)
    (hWe : forall i t, Rabs (W i t t0) ≤ eps) (t : nat)
    : (forall i, ((W i t t0 - 1) * G t0 ≤ x (t + t0)%nat i)
                 * (x (t + t0)%nat i ≤ (1 + W i t t0) * G t0))
      * (G (t + t0)%nat = G t0).
  Proof.
    assert (hG0 : forall i : I, 0 ≤ G t0).
    { intros i. pose proof (Rabs_pos (x t0 i)). pose proof (hx0 i). linarith. }
    induction t as [| t [IHx IHG]].
    - split; [| reflexivity]. intros i. change (0 + t0)%nat with t0. rewrite hW0.
      pose proof (Rle_abs (x t0 i)). pose proof (Rle_abs (- x t0 i)). rewrite Rabs_Ropp in X0.
      pose proof (hx0 i).
      assert (e1 : (0 - 1) * G t0 = - G t0) by cring_paths.
      assert (e2 : (1 + 0) * G t0 = G t0) by cring_paths.
      rewrite e1, e2. split; linarith.
    - change (S t + t0)%nat with (S (t + t0)).
      set (s := (t + t0)%nat) in *.
      assert (hb : forall i, ((W i (S t) t0 - 1) * G t0 ≤ x (S s) i)
                             * (x (S s) i ≤ (1 + W i (S t) t0) * G t0)).
      { intros i. destruct (IHx i) as [lo up]. rewrite hx, hW, IHG. fold s.
        assert (p : 0 ≤ 1 - alpha s i) by (pose proof (ha1 s i); linarith).
        pose proof (Rmult_le_compat_l _ _ _ p lo) as lo'.
        pose proof (Rmult_le_compat_l _ _ _ p up) as up'.
        pose proof (Rle_abs (F s i)). pose proof (Rle_abs (- F s i)). rewrite Rabs_Ropp in X0.
        pose proof (hF s i). rewrite IHG in X1.
        pose proof (Rmult_le_compat_l _ _ _ (hb0 s i) (Rle_trans _ _ _ X X1)) as fu.
        assert (fl' : - G t0 ≤ F s i) by linarith.
        pose proof (Rmult_le_compat_l _ _ _ (hb0 s i) fl') as fl.
        assert (d : 0 ≤ (alpha s i - beta s i) * G t0)
          by (apply Rmult_le_pos; [pose proof (hba s i); linarith | exact (hG0 i)]).
        assert (ex : (1 - alpha s i) * x s i + beta s i * (F s i + G t0 * ww s i)
                     = (1 - alpha s i) * x s i + beta s i * F s i + beta s i * (G t0 * ww s i))
          by cring_paths.
        assert (eu : (1 + ((1 - alpha s i) * W i t t0 + beta s i * ww s i)) * G t0
                     = (1 - alpha s i) * ((1 + W i t t0) * G t0) + beta s i * G t0
                       + beta s i * (G t0 * ww s i) + (alpha s i - beta s i) * G t0) by cring_paths.
        assert (el : ((1 - alpha s i) * W i t t0 + beta s i * ww s i - 1) * G t0
                     = (1 - alpha s i) * ((W i t t0 - 1) * G t0) + beta s i * - G t0
                       + beta s i * (G t0 * ww s i) - (alpha s i - beta s i) * G t0) by cring_paths.
        rewrite ex, eu, el. split; linarith. }
      split; [exact hb |].
      rewrite <- IHG. apply hfix. rewrite IHG.
      refine (hMS s _ _ _); [rewrite <- IHG; exact (hMG s) |].
      intros i. destruct (hb i) as [lo up]. pose proof (hWe i (S t)) as we.
      pose proof (Rle_abs (W i (S t) t0)). pose proof (Rle_abs (- W i (S t) t0)).
      rewrite Rabs_Ropp in X0.
      assert (d1 : 0 ≤ (eps - W i (S t) t0) * G t0) by (apply Rmult_le_pos; [linarith | exact (hG0 i)]).
      assert (d2 : 0 ≤ (eps + W i (S t) t0) * G t0) by (apply Rmult_le_pos; [linarith | exact (hG0 i)]).
      assert (e1 : (1 + W i (S t) t0) * G t0 = (1 + eps) * G t0 - (eps - W i (S t) t0) * G t0)
        by cring_paths.
      assert (e2 : (W i (S t) t0 - 1) * G t0 = - ((1 + eps) * G t0) + (eps + W i (S t) t0) * G t0)
        by cring_paths.
      rewrite e1 in up. rewrite e2 in lo. apply Rabs_le; linarith.
  Qed.
End Lemma3.

(** * 2. The running maximum cannot diverge *)

Section Diverge.

  (** If [M] diverged, [G] would be eventually constant. *)
  Theorem scale_eventually_constant `{lem : ExcludedMiddle} `{ua : Univalence}
      {I : Type} `{H : Finite I} (x : nat -> I -> R) (alpha beta ww F : nat -> I -> R)
      (M G : nat -> R) (W : I -> nat -> nat -> R) (eps : R) (he : 0 < eps)
      (hx : forall t i, x (S t) i = (1 - alpha t i) * x t i + beta t i * (F t i + G t * ww t i))
      (hF : forall t i, Rabs (F t i) ≤ G t) (hb0 : forall t i, 0 ≤ beta t i)
      (hba : forall t i, beta t i ≤ alpha t i) (ha0 : forall t i, 0 ≤ alpha t i)
      (ha1 : forall t i, alpha t i ≤ 1) (hW0 : forall i t0, W i 0%nat t0 = 0)
      (hW : forall i t0 t, W i (S t) t0 = (1 - alpha (t + t0)%nat i) * W i t t0
                                        + beta (t + t0)%nat i * ww (t + t0)%nat i)
      (hc : forall i, Un_cv (fun n => W i n 0%nat) 0) (hx0 : forall t i, Rabs (x t i) ≤ M t)
      (hMG : forall t, M t ≤ (1 + eps) * G t)
      (hMS : forall t c, M t ≤ c -> (forall i, Rabs (x (S t) i) ≤ c) -> M (S t) ≤ c)
      (hfix : forall t, M (S t) ≤ (1 + eps) * G t -> G (S t) = G t) (hG : forall t, G t ≤ G (S t))
      (hjump : forall t, G t < G (S t) -> M (S t) ≤ G (S t)) (hM : cv_infty M)
    : merely {t0 : nat & forall t, G (t + t0)%nat = G t0}.
  Proof.
    pose proof (tsitsiklis_lemma2_finite W alpha beta ww hW0 hW ha0 ha1 hc eps he) as hT.
    strip_truncations. destruct hT as [T hT].
    refine (Trunc_functor (-1) _ (late_start M G eps he hM hMG hG hjump T)).
    intros [t0 [ht0 hMG0]]. exists t0. intros t.
    exact (snd (tsitsiklis_lemma3 x alpha beta ww F M G W eps hx hF hb0 hba ha1 hW hMG hMS hfix
                  t0 (fun i => hW0 i t0) (fun i => hx0 t0 i) hMG0 (fun i t => hT i t0 t ht0) t)).
  Qed.

  (** So [M], which stays below [(1 + ε) G], does not diverge. *)
  Theorem running_max_not_diverge `{lem : ExcludedMiddle} `{ua : Univalence}
      {I : Type} `{H : Finite I} (x : nat -> I -> R) (alpha beta ww F : nat -> I -> R)
      (M G : nat -> R) (W : I -> nat -> nat -> R) (eps : R) (he : 0 < eps)
      (hx : forall t i, x (S t) i = (1 - alpha t i) * x t i + beta t i * (F t i + G t * ww t i))
      (hF : forall t i, Rabs (F t i) ≤ G t) (hb0 : forall t i, 0 ≤ beta t i)
      (hba : forall t i, beta t i ≤ alpha t i) (ha0 : forall t i, 0 ≤ alpha t i)
      (ha1 : forall t i, alpha t i ≤ 1) (hW0 : forall i t0, W i 0%nat t0 = 0)
      (hW : forall i t0 t, W i (S t) t0 = (1 - alpha (t + t0)%nat i) * W i t t0
                                        + beta (t + t0)%nat i * ww (t + t0)%nat i)
      (hc : forall i, Un_cv (fun n => W i n 0%nat) 0) (hx0 : forall t i, Rabs (x t i) ≤ M t)
      (hMG : forall t, M t ≤ (1 + eps) * G t)
      (hMS : forall t c, M t ≤ c -> (forall i, Rabs (x (S t) i) ≤ c) -> M (S t) ≤ c)
      (hfix : forall t, M (S t) ≤ (1 + eps) * G t -> G (S t) = G t) (hG : forall t, G t ≤ G (S t))
      (hjump : forall t, G t < G (S t) -> M (S t) ≤ G (S t)) (hM : cv_infty M) : Empty.
  Proof.
    pose proof (scale_eventually_constant x alpha beta ww F M G W eps he hx hF hb0 hba ha0 ha1 hW0 hW hc hx0 hMG hMS hfix hG hjump hM) as hc0. strip_truncations. destruct hc0 as [t0 hG0].
    pose proof (hM ((1 + eps) * G t0)) as hN. strip_truncations. destruct hN as [N hN].
    pose proof (hN (N + t0)%nat (leq_add_r N t0)) as l.
    pose proof (hMG (N + t0)%nat) as l2. rewrite hG0 in l2.
    exact (Rlt_not_le _ _ l l2).
  Qed.
End Diverge.

(** * 3. Almost surely *)

Section AlmostSurely.

  Theorem running_max_not_diverge_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) {I : Type} `{H0 : Finite I}
      (x : nat -> I -> X -> R) (alpha beta ww F : nat -> I -> X -> R) (M G : nat -> X -> R)
      (W : I -> nat -> nat -> X -> R) (eps : R) (he : 0 < eps)
      (hx : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z
                                      + beta t i z * (F t i z + G t z * ww t i z))
      (hF : forall t i z, Rabs (F t i z) ≤ G t z) (hb0 : forall t i z, 0 ≤ beta t i z)
      (hba : forall t i z, beta t i z ≤ alpha t i z) (ha0 : forall t i z, 0 ≤ alpha t i z)
      (ha1 : forall t i z, alpha t i z ≤ 1) (hW0 : forall i t0 z, W i 0%nat t0 z = 0)
      (hW : forall i t0 t z, W i (S t) t0 z = (1 - alpha (t + t0)%nat i z) * W i t t0 z
                                            + beta (t + t0)%nat i z * ww (t + t0)%nat i z)
      (hx0 : forall t i z, Rabs (x t i z) ≤ M t z) (hMG : forall t z, M t z ≤ (1 + eps) * G t z)
      (hMS : forall t c z, M t z ≤ c -> (forall i, Rabs (x (S t) i z) ≤ c) -> M (S t) z ≤ c)
      (hfix : forall t z, M (S t) z ≤ (1 + eps) * G t z -> G (S t) z = G t z)
      (hG : forall t z, G t z ≤ G (S t) z)
      (hjump : forall t z, G t z < G (S t) z -> M (S t) z ≤ G (S t) z)
    (hc : ae mu (fun z => forall i, Un_cv (fun n => W i n 0%nat z) 0))
    : ae mu (fun z => cv_infty (fun t => M t z) -> Empty).
  Proof.
    refine (ae_mono mu _ _ _ hc). intros z c.
    exact (running_max_not_diverge (fun t i => x t i z) (fun t i => alpha t i z)
             (fun t i => beta t i z) (fun t i => ww t i z) (fun t i => F t i z) (fun t => M t z)
             (fun t => G t z) (fun i t t0 => W i t t0 z) eps he (fun t i => hx t i z)
             (fun t i => hF t i z) (fun t i => hb0 t i z) (fun t i => hba t i z)
             (fun t i => ha0 t i z) (fun t i => ha1 t i z) (fun i t0 => hW0 i t0 z)
             (fun i t0 t => hW i t0 t z) c (fun t i => hx0 t i z) (fun t => hMG t z)
             (fun t c => hMS t c z) (fun t => hfix t z) (fun t => hG t z) (fun t => hjump t z)).
  Qed.
End AlmostSurely.
