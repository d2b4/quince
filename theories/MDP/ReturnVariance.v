(** Lemma 6 of Azar, Munos and Kappen proper: the variance of the
    discounted [n]-step return of a decision rule [σ] converges, at
    every state, to [TotalVariance.total_var], the discounted sum
    [Σ = σ_V + γ² P Σ] of the one-step variances. The mean of the
    [n]-step return approaches the value [V] at the rate [γⁿ]; moving
    the value by [δ] moves the one-step variance by [O(δ)]; so the
    largest error [e_n] of the [n]-step variance satisfies
    [e_{n+1} ≤ γ² e_n + C γⁿ], and tends to 0.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1, section 4.1: the definition of [Σ^π] as
    the variance of the discounted return (pp. 7–8) and lemma 6
    (p. 12). Differences: the variances live on states, not
    state-action pairs; [Σ] is reached as the limit of the variances
    of the truncated returns, since Quince has no law of the infinite
    return; the proof is docs/hints/15-mdp.md's step 10, not the
    paper's, with the largest error over the finite state type taken
    by [fmax], so that no bound on the rewards is assumed.

    Contents:
    1. Convergence to the total variance

    Layer: MDP.
    Dependencies: ReturnLaw, TotalVariance, DiscountedTelescope, Mdp,
    Pmf, PmfExpectation, PmfVariance; Analysis Sequences,
    LimitAlgebra, Series, GeometricSeries, FiniteMax, PowLimit,
    RecursionBound; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, AbsTriangle, Dist, Pow; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, RangeSum; Combinatorics FiniteTypes;
    HoTT Basics, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Series GeometricSeries FiniteMax
  PowLimit RecursionBound.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp DiscountedTelescope
  TotalVariance ReturnLaw.

Local Open Scope hierarchy_scope.

(** * 1. Convergence to the total variance *)

(** A sequence within a null sequence of its limit converges to it. *)
Lemma Un_cv_dominated (u e : nat -> R) (l : R) (hu : forall n, Rabs (u n - l) ≤ e n)
  (he : Un_cv e 0) : Un_cv u l.
Proof.
  intros eps heps. refine (Trunc_rec _ (he eps heps)). intros [N hN]. apply tr. exists N.
  intros n hn. pose proof (hN n hn) as h. unfold Rdist in *.
  pose proof (Rle_abs (e n + - 0)). pose proof (hu n). change (u n - l) with (u n + - l) in *.
  linarith.
Qed.

Lemma sq_diff_bound (u v η K : R) (hu : Rabs u ≤ η) (hv : Rabs v ≤ K)
  : Rabs (u * (2 * v + u)) ≤ η * (2 * K + η).
Proof.
  rewrite Rabs_mult.
  assert (h2 : Rabs (2 * v + u) ≤ 2 * K + η).
  { refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite Rabs_mult, (Rabs_pos_eq 2 ltac:(linarith)). linarith. }
  pose proof (Rabs_pos u) as h0. pose proof (Rabs_pos (2 * v + u)) as h1.
  refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ h1 hu) _).
  apply Rmult_le_compat_l; [linarith | exact h2].
Qed.

Section Limit.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation Σ := (total_var t reward γ hγ0 hγ1 σ).
  Local Notation m := (return_mean t reward γ σ).
  Local Notation K0 := (fmax (fun s => Rabs (V s))).
  Local Notation K1 := (fmax (fun s => fmax (fun y => Rabs (reward s (σ s) y + γ * V y)))).

  Lemma pow_disc_le_1 (n : nat) : pow γ n ≤ 1.
  Proof.
    induction n as [| n IH]; [rewrite pow_0; exact (Rle_refl _) |].
    rewrite pow_S. pose proof (pow_le γ n hγ0).
    assert (h : γ * pow γ n ≤ 1 * pow γ n)
      by (apply Rmult_le_compat_r; [assumption | linarith]).
    linarith.
  Qed.

  Lemma return_mean_close (n : nat) (s : X) : Rabs (m n s - V s) ≤ pow γ n * K0.
  Proof.
    revert s; induction n as [| n IH]; intro s.
    - rewrite return_mean_0, pow_0, <- Rabs_Ropp, Rmult_1_l.
      refine (transport (fun v => Rabs v ≤ _) _ (fmax_ge (fun s => Rabs (V s)) s)).
      ring_paths.
    - rewrite return_mean_succ, (ltv_corec t reward σ γ hγ0 hγ1 s).
      unfold step_reward. rewrite pmf_expect_plus, pmf_expect_scal.
      assert (e : forall a b c : R, a + γ * b - (a + γ * c) = γ * (b - c))
        by (intros; ring_paths).
      rewrite e, <- (pmf_expect_minus (t s (σ s)) (m n) V).
      rewrite Rabs_mult, (Rabs_pos_eq _ hγ0), pow_S, <- Rmult_assoc.
      apply (Rmult_le_compat_l _ _ _ hγ0). apply pmf_expect_abs_bound. exact IH.
  Qed.

  Lemma return_mean_ltv (s : X) : Un_cv (fun n => m n s) (V s).
  Proof.
    refine (Un_cv_dominated _ (fun n => pow γ n * K0) _ (fun n => return_mean_close n s) _).
    assert (hp : Un_cv (fun n => pow γ n) 0)
      by (apply pow_lt_1_zero; rewrite (Rabs_pos_eq _ hγ0); exact hγ1).
    pose proof (CV_scal K0 _ _ hp) as h.
    rewrite (ltac:(ring_paths) : K0 * 0 = 0) in h.
    exact (Un_cv_ext _ _ _ (fun n => Rmult_comm _ _) h).
  Qed.

  Lemma target_bound (s y : X) : Rabs (reward s (σ s) y + γ * V y) ≤ K1.
  Proof.
    exact (Rle_trans _ _ _ (fmax_ge (fun y => Rabs (reward s (σ s) y + γ * V y)) y)
             (fmax_ge (fun s => fmax (fun y => Rabs (reward s (σ s) y + γ * V y))) s)).
  Qed.

  (** Moving the value by at most [δ] moves the one-step variance by at
      most [2 δ (2 K1 + δ)]. *)
  Lemma step_var_of_close (W : X -> R) (δ : R) (hW : forall y, Rabs (W y - V y) ≤ δ) (s : X)
    : Rabs (step_var_of t reward γ σ W s - step_var t reward γ hγ0 hγ1 σ s)
      ≤ 2 * (δ * (2 * K1 + δ)).
  Proof.
    unfold step_var_of, step_var. rewrite !pmf_variance_eq.
    pose (b := fun y => reward s (σ s) y + γ * V y).
    pose (d := fun y => γ * (W y - V y)).
    assert (hd : forall y, Rabs (d y) ≤ δ).
    { intro y. unfold d. rewrite Rabs_mult, (Rabs_pos_eq _ hγ0).
      pose proof (hW y). pose proof (Rabs_pos (W y - V y)).
      assert (Rabs (W y - V y) * γ ≤ Rabs (W y - V y) * 1)
        by (apply Rmult_le_compat_l; [assumption | linarith]).
      linarith. }
    rewrite (pmf_expect_ext (t s (σ s))
               (fun y => (reward s (σ s) y + γ * W y) * (reward s (σ s) y + γ * W y))
               (fun y => b y * b y + d y * (2 * b y + d y))
               (fun y => ltac:(unfold b, d; ring_paths))).
    rewrite (pmf_expect_ext (t s (σ s)) (fun y => reward s (σ s) y + γ * W y)
               (fun y => b y + d y) (fun y => ltac:(unfold b, d; ring_paths))).
    rewrite (pmf_expect_plus _ b d), (pmf_expect_plus _ (fun y => b y * b y)).
    change (fun y => reward s (σ s) y + γ * V y) with b.
    change (fun y => (reward s (σ s) y + γ * V y) * (reward s (σ s) y + γ * V y))
      with (fun y => b y * b y).
    set (Eb := pmf_expect (t s (σ s)) b). set (Ed := pmf_expect (t s (σ s)) d).
    set (E2 := pmf_expect (t s (σ s)) (fun y => d y * (2 * b y + d y))).
    set (Ebb := pmf_expect (t s (σ s)) (fun y => b y * b y)).
    rewrite (ltac:(ring_paths) : Ebb + E2 - (Eb + Ed) * (Eb + Ed) - (Ebb - Eb * Eb)
                                 = E2 + - (Ed * (2 * Eb + Ed))).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_Ropp.
    assert (h1 : Rabs E2 ≤ δ * (2 * K1 + δ)).
    { apply pmf_expect_abs_bound. intro y.
      exact (sq_diff_bound _ _ _ _ (hd y) (target_bound s y)). }
    assert (h2 : Rabs (Ed * (2 * Eb + Ed)) ≤ δ * (2 * K1 + δ)).
    { apply sq_diff_bound; apply pmf_expect_abs_bound; [exact hd | exact (target_bound s)]. }
    linarith.
  Qed.

  (** The largest error of the [n]-step variance. *)
  Definition return_var_err (n : nat) : R
    := fmax (fun s => Rabs (return_var t reward γ σ n s - Σ s)).

  Lemma return_var_err_succ (n : nat)
    : return_var_err (S n)
      ≤ γ * γ * return_var_err n + 2 * K0 * (2 * K1 + K0) * pow γ n.
  Proof.
    pose proof (fmax_nonneg (fun s => Rabs (V s))) as hK0.
    pose proof (fmax_nonneg (fun s => fmax (fun y => Rabs (reward s (σ s) y + γ * V y)))) as hK1.
    pose proof (fmax_nonneg (fun s => Rabs (return_var t reward γ σ n s - Σ s))) as he.
    change (fmax (fun s => Rabs (return_var t reward γ σ n s - Σ s))) with (return_var_err n)
      in he.
    pose proof (pow_le γ n hγ0) as hp. pose proof (pow_disc_le_1 n) as hp1.
    set (δ := pow γ n * K0).
    assert (hδ0 : 0 ≤ δ).
    { unfold δ. assert (h : 0 * K0 ≤ pow γ n * K0) by (apply Rmult_le_compat_r; assumption).
      rewrite (ltac:(ring_paths) : 0 * K0 = 0) in h. exact h. }
    assert (hδ1 : δ ≤ K0).
    { unfold δ. assert (pow γ n * K0 ≤ 1 * K0) by (apply Rmult_le_compat_r; assumption).
      linarith. }
    assert (hC : 2 * (δ * (2 * K1 + δ)) ≤ 2 * K0 * (2 * K1 + K0) * pow γ n).
    { assert (δ * (2 * K1 + δ) ≤ δ * (2 * K1 + K0))
        by (apply Rmult_le_compat_l; [exact hδ0 | linarith]).
      rewrite (ltac:(unfold δ; ring_paths)
                : 2 * K0 * (2 * K1 + K0) * pow γ n = 2 * (δ * (2 * K1 + K0))).
      linarith. }
    assert (hg : 0 ≤ γ * γ) by exact (disc_sq_nonneg γ).
    assert (hge : 0 ≤ γ * γ * return_var_err n).
    { assert (h : 0 * return_var_err n ≤ γ * γ * return_var_err n)
        by (apply Rmult_le_compat_r; assumption).
      rewrite (ltac:(ring_paths) : 0 * return_var_err n = 0) in h. exact h. }
    assert (h1 : forall s, Rabs (step_var_of t reward γ σ (m n) s - step_var t reward γ hγ0 hγ1 σ s)
                           ≤ 2 * K0 * (2 * K1 + K0) * pow γ n).
    { intro s. exact (Rle_trans _ _ _ (step_var_of_close (m n) δ (return_mean_close n) s) hC). }
    unfold return_var_err at 1. apply fmax_le.
    - assert (h : δ * 0 ≤ δ * (2 * K1 + δ)) by (apply Rmult_le_compat_l; [exact hδ0 | linarith]).
      rewrite (ltac:(ring_paths) : δ * 0 = 0) in h. linarith.
    - intro s. rewrite return_var_succ, (total_var_bellman t reward γ hγ0 hγ1 σ s).
      set (a := step_var_of t reward γ σ (m n) s). set (b := step_var t reward γ hγ0 hγ1 σ s).
      assert (e : forall u v : R, a + γ * γ * u - (b + γ * γ * v) = (a - b) + γ * γ * (u - v))
        by (intros; ring_paths).
      rewrite e, <- pmf_expect_minus.
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      rewrite Rabs_mult, (Rabs_pos_eq _ hg).
      assert (h2 : Rabs (pmf_expect (t s (σ s)) (fun y => return_var t reward γ σ n y - Σ y))
                   ≤ return_var_err n).
      { apply pmf_expect_abs_bound. intro y.
        exact (fmax_ge (fun s => Rabs (return_var t reward γ σ n s - Σ s)) y). }
      assert (h3 : γ * γ * Rabs (pmf_expect (t s (σ s))
                                   (fun y => return_var t reward γ σ n y - Σ y))
                   ≤ γ * γ * return_var_err n) by (apply Rmult_le_compat_l; assumption).
      pose proof (h1 s) as h4.
      change (Rabs (a - b) ≤ 2 * K0 * (2 * K1 + K0) * pow γ n) in h4. linarith.
  Qed.

  (** Lemma 6 of Azar, Munos and Kappen: [Σ] is the variance of the
      discounted return. *)
  Theorem return_var_limit (s : X) : Un_cv (fun n => return_var t reward γ σ n s) (Σ s).
  Proof.
    refine (Un_cv_dominated _ return_var_err _
              (fun n => fmax_ge (fun s => Rabs (return_var t reward γ σ n s - Σ s)) s) _).
    set (G := (1 + γ * γ) * / 2). set (C := 2 * K0 * (2 * K1 + K0)).
    assert (hG2 : G + G = 1 + γ * γ) by exact (Rhalf_sum _).
    pose proof (disc_sq_lt_1 γ hγ0 hγ1) as hg1. pose proof (disc_sq_nonneg γ) as hg0.
    pose proof (fmax_nonneg (fun s => Rabs (V s))) as hK0.
    pose proof (fmax_nonneg (fun s => fmax (fun y => Rabs (reward s (σ s) y + γ * V y)))) as hK1.
    assert (hC : 0 ≤ C).
    { unfold C. assert (h : 2 * K0 * 0 ≤ 2 * K0 * (2 * K1 + K0))
        by (apply Rmult_le_compat_l; linarith).
      rewrite (ltac:(ring_paths) : 2 * K0 * 0 = 0) in h. exact h. }
    refine (recursion_lim_0_le_1 (fun _ => G) (fun n => C * pow γ n) return_var_err
              (C * / (1 - γ)) (fun _ => ltac:(linarith)) (fun _ => ltac:(linarith)) _ _ _ _ _).
    - intro n. pose proof (pow_le γ n hγ0).
      assert (h : C * 0 ≤ C * pow γ n) by (apply Rmult_le_compat_l; assumption).
      rewrite (ltac:(ring_paths) : C * 0 = 0) in h. exact h.
    - intro n. exact (fmax_nonneg _).
    - intro n. cbn beta. pose proof (return_var_err_succ n) as h.
      pose proof (fmax_nonneg (fun s => Rabs (return_var t reward γ σ n s - Σ s))) as he.
      change (fmax (fun s => Rabs (return_var t reward γ σ n s - Σ s))) with (return_var_err n)
        in he.
      assert (γ * γ * return_var_err n ≤ G * return_var_err n)
        by (apply Rmult_le_compat_r; [exact he | linarith]).
      linarith.
    - assert (hp : forall n, prod_range (fun _ => G) n = pow G n).
      { induction n as [| n IH]; [reflexivity |].
        unfold prod_range in *. rewrite fold_range_succ, IH, pow_S. ring_paths. }
      refine (Un_cv_ext _ _ _ (fun n => (hp n)^) _).
      apply pow_lt_1_zero_pos; linarith.
    - refine (infinite_sum_scal C _ _ (GP_infinite γ _)).
      rewrite (Rabs_pos_eq _ hγ0). exact hγ1.
  Qed.

End Limit.
