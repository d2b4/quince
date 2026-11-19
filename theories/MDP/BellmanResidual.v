(** Discounted expectations along a decision rule, and the value of the
    rule less any value function as the discounted sum of its Bellman
    residual. For a function [f] on a finite state space, the series
    [Σ γⁿ E_{Pⁿ(s)} f] over the [n]-step distributions of the rule from
    [s] converges absolutely; its sum [disc_expect s f] is linear,
    monotone and at most [B / (1 - γ)] in absolute value when [f] is at
    most [B]. Scaled by [1 - γ] it is the expectation of [f] under the
    discounted occupancy measure of the rule from [s]: constants are
    kept, so that measure is a probability. The long-term value is the
    discounted expectation of the one-step reward. For any [W : X -> R],
    [V(s) - W(s) = Σ γⁿ E_{Pⁿ(s)} (T W - W)], where [T] is the rule's
    Bellman operator: the partial sums telescope, leaving
    [γᴺ E_{Pᴺ(s)} W], which tends to 0. Example: a constant [c] has
    discounted expectation [c / (1 - γ)].

    Original, following Kakade and Langford (2002), the occupancy
    measure (2.1) of section 2 and the telescoping proof of lemma 6.1 in
    section 6, and Agarwal, Jiang, Kakade and Sun, *Reinforcement
    Learning: Theory and Algorithms*, chapter 1, where the occupancy
    measure is [(1 - γ) Σ γⁿ Pⁿ(s)]; nothing copied. Mass functions
    here are lists of weighted outcomes without decidable equality on
    states, so the occupancy measure is given by its expectations, not
    by the mass at each state.

    Contents:
    1. Discounted expectations
    2. Linearity, monotonicity and bounds
    3. The occupancy expectation
    4. The value less a function as the sum of its Bellman residual
    5. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Series AbsoluteSeries
  GeometricSeries FiniteMax AbelSummation.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy.
Local Open Scope hierarchy_scope.

Section Discounted.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Local Notation P n s := (stoch_iter t σ n s).

  (** * 1. Discounted expectations *)

  Definition disc_term `{ua : Univalence}
      (s : X) (f : X -> R) (n : nat) : R := pow γ n * pmf_expect (P n s) f.

  Definition fun_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> R) : R := fmax (fun x => Rabs (f x)).

  Lemma disc_term_bound `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (f : X -> R) (n : nat)
    : Rabs (disc_term s f n) ≤ fun_bound f * pow γ n.
  Proof.
    pose proof (pow_le γ n hγ0) as hp. unfold disc_term.
    rewrite Rabs_mult, (Rabs_pos_eq _ hp), (Rmult_comm (fun_bound f)).
    exact (Rmult_le_compat_l _ _ _ hp
             (pmf_expect_abs_bound _ _ _ (fmax_ge (fun x => Rabs (f x))))).
  Qed.

  Lemma geometric_fun_bound `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R)
    : infinite_sum (fun n => fun_bound f * pow γ n) (fun_bound f * / (1 - γ)).
  Proof.
    refine (infinite_sum_scal (fun_bound f) _ _ (GP_infinite γ _)).
    rewrite (Rabs_pos_eq _ hγ0). exact hγ1.
  Qed.

  Definition disc_expect_sum `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (f : X -> R)
    : {v : R & infinite_sum (disc_term s f) v}
    := sum_cv_compare _ _ (disc_term_bound s f) _ (geometric_fun_bound f).

  Definition disc_expect `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) : R := (disc_expect_sum s f).1.

  Lemma disc_expect_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) : infinite_sum (disc_term s f) (disc_expect s f).
  Proof. exact (disc_expect_sum s f).2. Qed.

  Lemma disc_expect_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) (v : R) (h : infinite_sum (disc_term s f) v)
    : disc_expect s f = v.
  Proof. exact (infinite_sum_unique _ _ _ (disc_expect_spec s f) h). Qed.

  (** The long-term value is the discounted expectation of the one-step
      reward. *)
  Theorem ltv_disc_expect `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : ltv t reward σ γ hγ0 hγ1 s = disc_expect s (step_reward t reward σ).
  Proof. exact (disc_expect_unique s _ _ (ltv_spec t reward σ γ hγ0 hγ1 s))^. Qed.

  (** * 2. Linearity, monotonicity and bounds *)

  Lemma disc_expect_plus `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (f g : X -> R)
    : disc_expect s (fun x => f x + g x) = disc_expect s f + disc_expect s g.
  Proof.
    apply disc_expect_unique.
    refine (Un_cv_ext _ _ _ _ (infinite_sum_plus _ _ _ _ (disc_expect_spec s f)
                                 (disc_expect_spec s g))).
    intros N. apply sum_eq. intros n _. unfold disc_term. rewrite pmf_expect_plus. cring_paths.
  Qed.

  Lemma disc_expect_scal `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (c : R) (f : X -> R)
    : disc_expect s (fun x => c * f x) = c * disc_expect s f.
  Proof.
    apply disc_expect_unique.
    refine (Un_cv_ext _ _ _ _ (infinite_sum_scal c _ _ (disc_expect_spec s f))).
    intros N. apply sum_eq. intros n _. unfold disc_term. rewrite pmf_expect_scal. cring_paths.
  Qed.

  Lemma disc_expect_minus `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (f g : X -> R)
    : disc_expect s (fun x => f x - g x) = disc_expect s f - disc_expect s g.
  Proof.
    apply disc_expect_unique.
    refine (Un_cv_ext _ _ _ _ (infinite_sum_minus _ _ _ _ (disc_expect_spec s f)
                                 (disc_expect_spec s g))).
    intros N. apply sum_eq. intros n _. unfold disc_term. rewrite pmf_expect_minus. cring_paths.
  Qed.

  Lemma disc_expect_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f g : X -> R) (e : forall x, f x = g x)
    : disc_expect s f = disc_expect s g.
  Proof.
    apply disc_expect_unique.
    refine (Un_cv_ext _ _ _ _ (disc_expect_spec s g)).
    intros N. apply sum_eq. intros n _. unfold disc_term. rewrite (pmf_expect_ext _ _ _ e).
    reflexivity.
  Qed.

  Lemma disc_expect_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f g : X -> R) (h : forall x, f x ≤ g x)
    : disc_expect s f ≤ disc_expect s g.
  Proof.
    refine (infinite_sum_le _ _ _ _ _ (disc_expect_spec s f) (disc_expect_spec s g)).
    intros n. unfold disc_term.
    exact (Rmult_le_compat_l _ _ _ (pow_le γ n hγ0) (pmf_expect_le _ _ _ h)).
  Qed.

  Lemma disc_expect_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (c : R) : disc_expect s (fun _ => c) = c * / (1 - γ).
  Proof.
    apply disc_expect_unique.
    refine (Un_cv_ext _ _ _ _ (infinite_sum_scal c _ _ (GP_infinite γ _))).
    - intros N. apply sum_eq. intros n _. unfold disc_term. rewrite pmf_expect_const.
      cring_paths.
    - rewrite (Rabs_pos_eq _ hγ0). exact hγ1.
  Qed.

  Lemma disc_expect_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) (B : R) (h : forall x, Rabs (f x) ≤ B)
    : Rabs (disc_expect s f) ≤ B * / (1 - γ).
  Proof.
    apply Rabs_le.
    - refine (transport (fun y => y ≤ _) _ (disc_expect_le s (fun _ => - B) f _)).
      + rewrite disc_expect_const. cring_paths.
      + intros x. pose proof (Rabs_opp_le (f x)). pose proof (h x). linarith.
    - refine (transport (fun y => _ ≤ y) (disc_expect_const s B) (disc_expect_le s f _ _)).
      intros x. pose proof (Rle_abs (f x)). pose proof (h x). linarith.
  Qed.

  (** * 3. The occupancy expectation *)

  Definition occ_expect `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) : R := (1 - γ) * disc_expect s f.

  Lemma occ_expect_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (c : R) : occ_expect s (fun _ => c) = c.
  Proof.
    unfold occ_expect. rewrite disc_expect_const. assert (hp : 0 < 1 - γ) by linarith.
    pose proof (Rinv_l _ (Rlt_neq _ hp)) as e. refine (_ @ ap (fun y => c * y) e @ _); cring_paths.
  Qed.

  (** * 4. The value less a function as the sum of its Bellman residual *)

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation T := (bellman_op t reward γ σ).

  Lemma residual_term `{ua : Univalence} (s : X) (W : X -> R) (n : nat)
    : disc_term s (fun x => T W x - W x) n
      = disc_term s (step_reward t reward σ) n - (disc_term s W n - disc_term s W (S n)).
  Proof.
    unfold disc_term, bellman_op.
    rewrite pmf_expect_minus, pmf_expect_plus, pmf_expect_scal, stoch_iter_succ_r,
      pmf_expect_bind, pow_S.
    cring_paths.
  Qed.

  Theorem bellman_residual `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (W : X -> R)
    : V s - W s = disc_expect s (fun x => T W x - W x).
  Proof.
    symmetry. apply disc_expect_unique.
    assert (lim : Un_cv (fun N => sum_f_R0 (disc_term s (step_reward t reward σ)) N
                                  - (disc_term s W 0 - disc_term s W (S N)))
                    (V s - (disc_term s W 0 - 0))).
    { refine (CV_minus _ _ _ _ _ (CV_minus _ _ _ _ (Un_cv_const _) _)).
      - rewrite ltv_disc_expect. exact (disc_expect_spec s _).
      - exact (Un_cv_shift_S _ _ (infinite_sum_cv_0 _ _ (disc_expect_spec s W))). }
    assert (e0 : disc_term s W 0 = W s).
    { unfold disc_term. rewrite pow_0, (pmf_expect_ret s W). cring_paths. }
    refine (Un_cv_ext _ _ _ _ (transport (Un_cv _) _ lim)).
    - intros N. unfold sum_f_R0. rewrite <- sum_range_telescope.
      rewrite <- sum_range_minus. apply fold_range_ext. intros n _.
      exact (residual_term s W n)^.
    - rewrite e0. cring_paths.
  Qed.

End Discounted.

(** * 5. Examples *)

Example disc_expect_example `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule (A := A)) (s : X)
  : disc_expect t γ hγ0 hγ1 σ s (fun _ => 1) * (1 - γ) = 1.
Proof.
  rewrite disc_expect_const. assert (hp : 0 < 1 - γ) by linarith.
  pose proof (Rinv_l _ (Rlt_neq _ hp)) as e. refine (_ @ e); cring_paths.
Qed.
