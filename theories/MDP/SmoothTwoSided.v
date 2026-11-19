(** Smoothness of the softmax bandit and of the softmax value of an
    MDP, two-sided. Reflecting the rewards, [r ↦ 1 - r], keeps them in
    [[0, 1]], turns the bandit's expected reward into [1 - V] and its
    gradient into [-g] ([bandit_value_reflect], [bandit_grad_reflect]),
    and turns a policy's value into [1/(1 - γ) - V], its Q-values into
    [1/(1 - γ) - Q] ([pol_value_reflect], [pol_q_reflect]) and so the
    derivative along a direction into its negative
    ([softmax_dir_reflect]). So the ascent inequalities of BanditSmooth
    and SoftmaxSmooth, applied to the reflected rewards, are upper
    bounds for the original ones, and together
    [|V(θ + u) - V(θ) - ⟨g_θ, u⟩| ≤ Σ_a u(a)² / 2] for the bandit
    ([bandit_smooth]) and
    [|V_{θ+u}(s) - V_θ(s) - ⟨∇V_θ(s), u⟩| ≤ 2 B / (1 - γ)³] for the MDP
    ([softmax_smooth]), with SoftmaxSmooth's bounds [m] on [|u(x, a)|]
    and [B ≥ m²] on [Σ_a u(x, a)²] at every state.

    These are Mei et al.'s lemmas 2 and 7 in the form of their
    definition (7) of [β]-smoothness, with [β = 1] for their [5/2] in
    lemma 2, and for lemma 7, with [B] the squared norm of [u] over all
    pairs, [β = 4/(1 - γ)³] for their [8/(1 - γ)³]; lemma 7 is stated
    here at each start state, and for start weights summing to 1 it
    follows by averaging. Under [ExcludedMiddle], as the ascent
    inequalities are. No new definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, definition (7) (page 3), lemma 2 (page 4, proved on
    pages 12-13) and lemma 7 (page 6, proved on pages 22-27); nothing
    copied.

    Contents:
    1. The bandit
    2. The MDP

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanOptimal BellmanResidual
  StochasticPolicy SoftmaxPolicy BanditSoftmax BanditSmooth SoftmaxDirection SoftmaxSmooth.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The bandit *)

Section Bandit.

  Context {B : Type} (l : list B) (ne : l <> nil) (r : B -> R).

  Local Notation r' := (fun b => 1 - r b).

  Lemma bandit_value_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : bandit_value l r' θ = 1 - bandit_value l r θ.
  Proof.
    unfold bandit_value, bandit_mean.
    transitivity (list_sum (list_map (bandit_pi l θ) l)
                  - list_sum (list_map (fun b => bandit_pi l θ b * r b) l)).
    - rewrite <- list_sum_map_minus. apply list_sum_map_ext. intros b _. cring_paths.
    - rewrite (bandit_pi_sum l ne θ). reflexivity.
  Qed.

  Lemma bandit_grad_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (a : B) : bandit_grad l r' θ a = - bandit_grad l r θ a.
  Proof. unfold bandit_grad. rewrite bandit_value_reflect. cring_paths. Qed.

  Context `{Funext}
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1).

  (** The upper half of lemma 2, with the constant 1. *)
  Theorem bandit_descent `{lem : ExcludedMiddle} `{ua : Univalence} (θ u : B -> R)
    : bandit_value l r (fun a => θ a + u a)
      ≤ bandit_value l r θ + list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)
        + list_sum (list_map (fun b => u b * u b) l) / 2.
  Proof.
    pose proof (bandit_ascent l ne r' (fun b i => ltac:(pose proof (hr1 b i); linarith))
                  (fun b i => ltac:(pose proof (hr0 b i); linarith)) θ u) as h.
    rewrite !bandit_value_reflect in h.
    assert (e : list_sum (list_map (fun b => bandit_grad l r' θ b * u b) l)
                = - list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)).
    { transitivity (-1 * list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)); [| cring_paths].
      rewrite <- list_sum_map_mult_l.
      apply list_sum_map_ext. intros b _. rewrite bandit_grad_reflect. cring_paths. }
    rewrite e in h. linarith.
  Qed.

  (** Lemma 2 in the form of (7), with [β = 1]. *)
  Theorem bandit_smooth `{lem : ExcludedMiddle} `{ua : Univalence} (θ u : B -> R)
    : Rabs (bandit_value l r (fun a => θ a + u a) - bandit_value l r θ
            - list_sum (list_map (fun b => bandit_grad l r θ b * u b) l))
      ≤ list_sum (list_map (fun b => u b * u b) l) / 2.
  Proof.
    pose proof (bandit_ascent l ne r hr0 hr1 θ u) as h1.
    pose proof (bandit_descent θ u) as h2.
    apply Rabs_le; linarith.
  Qed.

End Bandit.

(** * 2. The MDP *)

Section Mdp.

  Context {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation r' := (fun s a y => 1 - reward s a y).
  Local Notation ι := (/ (1 - γ)).

  Lemma pol_value_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (pol : ListPolicy acts) (s : X)
    : pol_value t r' acts pol γ hγ0 hγ1 s = ι - pol_value t reward acts pol γ hγ0 hγ1 s.
  Proof.
    unfold pol_value. rewrite !ltv_disc_expect.
    rewrite <- (Rmult_1_l ι), <- (disc_expect_const (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule s 1),
      <- disc_expect_minus.
    apply disc_expect_ext. intros x. unfold step_reward. rewrite !pmf_expect_const.
    unfold pol_reward.
    transitivity (pmf_expect (pol_pmf acts pol x) (fun a => 1 - pmf_expect (t x a) (reward x a))).
    - apply pmf_expect_ext. intros a.
      rewrite (pmf_expect_minus (t x a) (fun _ => 1)), pmf_expect_const. reflexivity.
    - rewrite (pmf_expect_minus (pol_pmf acts pol x) (fun _ => 1)), pmf_expect_const. reflexivity.
  Qed.

  Lemma pol_q_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (pol : ListPolicy acts) (x : X) (a : A x)
    : pol_q t r' acts pol γ hγ0 hγ1 x a = ι - pol_q t reward acts pol γ hγ0 hγ1 x a.
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    unfold pol_q, act_value.
    rewrite (pmf_expect_ext (t x a) _ (fun y => ι - pol_value t reward acts pol γ hγ0 hγ1 y)
               (pol_value_reflect pol)).
    rewrite (pmf_expect_minus (t x a) (fun _ => 1)), (pmf_expect_minus (t x a) (fun _ => ι)),
      !pmf_expect_const.
    cfield_paths. repeat split; positivity.
  Qed.

  Context `{Funext} (ne : forall s, acts s <> nil) (θ u : forall s, A s -> R).

  Local Notation dir rw := (softmax_dir t rw acts ne γ hγ0 hγ1 θ u).

  Lemma softmax_dir_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : dir r' x = - dir reward x.
  Proof.
    unfold softmax_dir.
    transitivity (-1 * list_sum (list_map (fun a => softmax_weight acts θ x a * u x a
      * (pol_q t reward acts (softmax acts ne θ) γ hγ0 hγ1 x a
         - pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1 x)) (acts x))); [| cring_paths].
    rewrite <- list_sum_map_mult_l.
    apply list_sum_map_ext. intros a _. rewrite pol_q_reflect, pol_value_reflect. cring_paths.
  Qed.

  Context (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1) (m B : R)
    (hB : forall x, list_sum (list_map (fun a => u x a * u x a) (acts x)) ≤ B) (hmB : m * m ≤ B).

  Local Notation V := (pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1).
  Local Notation V' := (pol_value t reward acts (softmax acts ne (fun s a => θ s a + u s a)) γ hγ0 hγ1).
  Local Notation Dθ := (disc_expect (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule).

  (** The upper half of lemma 7, with the constant [4/(1 - γ)³]. *)
  Theorem softmax_descent `{lem : ExcludedMiddle} `{ua : Univalence}
      (hu : forall x a, InList a (acts x) -> Rabs (u x a) ≤ m)
      (s : X) : V' s ≤ V s + Dθ s (dir reward) + 2 * B * (ι * ι * ι).
  Proof.
    pose proof (softmax_ascent t r' (fun s a y => ltac:(pose proof (hr1 s a y); linarith))
                  (fun s a y => ltac:(pose proof (hr0 s a y); linarith)) acts ne γ hγ0 hγ1 θ u
                  m B hB hmB hu s) as h.
    rewrite !pol_value_reflect in h.
    assert (e : Dθ s (dir r') = - Dθ s (dir reward)).
    { assert (e0 : forall x, dir r' x = -1 * dir reward x)
        by (intros x; rewrite softmax_dir_reflect; cring_paths).
      rewrite (disc_expect_ext _ γ hγ0 hγ1 pol_rule s _ _ e0), disc_expect_scal. cring_paths. }
    rewrite e in h. linarith.
  Qed.

  (** Lemma 7 in the form of (7), at each start state. *)
  Theorem softmax_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      (hu : forall x a, InList a (acts x) -> Rabs (u x a) ≤ m) (s : X)
    : Rabs (V' s - V s - Dθ s (dir reward)) ≤ 2 * B * (ι * ι * ι).
  Proof.
    pose proof (softmax_ascent t reward hr0 hr1 acts ne γ hγ0 hγ1 θ u m B hB hmB hu s) as h1.
    pose proof (softmax_descent hu s) as h2.
    apply Rabs_le; linarith.
  Qed.

End Mdp.
