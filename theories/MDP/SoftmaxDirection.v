(** The direction of the softmax value of an MDP, state by state.
    Take rewards in [[0, 1]], so that the value and the Q-values of every
    policy on listed actions lie in [[0, 1/(1 - γ)]]. For scores [θ] and
    a direction [u], the integrand of the derivative of the value along
    [u] is [Gd(x) = Σ_a π_θ(a | x) u(x, a) A(x, a)] (SoftmaxPolicy). With
    [|u(x, a)| ≤ m], [|Gd| ≤ m/(1 - γ)], being a covariance against
    Q-values in an interval of length [1/(1 - γ)]; with
    [Σ_a u(x, a)² ≤ B], the ascent inequality of the softmax bandit with
    the Q-values as rewards gives
    [Σ_a (π_{θ+u} - π_θ)(a | x) Q_θ(x, a) ≥ Gd(x) - B/(2(1 - γ))].
    SoftmaxSmooth adds these up along the chain. Examples: the value of
    every policy is at most [1/(1 - γ)]; along the direction [0] the
    integrand is 0.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, page 6: the bound [Q(s, a) ∈ [0, 1/(1 - γ)]] stated
    before their lemma 7, and a per-state step toward the ascent half of
    lemma 7, which SoftmaxSmooth proves; nothing copied.

    Contents:
    1. The value and the Q-values bounded
    2. The direction at one state
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanOptimal
  BellmanResidual StochasticPolicy SoftmaxPolicy BanditSoftmax
  BanditLipschitz.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The value and the Q-values bounded *)

Section Bounds.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (pol : ListPolicy acts).

  Local Notation V := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).

  Lemma pol_value_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : 0 ≤ V x /\ V x ≤ / (1 - γ).
  Proof.
    assert (hR : forall s, 0 ≤ pol_reward t reward acts pol s /\ pol_reward t reward acts pol s ≤ 1).
    { intros s. unfold pol_reward. split.
      - apply pmf_expect_nonneg. intros a. apply pmf_expect_nonneg. exact (hr0 s a).
      - apply pmf_expect_upper. intros a. apply pmf_expect_upper. exact (hr1 s a). }
    unfold pol_value. rewrite ltv_disc_expect.
    assert (hS : forall y,
               0 ≤ step_reward (pol_kernel t acts pol) (fun s _ _ => pol_reward t reward acts pol s)
                     pol_rule y
               /\ step_reward (pol_kernel t acts pol) (fun s _ _ => pol_reward t reward acts pol s)
                    pol_rule y ≤ 1).
    { intros y. rewrite (pol_step_reward t reward acts pol y). exact (hR y). }
    pose proof (disc_expect_le (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule x (fun _ => 0) _
                  (fun y => fst (hS y))) as h0.
    pose proof (disc_expect_le (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule x _ (fun _ => 1)
                  (fun y => snd (hS y))) as h1.
    rewrite !disc_expect_const in h0, h1.
    assert (z0 : 0 / (1 - γ) = 0) by cring_paths.
    assert (z1 : 1 / (1 - γ) = / (1 - γ)) by cring_paths.
    rewrite z0 in h0. rewrite z1 in h1. split; assumption.
  Qed.

  Lemma pol_q_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (a : A x) : 0 ≤ Q x a /\ Q x a ≤ / (1 - γ).
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    assert (e : γ * / (1 - γ) = / (1 - γ) - 1).
    { cfield_paths. repeat split; positivity. }
    assert (r0 : 0 ≤ pmf_expect (t x a) (reward x a)) by exact (pmf_expect_nonneg _ _ (hr0 x a)).
    assert (r1 : pmf_expect (t x a) (reward x a) ≤ 1) by exact (pmf_expect_upper _ _ _ (hr1 x a)).
    assert (v0 : 0 ≤ pmf_expect (t x a) V)
      by exact (pmf_expect_nonneg _ _ (fun y => fst (pol_value_bounds y))).
    assert (v1 : pmf_expect (t x a) V ≤ / (1 - γ))
      by exact (pmf_expect_upper _ _ _ (fun y => snd (pol_value_bounds y))).
    pose proof (Rmult_le_pos _ _ hγ0 v0) as k0.
    pose proof (Rmult_le_compat_l _ _ _ hγ0 v1) as k1.
    unfold pol_q, act_value. set (ι := / (1 - γ)) in *.
    set (ER := pmf_expect (t x a) (reward x a)) in *.
    set (EV := pmf_expect (t x a) (pol_value _ _ _ _ _ _ _)) in *. clearbody EV ER ι.
    assert (e1 : γ * ι ≤ ι - 1) by (rewrite e; exact (Rle_refl _)). split; linarith.
  Qed.

End Bounds.

(** * 2. The direction at one state *)

Section Direction.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (θ u : forall s, A s -> R).

  Local Notation θ' := (fun s a => θ s a + u s a).
  Local Notation pol := (softmax acts ne θ).
  Local Notation pol' := (softmax acts ne θ').
  Local Notation p := (softmax_weight acts θ).
  Local Notation p' := (softmax_weight acts θ').
  Local Notation V := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation V' := (pol_value t reward acts pol' γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).
  Local Notation K := (pol_kernel t acts pol).
  Local Notation K' := (pol_kernel t acts pol').
  Local Notation Dθ := (disc_expect K γ hγ0 hγ1 pol_rule).
  Local Notation D' := (disc_expect K' γ hγ0 hγ1 pol_rule).
  Local Notation ι := (/ (1 - γ)).

  (** The integrand of the derivative of the value along [u]. *)
  Definition softmax_dir `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : R
    := list_sum (list_map (fun a => p x a * u x a * (Q x a - V x)) (acts x)).

  (** It is the derivative along [u], by the softmax policy gradient. *)
  Theorem softmax_dir_spec `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : derivable_pt_lim (fun v => pol_value t reward acts (softmax acts ne (line θ u v)) γ hγ0 hγ1 s)
        0 (Dθ s softmax_dir).
  Proof.
    assert (e0 : line θ u 0 = θ).
    { apply path_forall. intros x. apply path_forall. intros a. unfold line. cring_paths. }
    pose proof (softmax_policy_gradient t reward acts ne γ hγ0 hγ1 θ u 0 s) as g.
    unfold softmax_advantage in g. rewrite e0 in g. exact g.
  Qed.

  (** The softmax weights at a state are the bandit's. *)
  Lemma bandit_pi_softmax `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ1 : forall s, A s -> R) (x : X) (a : A x)
    : bandit_pi (acts x) (θ1 x) a = softmax_weight acts θ1 x a.
  Proof. reflexivity. Qed.

  Lemma softmax_value_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : bandit_mean (acts x) (θ x) (Q x) = V x.
  Proof. exact (pol_value_bellman t reward acts pol γ hγ0 hγ1 x)^. Qed.

  Context (m B : R) (hB : forall x, list_sum (list_map (fun a => u x a * u x a) (acts x)) ≤ B)
    (hmB : m * m ≤ B).

  Lemma softmax_dir_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (hu : forall x a, InList a (acts x) -> Rabs (u x a) ≤ m)
      (x : X) : Rabs (softmax_dir x) ≤ m * ι.
  Proof.
    assert (e : softmax_dir x = bandit_cov (acts x) (θ x) (u x) (Q x)).
    { unfold bandit_cov. rewrite softmax_value_mean. unfold softmax_dir, bandit_mean.
      transitivity (list_sum (list_map (fun b => p x b * (u x b * Q x b)) (acts x))
                    - V x * list_sum (list_map (fun b => p x b * u x b) (acts x))).
      - rewrite <- list_sum_map_mult_l, <- list_sum_map_minus. apply list_sum_map_ext. intros a _.
        cring_paths.
      - change (bandit_pi (acts x) (θ x)) with (p x). cring_paths. }
    rewrite e.
    refine (Rle_rewrite_r _ (bandit_cov_abs (acts x) (ne x) (θ x) (u x) (Q x) m (ι / 2) (ι / 2)
              (hu x) (fun a _ => _))).
    - pose proof (Rlt_minus_pos _ _ hγ1) as hg. cfield_paths. repeat split; positivity.
    - destruct (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 pol x a) as [q0 q1].
      apply Rabs_le; linarith.
  Qed.

  (** At each state the change of the averaged Q-values exceeds its
      linear part by at least [-ι B / 2]. *)
  Lemma state_ascent `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : softmax_dir x - ι * B / 2
      ≤ list_sum (list_map (fun a => (p' x a - p x a) * Q x a) (acts x)).
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    pose proof (bandit_ascent_scaled (acts x) (ne x) (Q x) ι (Rinv_pos _ hg)
                  (fun a _ => fst (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 pol x a))
                  (fun a _ => snd (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 pol x a))
                  (θ x) (u x)) as h.
    unfold bandit_value in h. rewrite softmax_value_mean in h.
    assert (eg : list_sum (list_map (fun b => bandit_grad (acts x) (Q x) (θ x) b * u x b) (acts x))
                 = softmax_dir x).
    { unfold bandit_grad, bandit_value. rewrite softmax_value_mean.
      apply list_sum_map_ext. intros a _. change (bandit_pi (acts x) (θ x) a) with (p x a).
      unfold softmax_dir. cring_paths. }
    assert (ed : list_sum (list_map (fun a => (p' x a - p x a) * Q x a) (acts x))
                 = bandit_mean (acts x) (fun a => θ x a + u x a) (Q x) - V x).
    { rewrite <- softmax_value_mean. unfold bandit_mean. rewrite <- list_sum_map_minus.
      apply list_sum_map_ext. intros a _. change (bandit_pi (acts x) (θ x) a) with (p x a).
      change (bandit_pi (acts x) (fun b => θ x b + u x b) a) with (p' x a). cring_paths. }
    rewrite eg in h. rewrite ed.
    pose proof (Rmult_le_compat_l ι _ _ (Rlt_le_incl _ _ (Rinv_pos _ hg)) (hB x)) as k.
    linarith.
  Qed.

End Direction.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (acts : forall s, list (A s)) (pol : ListPolicy acts) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  (** With rewards [0] and [1] the bounds hold; with the reward [1]
      everywhere the value is at most [1 / (1 - γ)]. *)
  Example pol_value_le_one_reward `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : pol_value t (fun _ _ _ => 1) acts pol γ hγ0 hγ1 x ≤ / (1 - γ).
  Proof.
    exact (snd (pol_value_bounds t (fun _ _ _ => 1) (fun _ _ _ => Rlt_le_incl _ _ Rlt_0_1)
                  (fun _ _ _ => Rle_refl 1) acts γ hγ0 hγ1 pol x)).
  Qed.

End Examples.

Section ExamplesDir.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (θ : forall s, A s -> R).

  (** Along the direction [0] the integrand is 0. *)
  Example softmax_dir_zero `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : softmax_dir t reward acts ne γ hγ0 hγ1 θ (fun _ _ => 0) x = 0.
  Proof.
    unfold softmax_dir.
    transitivity (0 * list_sum (list_map (fun a => softmax_weight acts θ x a
      * (pol_q t reward acts (softmax acts ne θ) γ hγ0 hγ1 x a
         - pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1 x)) (acts x))).
    - rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _. cring_paths.
    - cring_paths.
  Qed.

End ExamplesDir.
