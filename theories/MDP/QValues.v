(** Q-values. For a Markov decision process with finitely many states,
    finitely many and merely at least one action at each state, and
    discount [0 ≤ γ < 1], the Q-value of a decision rule [σ] at state
    [s] and action [a] is the value of taking [a] once and following [σ]
    after: BellmanOptimal's [act_value] against [σ]'s long-term value.
    At [σ]'s own action it is [σ]'s value, it satisfies the Bellman
    equation of [σ] on Q-functions, and it is below the optimal
    Q-function. A Q-function is a real function on the state-action
    pairs; the Bellman operator on Q-functions takes the action value
    against the value function [s ↦ max_a Q(s, a)], and it is a
    γ-contraction for Topology/SupMetric's metric on the pairs. Its one
    fixed point, the optimal Q-function, is the action
    value against the optimal value; its maximum over the actions is the
    optimal value; a rule taking at every state an action maximal for it
    is optimal; and Q-value iteration converges to it. Example: with one
    state and one action paid [r] the operator is [Q ↦ r + γ Q].

    Re-proved from FormalML CertRL/qvalues ([act_expt_reward], [Qvalue],
    [Qvalue_expt_value], [ltv_Qvalue], [bellmanQbar],
    [bellmanQbar_expt_value], [is_contraction_bellmanQbar],
    [bellmanQbar_bellman_max_op_fixpt],
    [bellmanQbar_bellman_max_op_fixpt'], [max_ltv_eq_fixpt'], [greedy'],
    [greedy_Qbar], [exists_fixpt_policy']; lines 1-288; Koundinya
    Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton;
    IBM's FormalML project).
    Changes: the maximum over the actions is Analysis/FiniteArgmax's
    [amax], so the contraction bound comes from [amax_dist] and needs no
    case [γ = 0]; the greedy rule is any rule taking a maximal action
    (OptimalPolicy's [IsGreedy]) rather than the argmax over a chosen
    list; the optimal Q-function is Topology/Contraction's
    [banach_fixed_point]. Added (original): the Bellman equation of a
    rule on its Q-values, the Q-values below the optimal Q-function and
    equal to it for an optimal rule, and Q-value iteration.

    Contents:
    1. The Q-values of a rule
    2. The Bellman operator on Q-functions
    3. The optimal Q-function
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/qvalues (`act_expt_reward`,
    `Qvalue`, `Qvalue_expt_value`, `ltv_Qvalue`, `bellmanQbar`,
    `bellmanQbar_expt_value`, `is_contraction_bellmanQbar`,
    `bellmanQbar_bellman_max_op_fixpt`, `bellmanQbar_bellman_max_op_fixpt'`,
    `max_ltv_eq_fixpt'`, `greedy'`, `greedy_Qbar`, `exists_fixpt_policy'`,
    lines 1-288 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 905
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Topology Require Import MetricLimit Contraction SupMetric.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanOptimal
  OptimalPolicy.
Local Open Scope hierarchy_scope.

Section QValues.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation ltv σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation av := (act_value t reward γ).

  (** * 1. The Q-values of a rule *)

  Definition qvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (s : X) (a : A s) : R := av (ltv σ) s a.

  Lemma qvalue_expect `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) (s : X) (a : A s)
    : qvalue σ s a = pmf_expect (t s a) (fun x => reward s a x + γ * ltv σ x).
  Proof. unfold qvalue, act_value. rewrite pmf_expect_plus, pmf_expect_scal. reflexivity. Qed.

  Theorem ltv_qvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (s : X) : ltv σ s = qvalue σ s (σ s).
  Proof. exact (ltv_bellman t reward γ hγ0 hγ1 σ s)^. Qed.

  (** The Bellman equation of [σ] on its Q-values. *)
  Theorem qvalue_bellman `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) (s : X) (a : A s)
    : qvalue σ s a
      = pmf_expect (t s a) (reward s a) + γ * pmf_expect (t s a) (fun x => qvalue σ x (σ x)).
  Proof.
    unfold qvalue at 1, act_value.
    rewrite (pmf_expect_ext _ _ _ (ltv_qvalue σ)). reflexivity.
  Qed.

  Lemma act_value_mono `{ua : Univalence}
      (W W' : X -> R) (h : forall x, W x ≤ W' x) (s : X) (a : A s)
    : av W s a ≤ av W' s a.
  Proof.
    apply Rplus_le_compat_l. exact (Rmult_le_compat_l _ _ _ hγ0 (pmf_expect_le _ _ _ h)).
  Qed.

  (** * 2. The Bellman operator on Q-functions *)

  Definition qmax `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (s : X) : R := amax (fun a => Q (s; a)) (inh s).

  Definition bellman_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (sa : {s : X & A s}) : R
    := av (qmax Q) sa.1 sa.2.

  Lemma bellman_q_expect `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (s : X) (a : A s)
    : bellman_q Q (s; a) = pmf_expect (t s a) (fun x => reward s a x + γ * qmax Q x).
  Proof. unfold bellman_q, act_value. rewrite pmf_expect_plus, pmf_expect_scal. reflexivity. Qed.

  Lemma qmax_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q Q' : {s : X & A s} -> R) : sup_dist (qmax Q) (qmax Q') ≤ sup_dist Q Q'.
  Proof.
    apply sup_dist_le; [exact (sup_dist_nonneg Q Q') |]. intros s.
    exact (amax_dist _ _ (inh s) _ (fun a => coord_le_sup_dist Q Q' (s; a))).
  Qed.

  Global Instance iscontraction_bellman_q `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsContraction sup_dist γ bellman_q.
  Proof.
    split; [exact hγ0 | exact hγ1 |]. intros Q Q'. apply sup_dist_le.
    - exact (Rmult_le_pos _ _ hγ0 (sup_dist_nonneg Q Q')).
    - intros [s a]. refine (Rle_trans _ _ _ (act_value_dist t reward γ hγ0 _ _ s a) _).
      exact (Rmult_le_compat_l _ _ _ hγ0 (qmax_dist Q Q')).
  Qed.

  (** * 3. The optimal Q-function *)


  Local Notation V := (opt_value inh t reward γ hγ0 hγ1).

  Definition opt_q `{lem : ExcludedMiddle} `{ua : Univalence} : {s : X & A s} -> R
    := (banach_fixed_point sup_dist γ bellman_q (tr (fun _ => 0))).1.

  Theorem opt_q_fixed `{lem : ExcludedMiddle} `{ua : Univalence} : bellman_q opt_q = opt_q.
  Proof. exact (banach_fixed_point sup_dist γ bellman_q (tr (fun _ => 0))).2. Qed.

  Theorem opt_q_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (h : bellman_q Q = Q) : Q = opt_q.
  Proof. exact (fixed_point_unique sup_dist γ bellman_q Q _ h opt_q_fixed). Qed.

  (** The maximum of a fixed point over the actions is a fixed point of
      the optimal Bellman operator, so it is the optimal value. *)
  Theorem bellman_q_fixed_max `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & A s} -> R) (h : bellman_q Q = Q)
    : bellman_max_op inh t reward γ (qmax Q) = qmax Q.
  Proof.
    apply path_forall. intros s. unfold bellman_max_op, qmax at 2.
    apply amax_ext. intros a. exact (ap10 h (s; a)).
  Qed.

  Theorem qmax_opt_q `{lem : ExcludedMiddle} `{ua : Univalence} : qmax opt_q = V.
  Proof. exact (opt_value_unique inh t reward γ hγ0 hγ1 _ (bellman_q_fixed_max _ opt_q_fixed)). Qed.

  Theorem opt_q_act_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (a : A s) : opt_q (s; a) = av V s a.
  Proof. rewrite <- qmax_opt_q. exact (ap10 opt_q_fixed (s; a))^. Qed.

  (** A rule taking at every state an action maximal for the optimal
      Q-function is optimal. *)
  Theorem greedy_q_ltv `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (g : forall s, IsArgmax (fun a => opt_q (s; a)) (σ s))
    : ltv σ = V.
  Proof.
    apply (greedy_ltv inh t reward γ hγ0 hγ1). intros s a.
    rewrite <- !opt_q_act_value. exact (g s a).
  Qed.

  Theorem qvalue_le_opt_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (s : X) (a : A s) : qvalue σ s a ≤ opt_q (s; a).
  Proof.
    rewrite opt_q_act_value. apply act_value_mono.
    exact (ltv_le_opt_value inh t reward γ hγ0 hγ1 σ).
  Qed.

  Theorem qvalue_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (e : ltv σ = V) (s : X) (a : A s)
    : qvalue σ s a = opt_q (s; a).
  Proof. unfold qvalue. rewrite e. exact (opt_q_act_value s a)^. Qed.

  Theorem q_value_iteration `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q0 : {s : X & A s} -> R) (e : R) (p : 0 < e)
    : merely {N : nat & forall n, (N <= n)%nat
                -> sup_dist opt_q (nat_iter n bellman_q Q0) < e}.
  Proof.
    pose proof (banach_iter_lim sup_dist γ bellman_q Q0) as l.
    rewrite (opt_q_unique _ (banach_fixed_point sup_dist γ bellman_q (tr Q0)).2) in l.
    exact (fst (is_lim_sequence_metric_iff sup_dist _ _) l e p).
  Qed.

End QValues.

(** * 4. Examples *)

Example bellman_q_constant `{lem : ExcludedMiddle} `{ua : Univalence}
    (r γ : R) (Q : {_ : Unit & Unit} -> R)
  : bellman_q (A := fun _ : Unit => Unit) (fun _ => tr tt) (fun _ _ => pmf_ret tt)
      (fun _ _ _ => r) γ Q (tt; tt)
    = r + γ * Q (tt; tt).
Proof.
  unfold bellman_q, act_value. cbn [pr1 pr2]. rewrite !pmf_expect_ret.
  unfold qmax. rewrite (amax_at _ _ tt (fun 'tt => Rle_refl _)). reflexivity.
Qed.

(** One state, one action paid [r]: the Q-value is the long-term value,
    [r / (1 - γ)]. *)
Example qvalue_constant `{lem : ExcludedMiddle} `{ua : Univalence}
    (r γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  : qvalue (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r) γ hγ0 hγ1
      (fun _ => tt) tt tt * (1 - γ) = r.
Proof.
  rewrite <- ltv_qvalue. exact (ltv_constant r γ hγ0 hγ1).
Qed.

(** The same process: the optimal Q-function is that Q-value too. *)
Example opt_q_constant `{lem : ExcludedMiddle} `{ua : Univalence}
    (r γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  : opt_q (A := fun _ : Unit => Unit) (fun _ => tr tt) (fun _ _ => pmf_ret tt)
      (fun _ _ _ => r) γ hγ0 hγ1 (tt; tt) * (1 - γ) = r.
Proof.
  rewrite <- (qvalue_optimal _ _ _ γ hγ0 hγ1 (fun _ => tt)
                (greedy_q_ltv _ _ _ γ hγ0 hγ1 _ (fun _ 'tt => Rle_refl _))).
  exact (qvalue_constant r γ hγ0 hγ1).
Qed.
