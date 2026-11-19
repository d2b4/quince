(** The average reward of a policy and its differential values, and the
    average-reward value difference. A list policy [π] drives the chain
    [P_π] on the states; for a stationary distribution [d] of it, the
    average reward is [ρ = Σ_x d(x) Σ_a π(a | x) R(x, a)]. Under
    Doeblin's condition the differential value [V] is the centred
    Poisson solution of [P_π] for the reward [r_π] of [π]
    (MDP/ChainPoissonFinite): [V = Σₙ Pⁿ_π (r_π - ρ)], so [V(x)] is
    [Σ_{t ≥ 1} E (r_t - ρ | s_0 = x)], and the Q-value
    [Q(x, a) = R(x, a) - ρ + E_{x' ~ t(x, a)} V(x')] is
    [Σ_{t ≥ 1} E (r_t - ρ | s_0 = x, a_0 = a)]. Then
    [Σ_a π'(a | x) Q(x, a) = r_{π'}(x) - ρ + (P_{π'} V)(x)] for any
    policy [π'], which the Poisson equation makes [V(x)] at [π' = π];
    with a stationary [d'] of [P_{π'}], the average rewards differ by
    [ρ' - ρ = E_{d'} Σ_a (π'(a | x) - π(a | x)) Q(x, a)].

    Original, following Sutton, McAllester, Singh and Mansour, "Policy
    gradient methods for reinforcement learning with function
    approximation", NeurIPS 12 (2000), section 1 (p. 1059), for the
    definitions of [ρ] and [Q] in the average-reward formulation;
    nothing copied. The paper defines [ρ] as
    [lim (1/n) E (r_1 + ... + r_n)] and equates it with
    [Σ_s d^π(s) Σ_a π(s, a) R_s^a]; here [ρ] is the second expression,
    for any stationary [d]. The value difference is the step the
    average-reward gradient of MDP/PolicyGradientAverage rests on.

    Contents:
    1. The average reward and the differential values
    2. The value difference
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap.
From Quince.Reals Require Import Axioms.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing
  ChainPoissonFinite StochasticPolicy.

Local Open Scope hierarchy_scope.

(** * 1. The average reward and the differential values *)

(** The chain that the policy [q] drives. *)
Definition pol_chain `{ua : Univalence} {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (acts : forall s, list (A s)) (q : ListPolicy acts) (s : X) : Pmf X
  := pol_kernel t acts q s tt.

(** [ρ = E_d r]: the policy's expected one-step reward under [d]. *)
Definition avg_reward {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (acts : forall s, list (A s)) (q : ListPolicy acts)
  (d : Pmf X) : R
  := pmf_expect d (pol_reward t reward acts q).

Section AverageReward.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (acts : forall s, list (A s)) (pol : R -> ListPolicy acts)
    (d : R -> Pmf X).

  Local Notation w v := (@lp_weight _ _ acts (pol v)).
  Local Notation P v := (pol_chain t acts (pol v)).
  Local Notation r v := (pol_reward t reward acts (pol v)).
  Local Notation ρ v := (avg_reward t reward acts (pol v) (d v)).

  (** [Σ_a π(a | x) (f a - c) = Σ_a π(a | x) f a - c]. *)
  Lemma weight_sum_shift `{ua : Univalence} (q : ListPolicy acts) (x : X) (f : A x -> R) (c : R)
    : list_sum (list_map (fun a => @lp_weight _ _ acts q x a * (f a - c)) (acts x))
      = list_sum (list_map (fun a => @lp_weight _ _ acts q x a * f a) (acts x)) - c.
  Proof.
    transitivity (list_sum (list_map (fun a => @lp_weight _ _ acts q x a * f a
                                               - c * @lp_weight _ _ acts q x a) (acts x))).
    { apply list_sum_map_ext. intros a _. cring_paths. }
    rewrite list_sum_map_minus, list_sum_map_mult_l, (lp_sum acts q x). cring_paths.
  Qed.

  Context (u : R) {m : nat} {δ : R} {ν : Pmf X} (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1).

  (** The differential value [V_u = Σₙ Pⁿ_u (r_u - ρ_u)]. *)
  Definition diff_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      : X -> R := poisson_centred (P u) hd hm hδ hδ1 (d u) (hst u) (r u).

  (** [Q_u(x, a) = R(x, a) - ρ_u + E_{t(x, a)} V_u]. *)
  Definition diff_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (x : X) (a : A x) : R
    := pmf_expect (t x a) (fun y => reward x a y + (diff_value hst hd) y) - ρ u.

  (** * 2. The value difference *)

  Lemma diff_q_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (v : R) (x : X)
    : list_sum (list_map (fun a => w v x a * (diff_q hst hd) x a) (acts x))
      = r v x - ρ u + pmf_expect (P v x) (diff_value hst hd).
  Proof.
    unfold diff_q. rewrite weight_sum_shift.
    unfold pol_reward, pol_chain. rewrite (pol_kernel_expect _ _ _), (pol_pmf_expect _ _).
    transitivity (list_sum (list_map (fun a => w v x a * pmf_expect (t x a) (reward x a)) (acts x))
                  + list_sum (list_map (fun a => w v x a * pmf_expect (t x a) (diff_value hst hd)) (acts x))
                  - ρ u); [| cring_paths].
    apply (ap (fun z => z - _)). rewrite <- list_sum_map_plus.
    apply list_sum_map_ext. intros a _. rewrite pmf_expect_plus. cring_paths.
  Qed.

  (** The Poisson equation: [Σ_a π_u(a | x) Q_u(x, a) = V_u(x)]. *)
  Lemma diff_value_bellman `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (x : X)
    : list_sum (list_map (fun a => w u x a * (diff_q hst hd) x a) (acts x)) = (diff_value hst hd) x.
  Proof.
    rewrite (diff_q_sum hst hd).
    pose proof (poisson_centred_equation (P u) hd hm hδ hδ1 (d u) (hst u) (r u) x) as e.
    change (poisson_centred (P u) hd hm hδ hδ1 (d u) (hst u) (r u)) with (diff_value hst hd) in e.
    unfold chain_expect in e.
    transitivity ((diff_value hst hd x - pmf_expect (P u x) (diff_value hst hd)) + pmf_expect (P u x) (diff_value hst hd)).
    - rewrite e. unfold avg_reward. cring_paths.
    - cring_paths.
  Qed.

  Theorem avg_reward_difference `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (v : R)
    : ρ v - ρ u
      = pmf_expect (d v) (fun x => list_sum (list_map (fun a => (w v x a - w u x a) * (diff_q hst hd) x a)
                                               (acts x))).
  Proof.
    rewrite (pmf_expect_ext (d v) _
               (fun x => (r v x - ρ u + chain_expect (P v) (diff_value hst hd) x) - (diff_value hst hd) x)).
    2: { intros x.
         rewrite list_sum_map_ext
           with (g := fun a => w v x a * (diff_q hst hd) x a - w u x a * (diff_q hst hd) x a).
         - rewrite list_sum_map_minus, (diff_q_sum hst hd), (diff_value_bellman hst hd). reflexivity.
         - intros a _. cring_paths. }
    rewrite (pmf_expect_minus (d v) (fun x => r v x - ρ u + chain_expect (P v) (diff_value hst hd) x)
               (diff_value hst hd)).
    rewrite (pmf_expect_plus (d v) (fun x => r v x - ρ u) (chain_expect (P v) (diff_value hst hd))).
    rewrite (pmf_expect_minus (d v) (r v) (fun _ => ρ u)), pmf_expect_const,
      (stationary_expect (d v) (P v) (hst v)).
    unfold avg_reward at 1. cring_paths.
  Qed.

End AverageReward.

(** * 3. Examples *)

(** One step of the policy's chain averages the actions' steps. *)
Example pol_chain_expect `{ua : Univalence} {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (acts : forall s, list (A s)) (q : ListPolicy acts) (s : X) (f : X -> R)
  : pmf_expect (pol_chain t acts q s) f
    = list_sum (list_map (fun a => lp_weight acts q s a * pmf_expect (t s a) f) (acts s)).
Proof. exact (pol_kernel_expect t acts q s f). Qed.

(** A constant reward [c] has average reward [c] under every [d]. *)
Example avg_reward_const `{ua : Univalence} {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (acts : forall s, list (A s)) (q : ListPolicy acts) (d : Pmf X) (c : R)
  : avg_reward t (fun _ _ _ => c) acts q d = c.
Proof.
  unfold avg_reward, pol_reward.
  rewrite (pmf_expect_ext d _ (fun _ => c)); [exact (pmf_expect_const _ _) |].
  intros x. rewrite (pmf_expect_ext _ _ (fun _ => c)); [exact (pmf_expect_const _ _) |].
  intros a. exact (pmf_expect_const _ _).
Qed.

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (acts : forall s, list (A s)) (pol : R -> ListPolicy acts)
    (d : R -> Pmf X) (u : R) {m : nat} {δ : R} {ν : Pmf X} (hm : (1 <= m)%nat) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1).

  (** The differential value has mean 0 under [d_u]. *)
  Example diff_value_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v)))
      (hd : doeblin (pol_chain t acts (pol u)) m δ ν)
    : pmf_expect (d u) (diff_value t reward acts pol d u hm hδ hδ1 hst hd) = 0.
  Proof. exact (poisson_centred_mean _ hd hm hδ hδ1 (d u) (hst u) _). Qed.

  (** So do the Q-values averaged over [π_u]. *)
  Example diff_q_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v)))
      (hd : doeblin (pol_chain t acts (pol u)) m δ ν)
    : pmf_expect (d u) (fun x => list_sum (list_map
        (fun a => lp_weight acts (pol u) x a * diff_q t reward acts pol d u hm hδ hδ1 hst hd x a)
        (acts x)))
      = 0.
  Proof.
    rewrite (pmf_expect_ext _ _ _ (diff_value_bellman t reward acts pol d u hm hδ hδ1 hst hd)).
    exact (diff_value_mean hst hd).
  Qed.

End Examples.
