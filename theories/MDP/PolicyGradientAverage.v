(** The policy gradient theorem in the average-reward formulation. Take
    a family [π_v] of policies on the listed actions whose weights
    [π_v(a | x)] are differentiable in the real parameter [v] at [u],
    with derivatives [π'(a | x)], and for every [v] a stationary
    distribution [d_v] of the chain [P_v] that [π_v] drives. The average
    reward of [π_v] is [ρ_v = Σ_x d_v(x) Σ_a π_v(a | x) R(x, a)]. Under
    Doeblin's condition at [u], the differential value [V_u] is the
    centred Poisson solution of [P_u] for the reward [r_u] of [π_u]
    (MDP/ChainPoissonFinite): [V_u = Σₙ Pⁿ_u (r_u - ρ_u)], so [V_u(x)] is
    [Σ_{t ≥ 1} E (r_t - ρ_u | s_0 = x)], and the Q-value
    [Q_u(x, a) = R(x, a) - ρ_u + E_{x' ~ t(x, a)} V_u(x')] is
    [Σ_{t ≥ 1} E (r_t - ρ_u | s_0 = x, a_0 = a)]. Then [ρ] is
    differentiable at [u], with derivative
    [Σ_x d_u(x) Σ_a π'(a | x) Q_u(x, a)].

    The proof is an average-reward value difference:
    [ρ_v - ρ_u = E_{d_v} Σ_a (π_v(a | x) - π_u(a | x)) Q_u(x, a)], since
    [Σ_a π_v(a | x) Q_u(x, a) = r_v(x) - ρ_u + (P_v V_u)(x)], the Poisson
    equation makes the same sum for [π_u] equal to [V_u(x)], and [d_v] is
    stationary for [P_v]. The difference quotient is then the
    [d_{u+h}]-expectation of a function tending to the integrand. The
    stationary expectations are continuous at [u] by the same device:
    for any [g], with [H] the centred Poisson solution of [P_u] for [g],
    [E_{d_v} g - E_{d_u} g = E_{d_v} (P_v H - P_u H)], which tends to 0
    with the weights.

    Original, following Sutton, McAllester, Singh and Mansour, "Policy
    gradient methods for reinforcement learning with function
    approximation", NeurIPS 12 (2000), section 1 and theorem 1 (p. 1059),
    its average-reward formulation, and the appendix's proof (p. 1062);
    nothing copied. [avg_policy_gradient] is theorem 1 there for
    finitely many states and one real parameter, a gradient being the
    vector of these derivatives. It differs from the statement in three
    ways. The paper defines [ρ] as [lim (1/n) E (r_1 + ... + r_n)] and
    equates it with [Σ_s d^π(s) Σ_a π(s, a) R_s^a]; here [ρ] is the
    second expression. The paper assumes that [d^π] exists and is
    independent of the start state for every policy; here every [π_v]
    has some stationary [d_v], and only [π_u] satisfies Doeblin's
    condition, which makes [d_u] unique (MDP/ChainMixing). The paper's
    proof assumes that [Q^π] and [V^π] are differentiable in [θ]; here
    nothing is assumed of them, and differentiability of [ρ] is proved.

    MDP/AverageReward has the definitions and the value difference.

    Contents:
    1. Continuity of the stationary expectations
    2. The policy gradient theorem
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)


From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap FiniteSum
  FiniteSumRing.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import FunctionLimits Derivatives LimitFiniteSum.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing
  ChainPoissonFinite StochasticPolicy AverageReward.

Local Open Scope hierarchy_scope.

Section PolicyGradientAverage.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (acts : forall s, list (A s)) (pol : R -> ListPolicy acts)
    (d : R -> Pmf X).

  Local Notation w v := (@lp_weight _ _ acts (pol v)).
  Local Notation P v := (pol_chain t acts (pol v)).
  Local Notation r v := (pol_reward t reward acts (pol v)).
  Local Notation ρ v := (avg_reward t reward acts (pol v) (d v)).

  Context (u : R) {m : nat} {δ : R} {ν : Pmf X} (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1).

  Local Notation Q hst hd := (diff_q t reward acts pol d u hm hδ hδ1 hst hd).

  (** * 1. Continuity of the stationary expectations *)

  (** Along [d_{u+h}], the expectation of [F h] tends to 0 when every
      [F h x] does: it is at most [Σ_x |F h x|]. *)
  Lemma pmf_expect_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (F : R -> X -> R) (hF : forall x, limit_pt (fun h => F h x) 0 0)
    : limit_pt (fun h => pmf_expect (d (u + h)) (F h)) 0 0.
  Proof.
    refine (limit_squeeze_zero _ (fun h => fsum (fun x => Rabs (F h x))) 0 (fun h => _) _).
    - apply pmf_expect_abs_bound. intros x.
      exact (fsum_term_le (fun y => Rabs (F h y)) (fun y => Rabs_pos _) x).
    - refine (limit_value _ _ (fsum (fun _ : X => 0)) _ fsum_zero _).
      exact (limit_fsum _ _ 0 (fun x => limit_abs_zero _ 0 (hF x))).
  Qed.

  (** With [H] the centred Poisson solution of [P_u] for [g],
      [E_{d_v} g - E_{d_u} g = E_{d_v} (P_v H - P_u H)]. *)
  Lemma stationary_expect_difference `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (g : X -> R) (v : R)
    : pmf_expect (d v) g - pmf_expect (d u) g
      = pmf_expect (d v) (fun x => list_sum (list_map
          (fun a => (w v x a - w u x a)
                    * pmf_expect (t x a) (poisson_centred (P u) hd hm hδ hδ1 (d u) (hst u) g))
          (acts x))).
  Proof.
    set (Hg := poisson_centred (P u) hd hm hδ hδ1 (d u) (hst u) g). symmetry.
    rewrite (pmf_expect_ext (d v) _
               (fun x => chain_expect (P v) Hg x - Hg x + (g x - pmf_expect (d u) g))).
    2: { intros x. rewrite list_sum_map_ext
           with (g := fun a => w v x a * pmf_expect (t x a) Hg - w u x a * pmf_expect (t x a) Hg).
         2: { intros a _. cring_paths. }
         rewrite list_sum_map_minus.
         pose proof (poisson_centred_equation (P u) hd hm hδ hδ1 (d u) (hst u) g x) as e.
         fold Hg in e. rewrite <- e. unfold chain_expect, pol_chain.
         change (poisson_centred (P u) hd hm hδ hδ1 (d u) (hst u) g) with Hg in e.
         unfold chain_expect, pol_chain in *. rewrite !pol_kernel_expect. unfold Hg. cring_paths. }
    rewrite (pmf_expect_plus (d v) (fun x => chain_expect (P v) Hg x - Hg x)
               (fun x => g x - pmf_expect (d u) g)).
    rewrite (pmf_expect_minus (d v) (chain_expect (P v) Hg) Hg),
      (stationary_expect (d v) (P v) (hst v)).
    rewrite (pmf_expect_minus (d v) g (fun _ => pmf_expect (d u) g)), pmf_expect_const.
    cring_paths.
  Qed.

  (** [Σ_a (π_{u+h}(a | x) - π_u(a | x)) c(a)] tends to 0 with [h]. *)
  Lemma weight_change_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (hw : forall x a, limit_pt (fun h => w (u + h) x a) 0 (w u x a))
    (c : forall x, A x -> R) (x : X)
    : limit_pt (fun h => list_sum (list_map (fun a => (w (u + h) x a - w u x a) * c x a) (acts x)))
        0 0.
  Proof.
    refine (limit_value _ _ (list_sum (list_map (fun a => (w u x a - w u x a) * c x a) (acts x)))
              _ _ _).
    - transitivity (list_sum (list_map (fun a => w u x a * c x a - w u x a * c x a) (acts x))).
      + apply list_sum_map_ext. intros a _. cring_paths.
      + rewrite list_sum_map_minus. cring_paths.
    - refine (limit_list_sum _ _ _ 0 (fun a => _)).
      exact (limit_mult _ _ 0 _ _ (limit_minus _ _ 0 _ _ (hw x a) (limit_const _ 0))
               (limit_const _ 0)).
  Qed.

  (** The stationary expectations are continuous at [u] when the
      weights are. *)
  Theorem stationary_expect_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
    (hw : forall x a, limit_pt (fun h => w (u + h) x a) 0 (w u x a)) (g : X -> R)
    : limit_pt (fun h => pmf_expect (d (u + h)) g) 0 (pmf_expect (d u) g).
  Proof.
    pose proof (stationary_expect_difference hst hd g) as e.
    set (Hg := poisson_centred (P u) hd hm hδ hδ1 (d u) (hst u) g) in e.
    assert (e2 : forall h, (pmf_expect (d (u + h)) g - pmf_expect (d u) g) + pmf_expect (d u) g
                           = pmf_expect (d (u + h)) g) by (intros h; cring_paths).
    refine (limit_ext _ _ _ _ e2 _).
    refine (limit_value _ _ (0 + pmf_expect (d u) g) _ ltac:(cring_paths) _).
    refine (limit_plus _ _ 0 _ _ _ (limit_const _ 0)).
    refine (limit_ext _ _ _ _ (fun h => (e (u + h))^) _).
    exact (pmf_expect_small _ (weight_change_small hw (fun x a => pmf_expect (t x a) Hg))).
  Qed.

  (** * 2. The policy gradient theorem *)

  Context (w' : forall s, A s -> R).

  Definition avg_pg_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (x : X) : R
    := list_sum (list_map (fun a => w' x a * (Q hst hd) x a) (acts x)).

  Definition avg_quotient_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (h : R) (x : X) : R
    := list_sum (list_map (fun a => (w (u + h) x a - w u x a) / h * (Q hst hd) x a) (acts x)).

  Lemma avg_quotient_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (h : R)
    : (ρ (u + h) - ρ u) / h = pmf_expect (d (u + h)) (avg_quotient_integrand hst hd h).
  Proof.
    rewrite (avg_reward_difference t reward acts pol d u hm hδ hδ1 hst hd).
    transitivity (pmf_expect (d (u + h)) (fun x => / h * list_sum (list_map
                    (fun a => (w (u + h) x a - w u x a) * (Q hst hd) x a) (acts x)))).
    - rewrite pmf_expect_scal. cring_paths.
    - apply pmf_expect_ext. intros x. unfold avg_quotient_integrand.
      rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _. cring_paths.
  Qed.

  Lemma avg_quotient_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (hdw : forall s a, derivable_pt_lim (fun v => w v s a) u (w' s a)) (x : X)
    : limit_pt (fun h => (avg_quotient_integrand hst hd) h x) 0 (avg_pg_integrand hst hd x).
  Proof.
    refine (limit_list_sum _ _ _ 0 (fun a => _)).
    exact (limit_mult _ _ 0 _ _ (hdw x a) (limit_const _ 0)).
  Qed.

  (** Theorem 1 of Sutton, McAllester, Singh and Mansour, average-reward
      formulation: [∂ρ/∂θ = Σ_x d(x) Σ_a ∂π(a | x)/∂θ Q(x, a)]. *)
  Theorem avg_policy_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : forall v, is_stationary (d v) (pol_chain t acts (pol v))) (hd : doeblin (P u) m δ ν)
      (hdw : forall s a, derivable_pt_lim (fun v => w v s a) u (w' s a))
    : derivable_pt_lim (fun v => ρ v) u (pmf_expect (d u) (avg_pg_integrand hst hd)).
  Proof.
    unfold derivable_pt_lim.
    refine (limit_ext _ _ _ _ (fun h => (avg_quotient_identity hst hd h)^) _).
    assert (e : forall h, pmf_expect (d (u + h)) (avg_quotient_integrand hst hd h)
                          = pmf_expect (d (u + h))
                              (fun x => (avg_quotient_integrand hst hd) h x - (avg_pg_integrand hst hd) x)
                            + pmf_expect (d (u + h)) (avg_pg_integrand hst hd)).
    { intros h. rewrite pmf_expect_minus. cring_paths. }
    refine (limit_ext _ _ _ _ (fun h => (e h)^) _).
    refine (limit_value _ _ (0 + pmf_expect (d u) (avg_pg_integrand hst hd)) _ ltac:(cring_paths) _).
    refine (limit_plus _ _ 0 _ _ (pmf_expect_small _ _)
              (stationary_expect_continuous hst hd
                 (fun x a => derivable_limit_shift _ u _ (hdw x a)) _)).
    intros x.
    refine (limit_value _ _ (avg_pg_integrand hst hd x - (avg_pg_integrand hst hd) x) _ _ _); [cring_paths |].
    exact (limit_minus _ _ 0 _ _ (avg_quotient_limit hst hd hdw x) (limit_const _ 0)).
  Qed.

End PolicyGradientAverage.

(** * 3. Examples *)

(** A family constant in [v]: the integrand is 0, and so is the
    derivative of the average reward. *)
Example avg_policy_gradient_constant `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R) (acts : forall s, list (A s))
  (q : ListPolicy acts) (d0 : Pmf X) (hst : is_stationary d0 (pol_chain t acts q)) (u : R)
  {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin (pol_chain t acts q) m δ ν)
  (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  : derivable_pt_lim (fun _ : R => avg_reward t reward acts q d0) u 0.
Proof.
  pose proof (avg_policy_gradient t reward acts (fun _ => q) (fun _ => d0) u hm hδ hδ1
                (fun _ _ => 0) (fun _ => hst) hd (fun _ _ => derivable_pt_lim_const _ u)) as g.
  refine (transport (derivable_pt_lim _ u) _ g).
  transitivity (pmf_expect d0 (fun _ => 0)); [| exact (pmf_expect_zero _)].
  apply pmf_expect_ext. intros x. unfold avg_pg_integrand.
  rewrite list_sum_map_mult_l. cring_paths.
Qed.
