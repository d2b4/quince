(** The policy gradient theorem. Take a family [π_u] of policies on the
    listed actions whose weights [π_u(a | x)] are differentiable in the
    real parameter [u], with derivatives [π'(a | x)] at [u]. Then the
    value of [π_u] at [s] is differentiable at [u], with derivative
    [Σ γⁿ E_{Pⁿ_u(s)} Σ_a π'(a | x) Q_u(x, a)]: the discounted
    expectation along [π_u] of the derivative of the policy's weights
    against its Q-values. The proof is BellmanResidual's identity: the
    value of [π_v] less that of [π_u] is the discounted expectation along
    [π_v] of [Σ_a (π_v(a | x) - π_u(a | x)) Q_u(x, a)], so the difference
    quotient is the discounted expectation along [π_v] of a function
    tending to the integrand; the discounted expectation along [π_v] of a
    function tending to 0 tends to 0, being at most its sum over the
    finitely many states over [1 - γ]; and the discounted expectation of
    a fixed function is continuous in [v], by the simulation lemma. A
    gradient in several parameters is the vector of these derivatives
    along the coordinate directions. Example: a family constant in [u]
    has derivative 0 at every state.

    Original, following Sutton, McAllester, Singh and Mansour, "Policy
    gradient methods for reinforcement learning with function
    approximation", NeurIPS 12 (2000), theorem 1 (p. 1059), and Agarwal,
    Jiang, Kakade and Sun, *Reinforcement Learning: Theory and
    Algorithms*, draft of January 31, 2022, chapter 11; nothing copied.
    This is theorem 1's start-state formulation only, for [γ < 1],
    finitely many states and one real parameter; its average-reward
    formulation is MDP/PolicyGradientAverage.

    Contents:
    1. The value difference of two policies
    2. Discounted expectations along a moving policy
    3. The policy gradient theorem
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import FunctionLimits Derivatives LimitFiniteSum.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanResidual
  PerformanceDifference StochasticPolicy.
Local Open Scope hierarchy_scope.

Section PolicyGradient.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (acts : forall s, list (A s))
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (pol : R -> ListPolicy acts).

  Local Notation w v := (@lp_weight _ _ acts (pol v)).
  Local Notation K v := (pol_kernel t acts (pol v)).
  Local Notation V v := (pol_value t reward acts (pol v) γ hγ0 hγ1).
  Local Notation D v := (disc_expect (K v) γ hγ0 hγ1 pol_rule).

  (** * 1. The value difference of two policies *)

  Theorem value_difference `{lem : ExcludedMiddle} `{ua : Univalence} (u v : R) (s : X)
    : V v s - V u s
      = D v s (fun x => list_sum (list_map (fun a => (w v x a - w u x a)
                                             * pol_q t reward acts (pol u) γ hγ0 hγ1 x a) (acts x))).
  Proof.
    refine (bellman_residual (K v) (fun s _ _ => pol_reward t reward acts (pol v) s) γ hγ0 hγ1
              pol_rule s (V u) @ _).
    apply disc_expect_ext. intros x.
    refine (ap (fun z => z - _) (pol_bellman_expand t reward acts (pol v) γ (V u) x) @ _).
    rewrite (pol_value_bellman t reward acts (pol u) γ hγ0 hγ1 x), <- list_sum_map_minus.
    apply list_sum_map_ext. intros a _. unfold pol_q. cring_paths.
  Qed.

  (** * 2. Discounted expectations along a moving policy *)

  Context (u : R).

  (** Along [π_{u+h}], the discounted expectation of [F h] tends to 0
      when every [F h x] does. *)
  Lemma disc_expect_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (F : R -> X -> R) (hF : forall x, limit_pt (fun h => F h x) 0 0) (s : X)
    : limit_pt (fun h => D (u + h) s (F h)) 0 0.
  Proof.
    refine (limit_squeeze_zero _ (fun h => fsum (fun x => Rabs (F h x)) * / (1 - γ)) 0
              (fun h => _) _).
    - apply disc_expect_abs_bound. intros x.
      exact (fsum_term_le (fun y => Rabs (F h y)) (fun y => Rabs_pos _) x).
    - refine (limit_value _ _ (0 * / (1 - γ)) _ _ _); [cring_paths |].
      refine (limit_mult _ _ 0 _ _ _ (limit_const _ 0)).
      refine (limit_value _ _ (fsum (fun _ : X => 0)) _ fsum_zero _).
      exact (limit_fsum _ _ 0 (fun x => limit_abs_zero _ 0 (hF x))).
  Qed.

  (** The discounted expectation of a fixed function is continuous in
      the policy, by the simulation lemma. *)
  Theorem disc_expect_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (w' : forall s, A s -> R) (hd : forall s a, derivable_pt_lim (fun v => w v s a) u (w' s a))
      (g : X -> R) (s : X)
    : limit_pt (fun h => D (u + h) s g) 0 (D u s g).
  Proof.
    pose (rg := fun (x : X) (_ : Unit) (_ : X) => g x).
    assert (lv : forall v x, ltv (K v) rg pol_rule γ hγ0 hγ1 x = D v x g).
    { intros v x. rewrite ltv_disc_expect. apply disc_expect_ext. intros y.
      exact (pmf_expect_const _ _). }
    pose (W := ltv (K u) rg pol_rule γ hγ0 hγ1).
    pose (G := fun h x => list_sum (list_map (fun a => (w (u + h) x a - w u x a)
                                               * pmf_expect (t x a) (fun y => g x + γ * W y)) (acts x))).
    assert (e : forall h, D (u + h) s g = D (u + h) s (G h) + D u s g).
    { intros h. rewrite <- (lv (u + h) s), <- (lv u s).
      pose proof (simulation (K u) (K (u + h)) rg γ hγ0 hγ1 pol_rule s) as sim.
      set (a1 := ltv (K (u + h)) _ _ _ _ _ s) in *. set (a0 := ltv (K u) _ _ _ _ _ s) in *.
      transitivity ((a1 - a0) + a0); [cring_paths |]. apply (ap (fun z => z + a0)).
      refine (sim @ _). apply disc_expect_ext. intros x. unfold backup.
      rewrite !pol_kernel_expect, <- list_sum_map_minus.
      apply list_sum_map_ext. intros a _. unfold W, rg. cbn. cring_paths. }
    refine (limit_ext _ _ _ _ (fun h => (e h)^) _).
    refine (limit_value _ _ (0 + D u s g) _ _ _); [cring_paths |].
    refine (limit_plus _ _ 0 _ _ (disc_expect_small G _ s) (limit_const _ 0)).
    intros x. unfold G.
    refine (limit_value _ _ (list_sum (list_map (fun _ => 0) (acts x))) _ _ _).
    - clear - lem ua. induction (acts x) as [| a l IH]; [reflexivity |].
      refine (ap (plus 0) IH @ _). cring_paths.
    - refine (limit_list_sum _ _ _ 0 (fun a => _)).
      refine (limit_value _ _ ((w u x a - w u x a) * pmf_expect (t x a) (fun y => g x + γ * W y)) _ _ _);
        [cring_paths |].
      refine (limit_mult _ _ 0 _ _ (limit_minus _ _ 0 _ _ _ (limit_const _ 0)) (limit_const _ 0)).
      exact (derivable_limit_shift _ u _ (hd x a)).
  Qed.

  (** * 3. The policy gradient theorem *)

  Local Notation Q := (pol_q t reward acts (pol u) γ hγ0 hγ1).

  Definition pg_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (w' : forall s, A s -> R)
      (x : X) : R := list_sum (list_map (fun a => w' x a * Q x a) (acts x)).

  Definition quotient_integrand `{lem : ExcludedMiddle} `{ua : Univalence} (h : R) (x : X) : R
    := list_sum (list_map (fun a => (w (u + h) x a - w u x a) / h * Q x a) (acts x)).

  Lemma quotient_identity `{lem : ExcludedMiddle} `{ua : Univalence} (h : R) (s : X)
    : (V (u + h) s - V u s) / h = D (u + h) s (quotient_integrand h).
  Proof.
    rewrite value_difference.
    match goal with |- disc_expect ?k ?g ?a ?b ?r ?s ?f / ?h = _ =>
      transitivity (/ h * disc_expect k g a b r s f); [cring_paths | rewrite <- disc_expect_scal] end.
    apply disc_expect_ext. intros x. unfold quotient_integrand.
    rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _. cring_paths.
  Qed.

  Lemma quotient_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      (w' : forall s, A s -> R) (hd : forall s a, derivable_pt_lim (fun v => w v s a) u (w' s a))
      (x : X)
    : limit_pt (fun h => quotient_integrand h x) 0 (pg_integrand w' x).
  Proof.
    refine (limit_list_sum _ _ _ 0 (fun a => _)).
    exact (limit_mult _ _ 0 _ _ (hd x a) (limit_const _ 0)).
  Qed.

  Theorem policy_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      (w' : forall s, A s -> R) (hd : forall s a, derivable_pt_lim (fun v => w v s a) u (w' s a))
      (s : X)
    : derivable_pt_lim (fun v => V v s) u (D u s (pg_integrand w')).
  Proof.
    unfold derivable_pt_lim.
    refine (limit_ext _ _ _ _ (fun h => (quotient_identity h s)^) _).
    assert (e : forall h, D (u + h) s (quotient_integrand h)
                          = D (u + h) s (fun x => quotient_integrand h x - (pg_integrand w') x)
                            + D (u + h) s (pg_integrand w')).
    { intros h. rewrite disc_expect_minus. cring_paths. }
    refine (limit_ext _ _ _ _ (fun h => (e h)^) _).
    refine (limit_value _ _ (0 + D u s (pg_integrand w')) _ _ _); [cring_paths |].
    refine (limit_plus _ _ 0 _ _ (disc_expect_small _ _ s) (disc_expect_continuous w' hd _ s)).
    intros x. refine (limit_value _ _ (pg_integrand w' x - (pg_integrand w') x) _ _ _); [cring_paths |].
    exact (limit_minus _ _ 0 _ _ (quotient_limit w' hd x) (limit_const _ 0)).
  Qed.

End PolicyGradient.

(** * 4. Examples *)

(** A family constant in [u]: the integrand is 0, and so is the
    derivative. *)
Example policy_gradient_constant `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R) (acts : forall s, list (A s))
  (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (q : ListPolicy acts) (u : R) (s : X)
  : derivable_pt_lim (fun _ : R => pol_value t reward acts q γ hγ0 hγ1 s) u 0.
Proof.
  pose proof (policy_gradient t reward acts γ hγ0 hγ1 (fun _ => q) u (fun _ _ => 0)
                (fun _ _ => derivable_pt_lim_const _ u) s) as g.
  refine (transport (derivable_pt_lim _ u) _ g).
  transitivity (disc_expect (pol_kernel t acts q) γ hγ0 hγ1 pol_rule s (fun _ => 0)).
  - apply disc_expect_ext. intros x. unfold pg_integrand. rewrite list_sum_map_mult_l. cring_paths.
  - rewrite disc_expect_const. cring_paths.
Qed.
