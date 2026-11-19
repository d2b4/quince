(** Exact softmax policy gradient on an MDP converges to the optimal
    value (Agarwal et al.'s theorem 5.1). Take rewards in [[0, 1]],
    start weights [μ > 0] at every state summing to 1, any start
    [θ₁] and any step [0 < η ≤ (1 - γ)³ / 4]. The values [V_k] rise to the
    limit [V_∞] (SoftmaxLimits), and [Q_∞(x, a)] is the action value of
    [V_∞], the limit passing through the expectation. By SoftmaxNoGain
    no listed action has a positive limit advantage, so no listed action
    improves on [V_∞]. Hence [V_∞] is at least the value of every policy
    on the listed actions (SoftmaxGap) and of every deterministic rule
    choosing listed actions, by the Bellman residual. For a rule [σ]
    optimal among the listed actions, as in SoftmaxGap, [V_∞] is its
    value: [V_k] tends to [V^σ] at every state. Example: the start
    policy's value is at most that of an optimal rule.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, theorem 5.1 (page 18,
    proved on pages 67 and 68), at every step [0 < η ≤ (1 - γ)³ / 4],
    which contains theirs, every [η ≤ (1 - γ)³ / 8]
    ([softmax_pg_optimal_step]); they leave [η > 0] unstated; nothing
    copied.

    Contents:
    1. Rules below a function no listed action improves on
    2. The limit is the optimal value (theorem 5.1)
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Quince.MDP Require Import Pmf PmfSeries Mdp BellmanPolicy BellmanOptimal BellmanResidual
  StochasticPolicy SoftmaxPolicy SoftmaxStep SoftmaxRate SoftmaxLimits SoftmaxGap SoftmaxNoGain.
Local Open Scope hierarchy_scope.

(** * 1. Rules below a function no listed action improves on *)

Section Rules.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  (** [V^σ - W] is the discounted sum of the residual [T^σ W - W]. *)
  Theorem rule_value_le_super `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule (A := A)) (W : X -> R)
    (hW : forall x, act_value t reward γ W x (σ x) ≤ W x) (s : X)
    : ltv t reward σ γ hγ0 hγ1 s ≤ W s.
  Proof.
    assert (hr : forall x, bellman_op t reward γ σ W x - W x ≤ 0).
    { intros x. pose proof (hW x). change (bellman_op t reward γ σ W x) with
        (act_value t reward γ W x (σ x)). linarith. }
    pose proof (disc_expect_le t γ hγ0 hγ1 σ s _ (fun _ => 0) hr) as h.
    rewrite disc_expect_const, <- (bellman_residual t reward γ hγ0 hγ1 σ s W) in h.
    assert (z : 0 / (1 - γ) = 0) by cring_paths. rewrite z in h.
    set (a1 := ltv t reward σ γ hγ0 hγ1 s) in *. set (a2 := W s) in *. clearbody a1 a2. linarith.
  Qed.

End Rules.

(** * 2. The limit is the optimal value (theorem 5.1) *)

Section Optimal.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (hμ : forall s, 0 < μ s) (η : R) (hη0 : 0 < η)
    (θ1 : forall s, A s -> R).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Vl hμ1 hη1 := (value_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).
  Local Notation Ql hμ1 hη1 := (q_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  Lemma q_lim_act `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (x : X) (a : A x) : (Ql hμ1 hη1) x a = act_value t reward γ (Vl hμ1 hη1) x a.
  Proof.
    refine (UL_sequence _ _ _ (q_lim_spec t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1
        hη1 x a) _).
    exact (CV_plus _ _ _ _ (Un_cv_const _)
             (CV_mult _ _ _ _ (Un_cv_const γ)
                (pmf_expect_limit (t x a) (fun k => V k) (Vl hμ1 hη1)
                   (value_lim_spec t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1)))).
  Qed.

  (** No listed action improves on the limit value. *)
  Theorem lim_act_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X) (a : A x) (i : InList a (acts x))
    : act_value t reward γ (Vl hμ1 hη1) x a ≤ (Vl hμ1 hη1) x.
  Proof.
    rewrite <- (q_lim_act hμ1 hη1).
    pose proof (adv_lim_nonpos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x
                  (hμ x) a i) as h.
    unfold adv_lim in h. linarith.
  Qed.

  Theorem lim_ge_policy `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (pol : ListPolicy acts) (x : X)
    : pol_value t reward acts pol γ hγ0 hγ1 x ≤ (Vl hμ1 hη1) x.
  Proof. exact (pol_value_le_super t reward acts γ hγ0 hγ1 pol (Vl hμ1 hη1) (lim_act_le hμ1 hη1) x). Qed.

  Theorem lim_ge_rule `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s)) (x : X)
    : ltv t reward σ γ hγ0 hγ1 x ≤ (Vl hμ1 hη1) x.
  Proof. exact (rule_value_le_super t reward γ hγ0 hγ1 σ (Vl hμ1 hη1) (fun s => (lim_act_le hμ1 hη1) s _ (hσ s)) x). Qed.

  (** For a rule [σ] on the listed actions that no listed action
      improves on, the limit value is [V^σ]. *)
  Theorem value_lim_rule `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s))
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x) (x : X)
    : (Vl hμ1 hη1) x = ltv t reward σ γ hγ0 hγ1 x.
  Proof.
    apply Rle_antisym; [| exact (lim_ge_rule hμ1 hη1 σ hσ x)].
    exact (Un_cv_le_const _ _ _ (value_lim_spec t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0
        θ1 hμ1 hη1 x)
             (fun k => softmax_le_optimal t reward acts ne γ hγ0 hγ1 σ hopt (th k) x)).
  Qed.

  (** Theorem 5.1: for such a rule, [V_k(x) → V^σ(x)]. *)
  Theorem softmax_pg_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
      (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s))
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x) (x : X)
    : Un_cv (fun k => V k x) (ltv t reward σ γ hγ0 hγ1 x).
  Proof.
    rewrite <- (value_lim_rule hμ1 hη1 σ hσ hopt x).
    exact (value_lim_spec t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x).
  Qed.

End Optimal.

(** Agarwal et al.'s bound [(1 - γ)³ / 8] on the step is within SoftmaxStep's. *)
Lemma step_eighth_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (η : R)
  (hη : η ≤ (1 - γ) * (1 - γ) * (1 - γ) / 8)
  : η ≤ step_size γ.
Proof.
  refine (Rle_trans _ _ _ hη _). unfold step_size.
  assert (hg : 0 < 1 - γ) by linarith.
  pose proof (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hg hg) hg)) as h3.
  set (c := (1 - γ) * (1 - γ) * (1 - γ)) in *. clearbody c.
  assert (e : c / 4 - c / 8 = c / 8).
  { cfield_paths. repeat split; apply Rlt_neq; linarith. }
  assert (h8 : 0 < (8 : R)) by linarith.
  pose proof (Rmult_le_pos _ _ h3 (Rlt_le_incl _ _ (Rinv_pos _ h8))).
  linarith.
Qed.

Section Eighth.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (hμ : forall s, 0 < μ s) (η : R) (hη0 : 0 < η)
    (θ1 : forall s, A s -> R).

  (** Theorem 5.1 at every step [0 < η ≤ (1 - γ)³ / 8], as Agarwal et
      al. state it: [V_k(x) → V^σ(x)] for a rule [σ] on the listed
      actions that no listed action improves on. *)
  Theorem softmax_pg_optimal_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη8 : η ≤ (1 - γ) * (1 - γ) * (1 - γ) / 8) (σ : DecRule (A := A))
    (hσ : forall s, InList (σ s) (acts s))
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x) (x : X)
    : Un_cv (fun k => pol_value t reward acts
                        (softmax acts ne (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k))
                        γ hγ0 hγ1 x)
        (ltv t reward σ γ hγ0 hγ1 x).
  Proof.
    exact (softmax_pg_optimal t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ η hη0 θ1
             hμ1 (step_eighth_le γ hγ0 hγ1 η hη8) σ hσ hopt x).
  Qed.

End Eighth.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (hμ : forall s, 0 < μ s) (η : R) (hη0 : 0 < η)
    (θ1 : forall s, A s -> R).

  (** The start policy's value is at most the limit value. *)
  Example start_le_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (x : X)
    : pol_value t reward acts (softmax acts ne θ1) γ hγ0 hγ1 x
      ≤ value_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x.
  Proof.
    exact (lim_ge_policy t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ η hη0 θ1 hμ1 hη1
             (softmax acts ne θ1) x).
  Qed.

End Examples.
