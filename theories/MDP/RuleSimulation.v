(** Lemma 10 of Azar, Munos and Kappen: the value of one rule under a
    second model less its value under the first, split at the first
    model's optimal value. For models [t] and [u] with the same rewards
    and a rule [σ], write [V^σ_t] and [V^σ_u] for its values and
    [kernel_dev W s a] for the difference of [u]'s and [t]'s
    expectations of [W] at [(s, a)]. The pair deviation of
    [MDP/OptimalSimulation] at [V^σ_t] is the one at [V*_t] plus [γ]
    times [kernel_dev (V^σ_t - V*_t)]. So [V^σ_u - V^σ_t] is the
    discounted sum under [u] along [σ] of the pair deviation at [V*_t],
    the term a concentration bound for each pair controls, plus [γ]
    times the discounted sum of [kernel_dev (V^σ_t - V*_t)], which is at
    most [γd/(1 - γ)] when that deviation is at most [d]. The same holds
    for the Q-values, with one step at [(s, a)] in front of the sum.
    Example: a model against itself has no kernel deviation.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 10 (p. 15, rendered), there
    [Q̂^{π_k} - Q^{π_k} ≤ γ(I - γP̂^{π_k})^{-1}(P - P̂)V* + γβ‖(P - P̂)(V* -
    V^{π_k})‖]. Differences: an identity and a two-sided bound in place
    of the upper bound; the deviation is [u]'s less [t]'s, the sign that
    the difference of resolvents in the first line of the paper's proof
    gives, where the paper writes [P - P̂] in that line and in the
    statement; the resolvent is the discounted sum of
    [MDP/BellmanResidual], and the rewards, which here depend on the
    next state, enter through the pair deviation.

    Contents:
    1. Kernel deviations
    2. Lemma 10 in values
    3. Lemma 10 in Q-values
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanResidual
  BellmanOptimal QValues OptimalSimulation.
Local Open Scope hierarchy_scope.

(** * 1. Kernel deviations *)

Section KernelDev.

  Context {X : Type} {A : X -> Type} (t u : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R).

  (** The difference of [u]'s and [t]'s expectations of [W] at a pair. *)
  Definition kernel_dev (W : X -> R) (s : X) (a : A s) : R
    := pmf_expect (u s a) W - pmf_expect (t s a) W.

  Lemma pair_dev_split `{ua : Univalence} (W W' : X -> R) (s : X) (a : A s)
    : pair_dev t u reward γ W s a
      = pair_dev t u reward γ W' s a + γ * kernel_dev (fun y => W y - W' y) s a.
  Proof. unfold pair_dev, kernel_dev, act_value. rewrite !pmf_expect_minus. cring_paths. Qed.

End KernelDev.

Section RuleSimulation.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t u : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule (A := A)).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Lt := (ltv t reward σ γ hγ0 hγ1).
  Local Notation Lu := (ltv u reward σ γ hγ0 hγ1).
  Local Notation Du := (disc_expect u γ hγ0 hγ1 σ).
  Local Notation pd := (pair_dev t u reward γ).
  Local Notation kd := (kernel_dev t u (fun y => Lt y - Vt y)).

  (** * 2. Lemma 10 in values *)

  (** The simulation lemma with the pair deviation at [V^σ_t]. *)
  Theorem ltv_sim `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) : Lu s - Lt s = Du s (fun x => pd Lt x (σ x)).
  Proof.
    refine (bellman_residual u reward γ hγ0 hγ1 σ s Lt @ _).
    apply disc_expect_ext. intros x.
    rewrite <- (bellman_op_pair_dev t u reward γ σ Lt x).
    rewrite (ltv_bellman t reward γ hγ0 hγ1 σ x). reflexivity.
  Qed.

  (** Lemma 10 in values, as an identity. *)
  Theorem ltv_sim_split `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : Lu s - Lt s = Du s (fun x => pd Vt x (σ x)) + γ * Du s (fun x => kd x (σ x)).
  Proof.
    rewrite ltv_sim, <- disc_expect_scal, <- disc_expect_plus.
    apply disc_expect_ext. intros x. exact (pair_dev_split t u reward γ Lt Vt x (σ x)).
  Qed.

  Context (d : R).

  Lemma kd_disc_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall x b, Rabs (kd x b) ≤ d)
      (s : X) : Rabs (Du s (fun x => kd x (σ x))) ≤ d * / (1 - γ).
  Proof. exact (disc_expect_abs_bound u γ hγ0 hγ1 σ s _ d (fun x => hd x (σ x))). Qed.

  (** Lemma 10 in values: within [γd/(1 - γ)] of the sum at [V*_t]. *)
  Theorem ltv_sim_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall x b, Rabs (kd x b) ≤ d) (s : X)
    : Rabs (Lu s - Lt s - Du s (fun x => pd Vt x (σ x))) ≤ γ * (d * / (1 - γ)).
  Proof.
    rewrite ltv_sim_split.
    rewrite (ltac:(cring_paths)
              : Du s (fun x => pd Vt x (σ x)) + γ * Du s (fun x => kd x (σ x))
                - Du s (fun x => pd Vt x (σ x)) = γ * Du s (fun x => kd x (σ x))).
    rewrite Rabs_mult, (Rabs_pos_eq _ hγ0).
    exact (Rmult_le_compat_l _ _ _ hγ0 (kd_disc_bound hd s)).
  Qed.

  (** * 3. Lemma 10 in Q-values *)

  (** The pair deviation at [V*_t], then [u]'s step into the sum. *)
  Definition qsim_main `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (a : A s) : R
    := pd Vt s a + γ * pmf_expect (u s a) (fun y => Du y (fun x => pd Vt x (σ x))).

  Theorem qvalue_sim_split `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (a : A s)
    : qvalue u reward γ hγ0 hγ1 σ s a - qvalue t reward γ hγ0 hγ1 σ s a
      = qsim_main s a
        + γ * (kd s a + γ * pmf_expect (u s a) (fun y => Du y (fun x => kd x (σ x)))).
  Proof.
    unfold qvalue, qsim_main.
    rewrite (ltac:(unfold pair_dev; cring_paths)
              : act_value u reward γ Lu s a - act_value t reward γ Lt s a
                = (act_value u reward γ Lu s a - act_value u reward γ Lt s a) + pd Lt s a).
    rewrite (pair_dev_split t u reward γ Lt Vt s a).
    assert (e : act_value u reward γ Lu s a - act_value u reward γ Lt s a
                = γ * pmf_expect (u s a) (fun y => Lu y - Lt y)).
    { unfold act_value. rewrite pmf_expect_minus. cring_paths. }
    rewrite e, (pmf_expect_ext (u s a) _ _ ltv_sim_split).
    rewrite pmf_expect_plus, pmf_expect_scal. cring_paths.
  Qed.

  (** Lemma 10 in Q-values: within [γd/(1 - γ)] of [qsim_main]. *)
  Theorem qvalue_sim_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall x b, Rabs (kd x b) ≤ d) (s : X) (a : A s)
    : Rabs (qvalue u reward γ hγ0 hγ1 σ s a - qvalue t reward γ hγ0 hγ1 σ s a - qsim_main s a)
      ≤ γ * (d * / (1 - γ)).
  Proof.
    rewrite qvalue_sim_split.
    set (m := qsim_main s a). set (e := kd s a + _).
    rewrite (ltac:(cring_paths) : m + γ * e - m = γ * e). unfold e; clear e m.
    rewrite Rabs_mult, (Rabs_pos_eq _ hγ0). apply (Rmult_le_compat_l _ _ _ hγ0).
    pose proof (pmf_expect_abs_bound (u s a) _ _ (kd_disc_bound hd)) as h1.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite Rabs_mult, (Rabs_pos_eq _ hγ0).
    pose proof (Rmult_le_compat_l _ _ _ hγ0 h1). pose proof (hd s a).
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    assert (e : d * / (1 - γ) = d + γ * (d * / (1 - γ)))
      by (cfield_paths; repeat split; positivity).
    linarith.
  Qed.

End RuleSimulation.

(** * 4. Examples *)

(** A model against itself has no kernel deviation. *)
Example kernel_dev_self `{ua : Univalence} {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (W : X -> R) (s : X) (a : A s) : kernel_dev t t W s a = 0.
Proof. unfold kernel_dev. cring_paths. Qed.

(** So is the main term of lemma 10 in Q-values. *)
Example qsim_main_self `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Finite X} {A : X -> Type}
  `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
  (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (σ : DecRule) (s : X) (a : A s)
  : qsim_main inh t t reward γ hγ0 hγ1 σ s a = 0.
Proof.
  unfold qsim_main.
  rewrite (pmf_expect_ext (t s a) _ (fun _ => 0)).
  - rewrite pmf_expect_const. unfold pair_dev. cring_paths.
  - intros y. rewrite (disc_expect_ext t γ hγ0 hγ1 σ y _ (fun _ => 0)).
    + rewrite disc_expect_const. cring_paths.
    + intros x. unfold pair_dev. cring_paths.
Qed.
