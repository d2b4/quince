(** The performance difference lemma and the simulation lemma. The
    advantage of an action [a] at [s] over a decision rule [σ] is its
    Q-value less the value of [σ] at [s]. The performance difference
    lemma: the value of a second rule [σ'] less the value of [σ] is the
    discounted expectation, along [σ'] from [s], of the advantage over
    [σ] of the action [σ'] takes; scaled by [1 - γ], the expectation of
    that advantage under the occupancy measure of [σ']. So the gap is at
    most the largest such advantage over [1 - γ], and [σ'] is at least
    as good as [σ] where no advantage is negative. The simulation lemma
    compares one rule under two transition kernels [t] and [t'] with the
    same reward: the value under [t'] less the value under [t] is the
    discounted expectation, along the rule under [t'], of the gap
    between the one-step backups of the value under [t]. When the reward
    is at most [ρ] and the two kernels' expectations of every function
    bounded by [B] differ by at most [ε B] (an [ℓ¹] distance [ε]), the
    values differ by at most [ε ρ / (1 - γ)²]. Both are instances of
    BellmanResidual's identity: the value less any function is the
    discounted sum of its Bellman residual. Example: a rule's advantage
    at its own action is 0, so its performance difference from itself
    is 0.

    Original, following Kakade and Langford (2002), lemma 6.1, and
    Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and
    Algorithms*, chapters 1 and 2 (the performance difference and
    simulation lemmas); nothing copied. Lemma 6.1 is stated for
    stochastic policies and a start distribution [μ], with values
    normalised by [1 - γ]; here both rules are deterministic decision
    rules and the start is one state [s], the case of a point mass [μ],
    with values not normalised. The reward here depends on the
    next state, so the backups differ in their reward term as well, and
    the bound has [ρ / (1 - γ)] where the reward on state-action pairs
    gives [γ ρ / (1 - γ)].

    Contents:
    1. Advantages
    2. The performance difference lemma
    3. The simulation lemma
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy QValues BellmanResidual.
Local Open Scope hierarchy_scope.

Section PerformanceDifference.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation V σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation D σ := (disc_expect t γ hγ0 hγ1 σ).

  (** * 1. Advantages *)

  Definition advantage `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule (A := A)) (s : X) (a : A s) : R
    := qvalue t reward γ hγ0 hγ1 σ s a - V σ s.

  Lemma advantage_self `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (s : X) : advantage σ s (σ s) = 0.
  Proof. unfold advantage. rewrite <- ltv_qvalue. cring_paths. Qed.

  (** The advantage of [σ' s] is the residual of [σ]'s value under the
      Bellman operator of [σ']. *)
  Lemma advantage_residual `{lem : ExcludedMiddle} `{ua : Univalence} (σ σ' : DecRule) (s : X)
    : advantage σ s (σ' s) = bellman_op t reward γ σ' (V σ) s - V σ s.
  Proof. reflexivity. Qed.

  (** * 2. The performance difference lemma *)

  Theorem performance_difference `{lem : ExcludedMiddle} `{ua : Univalence} (σ σ' : DecRule) (s : X)
    : V σ' s - V σ s = D σ' s (fun x => advantage σ x (σ' x)).
  Proof.
    refine (bellman_residual t reward γ hγ0 hγ1 σ' s (V σ) @ _).
    apply disc_expect_ext. intros x. exact (advantage_residual σ σ' x)^.
  Qed.

  Corollary performance_difference_occ `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ σ' : DecRule) (s : X)
    : (1 - γ) * (V σ' s - V σ s) = occ_expect t γ hγ0 hγ1 σ' s (fun x => advantage σ x (σ' x)).
  Proof. exact (ap (fun y => (1 - γ) * y) (performance_difference σ σ' s)). Qed.

  Corollary performance_difference_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ σ' : DecRule) (B : R)
    (h : forall x, Rabs (advantage σ x (σ' x)) ≤ B) (s : X)
    : Rabs (V σ' s - V σ s) ≤ B * / (1 - γ).
  Proof. rewrite performance_difference. exact (disc_expect_abs_bound t γ hγ0 hγ1 σ' s _ B h). Qed.

  Corollary performance_difference_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ σ' : DecRule)
    (h : forall x, 0 ≤ advantage σ x (σ' x)) (s : X)
    : V σ s ≤ V σ' s.
  Proof.
    pose proof (disc_expect_le t γ hγ0 hγ1 σ' s (fun _ => 0) _ h) as l.
    rewrite disc_expect_const, <- performance_difference in l.
    assert (e : 0 * / (1 - γ) = 0) by cring_paths. rewrite e in l. linarith.
  Qed.

End PerformanceDifference.

(** * 3. The simulation lemma *)

Section Simulation.

  Context {X : Type} `{Finite X} {A : X -> Type} (t t' : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation V' := (ltv t' reward σ γ hγ0 hγ1).

  (** The one-step backup of [V] at [s] under a kernel [u]. *)
  Definition backup `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : forall s, A s -> Pmf X) (s : X) : R
    := pmf_expect (u s (σ s)) (fun y => reward s (σ s) y + γ * V y).

  Lemma backup_bellman `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : forall s, A s -> Pmf X) (s : X)
    : backup u s = bellman_op u reward γ σ V s.
  Proof.
    unfold backup, bellman_op, step_reward. rewrite pmf_expect_plus, pmf_expect_scal.
    reflexivity.
  Qed.

  Theorem simulation `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : V' s - V s = disc_expect t' γ hγ0 hγ1 σ s (fun x => backup t' x - backup t x).
  Proof.
    refine (bellman_residual t' reward γ hγ0 hγ1 σ s V @ _).
    apply disc_expect_ext. intros x.
    rewrite backup_bellman, backup_bellman, ltv_bellman. reflexivity.
  Qed.

  Context (ρ ε : R).

  Lemma ltv_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X) : Rabs (V s) ≤ ρ * / (1 - γ).
  Proof.
    rewrite ltv_disc_expect. apply disc_expect_abs_bound. intros x.
    exact (pmf_expect_abs_bound _ _ _ (hρ x (σ x))).
  Qed.

  Lemma backup_target_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s y : X)
    : Rabs (reward s (σ s) y + γ * V y) ≤ ρ * / (1 - γ).
  Proof.
    assert (hp : 0 < 1 - γ) by linarith. pose proof (Rinv_l _ (Rlt_neq _ hp)) as e.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite Rabs_mult, (Rabs_pos_eq _ hγ0).
    pose proof (hρ s (σ s) y) as l0.
    pose proof (Rmult_le_compat_l _ _ _ hγ0 (ltv_abs_bound hρ y)) as l1.
    assert (q : ρ * / (1 - γ) = ρ + γ * (ρ * / (1 - γ))).
    { set (u := / (1 - γ)) in *. refine (_ @ ap (fun z => ρ * z + γ * (ρ * u)) e @ _); cring_paths. }
    rewrite q. exact (Rplus_le_compat _ _ _ _ l0 l1).
  Qed.

  Theorem simulation_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (hmodel : forall s a (f : X -> R) (B : R), (forall y, Rabs (f y) ≤ B)
              -> Rabs (pmf_expect (t' s a) f - pmf_expect (t s a) f) ≤ ε * B)
      (s : X) : Rabs (V' s - V s) ≤ ε * (ρ * / (1 - γ)) * / (1 - γ).
  Proof.
    rewrite simulation. apply disc_expect_abs_bound. intros x.
    exact (hmodel x (σ x) _ _ (backup_target_bound hρ x)).
  Qed.

End Simulation.

(** * 4. Examples *)

Example performance_difference_self `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} {A : X -> Type}
  (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1) (σ : DecRule (A := A)) (s : X)
  : disc_expect t γ hγ0 hγ1 σ s (fun x => advantage t reward γ hγ0 hγ1 σ x (σ x)) = 0.
Proof.
  refine ((performance_difference t reward γ hγ0 hγ1 σ σ s)^ @ _). cring_paths.
Qed.

(** One model against itself: the simulation gap is 0. *)
Example simulation_self `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} {A : X -> Type}
  (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1) (σ : DecRule (A := A)) (s : X)
  : disc_expect t γ hγ0 hγ1 σ s (fun x => backup t reward γ hγ0 hγ1 σ t x
                                          - backup t reward γ hγ0 hγ1 σ t x) = 0.
Proof. refine ((simulation t t reward γ hγ0 hγ1 σ s)^ @ _). cring_paths. Qed.
