(** The optimal Bellman operator. For a Markov decision process with
    finitely many states, finitely many and merely at least one action
    at each state, and discount [0 ≤ γ < 1], the value of action [a] at
    [s] against a value function [W] is
    [(expected one-step reward of a) + γ E[W]] under the transition from
    [s] by [a], and the optimal Bellman operator takes its maximum over
    the actions (Analysis/FiniteArgmax's [amax]). It is above the
    Bellman operator of every decision rule, monotone, and a
    γ-contraction for Topology/SupMetric's complete metric, so it has
    one fixed point, the optimal value, and value
    iteration (iterating the operator from any value function)
    converges to it uniformly. Example: with one state and one action
    paid [r] it is [W ↦ r + γ W].

    Re-proved from FormalML CertRL/mdp ([bellman_max_op],
    [bellman_max_op_monotone_le], [bellman_max_op_monotone_ge],
    [bellman_op_bellman_max_le], [is_contraction_bellman_max_op];
    lines 1326-1452; Koundinya Vajjha, Avraham Shinnar, Barry Trager,
    Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the maximum over the actions is [amax] on a merely inhabited
    finite type rather than [Max_] over a chosen list; the contraction
    bound comes from [amax_dist], so upstream's comparison of maxima
    over lists is not needed; the optimal value is
    Topology/Contraction's [banach_fixed_point], and the convergence of
    value iteration is stated.

    Contents:
    1. Action values and the operator
    2. A monotone contraction
    3. The optimal value and value iteration
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/mdp (`bellman_max_op`,
    `bellman_max_op_monotone_le`, `bellman_max_op_monotone_ge`,
    `bellman_op_bellman_max_le`, `is_contraction_bellman_max_op`, lines
    1326-1452 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1737
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle Dist.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Topology Require Import MetricLimit Contraction SupMetric.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy.
Local Open Scope hierarchy_scope.

Section Optimal.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  (** * 1. Action values and the operator *)

  Definition act_value (W : X -> R) (s : X) (a : A s) : R
    := pmf_expect (t s a) (reward s a) + γ * pmf_expect (t s a) W.

  Definition bellman_max_op `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : X -> R) (s : X) : R := amax (act_value W s) (inh s).

  (** The operator of a rule takes the value of the rule's action. *)
  Lemma bellman_op_act_value (σ : DecRule) (W : X -> R) (s : X)
    : bellman_op t reward γ σ W s = act_value W s (σ s).
  Proof. reflexivity. Qed.

  Lemma bellman_op_le_max `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (W : X -> R) (s : X)
    : bellman_op t reward γ σ W s ≤ bellman_max_op W s.
  Proof. exact (amax_ge (act_value W s) (inh s) (σ s)). Qed.

  (** * 2. A monotone contraction *)

  Lemma bellman_max_op_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (W W' : X -> R) (h : forall x, W x ≤ W' x) (s : X)
    : bellman_max_op W s ≤ bellman_max_op W' s.
  Proof.
    apply amax_mono. intros a. apply Rplus_le_compat_l.
    exact (Rmult_le_compat_l _ _ _ hγ0 (pmf_expect_le _ _ _ h)).
  Qed.

  Lemma act_value_dist `{lem : ExcludedMiddle} `{ua : Univalence} (W W' : X -> R) (s : X) (a : A s)
    : Rdist (act_value W s a) (act_value W' s a) ≤ γ * sup_dist W W'.
  Proof.
    unfold act_value.
    assert (e : pmf_expect (t s a) (reward s a) + γ * pmf_expect (t s a) W
                - (pmf_expect (t s a) (reward s a) + γ * pmf_expect (t s a) W')
                = γ * pmf_expect (t s a) (fun x => W x - W' x)).
    { rewrite pmf_expect_minus. cring_paths. }
    unfold Rdist. rewrite e, Rabs_mult, (Rabs_pos_eq _ hγ0).
    exact (Rmult_le_compat_l _ _ _ hγ0
             (pmf_expect_abs_bound _ _ _ (fun x => coord_le_sup_dist W W' x))).
  Qed.

  Global Instance iscontraction_bellman_max_op `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsContraction sup_dist γ bellman_max_op.
  Proof.
    split; [exact hγ0 | exact hγ1 |]. intros W W'. apply sup_dist_le.
    - exact (Rmult_le_pos _ _ hγ0 (sup_dist_nonneg W W')).
    - intros s. exact (amax_dist _ _ (inh s) _ (act_value_dist W W' s)).
  Qed.

  (** * 3. The optimal value and value iteration *)


  Definition opt_value `{lem : ExcludedMiddle} `{ua : Univalence} : X -> R
    := (banach_fixed_point sup_dist γ bellman_max_op (tr (fun _ => 0))).1.

  Theorem opt_value_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      : bellman_max_op opt_value = opt_value.
  Proof. exact (banach_fixed_point sup_dist γ bellman_max_op (tr (fun _ => 0))).2. Qed.

  Theorem opt_value_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : X -> R) (h : bellman_max_op W = W) : W = opt_value.
  Proof. exact (fixed_point_unique sup_dist γ bellman_max_op W _ h opt_value_fixed). Qed.

  Theorem value_iteration `{lem : ExcludedMiddle} `{ua : Univalence}
      (W0 : X -> R) (e : R) (p : 0 < e)
    : merely {N : nat & forall n, (N <= n)%nat
                -> sup_dist opt_value (nat_iter n bellman_max_op W0) < e}.
  Proof.
    pose proof (banach_iter_lim sup_dist γ bellman_max_op W0) as l.
    rewrite (opt_value_unique _ (banach_fixed_point sup_dist γ bellman_max_op (tr W0)).2) in l.
    exact (fst (is_lim_sequence_metric_iff sup_dist _ _) l e p).
  Qed.

End Optimal.

(** * 4. Examples *)

Example bellman_max_op_constant `{lem : ExcludedMiddle} `{ua : Univalence} (r γ : R) (W : Unit -> R)
  : bellman_max_op (A := fun _ : Unit => Unit) (fun _ => tr tt) (fun _ _ => pmf_ret tt)
      (fun _ _ _ => r) γ W tt
    = r + γ * W tt.
Proof.
  unfold bellman_max_op. rewrite (amax_at _ _ tt (fun 'tt => Rle_refl _)).
  unfold act_value. rewrite !pmf_expect_ret. reflexivity.
Qed.
