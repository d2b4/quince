(** The Bellman operator of a decision rule. For a decision rule [σ] of
    a Markov decision process with finitely many states and discount
    [0 ≤ γ < 1], the Bellman operator sends a value function [W] to
    [s ↦ (expected one-step reward at s) + γ E[W]], the expectation
    under the transition from [s] by [σ s]. It moves two value functions
    apart by at most [γ] times their sup distance, so it is a
    contraction for Topology/SupMetric's complete metric. The long-term
    value of [σ] is a fixed point of it (Mdp's one-step recursion), so
    it is the only fixed point and the Banach fixed point, and the
    iterates of the operator from any value function converge to
    it uniformly (policy evaluation). The operator is monotone. Example:
    for one state paid [r] at every step it is [W ↦ r + γ W].

    Re-proved from FormalML CertRL/mdp ([bellman_op],
    [is_contraction_bellman_op], [ltv_bellman_eq_ltv],
    [ltv_bellman_op_fixpt], [bellman_op_monotone_le],
    [bellman_op_monotone_ge]; lines 1211-1325; Koundinya Vajjha,
    Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's
    FormalML project).
    Changes: the contraction is section 12's [IsContraction] with the
    constant [γ] itself, a non-strict bound, so upstream's separate case
    [γ = 0] is not needed; the fixed point is Topology/Contraction's
    [banach_fixed_point] rather than upstream's [fixpt] over its own
    fixed-point theory; the convergence of the iterates is stated, which
    upstream leaves inside [fixpt]; one monotonicity lemma for [≤]
    serves for both of upstream's.

    Contents:
    1. The operator
    2. A contraction
    3. The long-term value its fixed point
    4. Monotonicity
    5. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/mdp (`bellman_op`,
    `is_contraction_bellman_op`, `ltv_bellman_eq_ltv`, `ltv_bellman_op_fixpt`,
    `bellman_op_monotone_le`, `bellman_op_monotone_ge`, lines 1211-1325 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1737 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle Dist.
From Quince.Topology Require Import MetricLimit Contraction SupMetric.
From Quince.MDP Require Import Pmf PmfExpectation Mdp.
Local Open Scope hierarchy_scope.

Section Bellman.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  (** * 1. The operator *)

  Definition bellman_op (σ : DecRule (A := A)) (W : X -> R) (s : X) : R
    := step_reward t reward σ s + γ * pmf_expect (t s (σ s)) W.

  (** * 2. A contraction *)

  Lemma bellman_op_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (W W' : X -> R) (s : X)
    : Rdist (bellman_op σ W s) (bellman_op σ W' s) ≤ γ * sup_dist W W'.
  Proof.
    unfold bellman_op.
    assert (e : step_reward t reward σ s + γ * pmf_expect (t s (σ s)) W
                - (step_reward t reward σ s + γ * pmf_expect (t s (σ s)) W')
                = γ * pmf_expect (t s (σ s)) (fun x => W x - W' x)).
    { rewrite pmf_expect_minus. cring_paths. }
    unfold Rdist. rewrite e, Rabs_mult, (Rabs_pos_eq _ hγ0).
    exact (Rmult_le_compat_l _ _ _ hγ0
             (pmf_expect_abs_bound _ _ _ (fun x => coord_le_sup_dist W W' x))).
  Qed.

  Global Instance iscontraction_bellman_op `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) : IsContraction sup_dist γ (bellman_op σ).
  Proof.
    split; [exact hγ0 | exact hγ1 |]. intros W W'. apply sup_dist_le.
    - exact (Rmult_le_pos _ _ hγ0 (sup_dist_nonneg W W')).
    - exact (bellman_op_dist σ W W').
  Qed.

  (** * 3. The long-term value its fixed point *)

  Theorem ltv_bellman `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) (s : X)
    : bellman_op σ (ltv t reward σ γ hγ0 hγ1) s = ltv t reward σ γ hγ0 hγ1 s.
  Proof. exact (ltv_corec t reward σ γ hγ0 hγ1 s)^. Qed.


  Theorem ltv_bellman_fixed `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule)
    : bellman_op σ (ltv t reward σ γ hγ0 hγ1) = ltv t reward σ γ hγ0 hγ1.
  Proof. exact (path_forall _ _ (ltv_bellman σ)). Qed.

  Theorem bellman_fixed_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (W : X -> R) (h : bellman_op σ W = W)
    : W = ltv t reward σ γ hγ0 hγ1.
  Proof. exact (fixed_point_unique sup_dist γ (bellman_op σ) W _ h (ltv_bellman_fixed σ)). Qed.

  Theorem ltv_banach `{lem : ExcludedMiddle} `{ua : Univalence} (σ : DecRule) (W0 : merely (X -> R))
    : (banach_fixed_point sup_dist γ (bellman_op σ) W0).1 = ltv t reward σ γ hγ0 hγ1.
  Proof. exact (bellman_fixed_unique σ _ (banach_fixed_point sup_dist γ (bellman_op σ) W0).2). Qed.

  (** Policy evaluation: the iterates of the operator from any value
      function tend to the long-term value. *)
  Theorem bellman_iter_ltv `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (W0 : X -> R) (e : R) (p : 0 < e)
    : merely {N : nat & forall n, (N <= n)%nat
                -> sup_dist (ltv t reward σ γ hγ0 hγ1) (nat_iter n (bellman_op σ) W0) < e}.
  Proof.
    pose proof (banach_iter_lim sup_dist γ (bellman_op σ) W0) as l.
    rewrite (ltv_banach σ (tr W0)) in l.
    exact (fst (is_lim_sequence_metric_iff sup_dist _ _) l e p).
  Qed.

  (** * 4. Monotonicity *)

  Lemma bellman_op_mono `{ua : Univalence}
      (σ : DecRule) (W W' : X -> R) (h : forall x, W x ≤ W' x) (s : X)
    : bellman_op σ W s ≤ bellman_op σ W' s.
  Proof.
    apply Rplus_le_compat_l. apply (Rmult_le_compat_l _ _ _ hγ0).
    exact (pmf_expect_le _ _ _ h).
  Qed.

End Bellman.

(** * 5. Examples *)

Example bellman_op_constant `{ua : Univalence} (r γ : R) (W : Unit -> R)
  : bellman_op (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r) γ
      (fun _ => tt) W tt
    = r + γ * W tt.
Proof.
  unfold bellman_op, step_reward. rewrite !pmf_expect_ret. reflexivity.
Qed.
