(** The gap of a softmax policy of an MDP to an optimal rule. Take
    rewards in [[0, 1]], start weights [μ > 0] summing to 1, and a
    deterministic rule [σ] on listed actions that is optimal: no listed
    action improves on its value, [Q^σ(x, a) ≤ V^σ(x)]. Then every
    softmax policy's value is at most [V^σ], as any function that no
    listed action improves on bounds the value of every policy on the
    listed actions; so the gap
    [δ(θ) = Σ_s μ(s) (V^σ(s) - V_θ(s))] lies in [[0, 1/(1 - γ)]].
    Example: the gap and the objective add up to the rule's weighted
    value.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the sub-optimality gap of lemma 8 and theorem 4
    (page 6); nothing copied.

    Contents:
    1. Softmax policies below an optimal rule
    2. The gap
    3. Examples

    Layer: MDP.
    Dependencies: SoftmaxGradient, SoftmaxDirection, SoftmaxPolicy,
    BanditSoftmax, StochasticPolicy, BellmanResidual, BellmanPolicy,
    BellmanOptimal, Mdp, Pmf, PmfExpectation; Combinatorics ListSum, ListSumMap,
    FiniteSum, FiniteSumRing; Reals Axioms, Derived, Ring, Order, Inequalities;
    Numbers Linarith; Hierarchy Operations, Notations, Orders, Ring,
    OrderedRing, OrderedField; HoTT Basics, Types, Spaces.List,
    Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.Finite.Fin Spaces.Finite.Finite
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanOptimal
  BellmanResidual StochasticPolicy SoftmaxPolicy BanditSoftmax SoftmaxDirection SoftmaxGradient.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** * 1. Softmax policies below an optimal rule *)

Section Optimal.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).

  Lemma ltv_le_bound (s : X) : Vσ s ≤ / (1 - γ).
  Proof.
    rewrite ltv_disc_expect.
    pose proof (disc_expect_le t γ hγ0 hγ1 σ s _ (fun _ => 1)
                  (fun y => pmf_expect_upper (t y (σ y)) 1 _ (hr1 y (σ y)))) as h.
    rewrite disc_expect_const in h. refine (Rle_rewrite_r _ h). ring_paths.
  Qed.

  (** A function [W] that no listed action improves on bounds the value
      of every policy on the listed actions. *)
  Theorem pol_value_le_super (pol : ListPolicy acts) (W : X -> R)
    (hW : forall x a, InList a (acts x) -> act_value t reward γ W x a ≤ W x) (s : X)
    : pol_value t reward acts pol γ hγ0 hγ1 s ≤ W s.
  Proof.
    pose proof (bellman_residual (pol_kernel t acts pol) (fun s _ _ => pol_reward t reward acts pol s)
                  γ hγ0 hγ1 pol_rule s W) as e.
    assert (k : forall x, pol_bellman t reward acts pol γ W x - W x ≤ 0).
    { intros x. rewrite pol_bellman_expand.
      assert (hs : list_sum (list_map (fun a => lp_weight acts pol x a * W x) (acts x)) = W x).
      { transitivity (W x * list_sum (list_map (lp_weight acts pol x) (acts x))).
        - rewrite <- list_sum_map_mult_l. apply list_sum_map_ext'. intros a. ring_paths.
        - rewrite (lp_sum acts pol x). ring_paths. }
      pose proof (list_sum_map_le_inlist (acts x)
                    (fun a => lp_weight acts pol x a * act_value t reward γ W x a)
                    (fun a => lp_weight acts pol x a * W x)
                    (fun a i => Rmult_le_compat_l _ _ _ (lp_nonneg acts pol x a) (hW x a i))) as h.
      rewrite hs in h. linarith. }
    pose proof (disc_expect_le (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule s _ (fun _ => 0) k) as h.
    rewrite disc_expect_const in h.
    change (bellman_op (pol_kernel t acts pol) (fun s _ _ => pol_reward t reward acts pol s) γ
              pol_rule W) with (pol_bellman t reward acts pol γ W) in e.
    rewrite <- e in h. assert (z : 0 * / (1 - γ) = 0) by ring_paths. rewrite z in h.
    change (pol_value t reward acts pol γ hγ0 hγ1 s - W s ≤ 0) in h.
    set (a1 := pol_value t reward acts pol γ hγ0 hγ1 s) in *. set (a2 := W s) in *.
    clearbody a1 a2. clear e. linarith.
  Qed.


  Context (hopt : forall x a, InList a (acts x) -> act_value t reward γ Vσ x a ≤ Vσ x).

  Theorem softmax_le_optimal (θ : forall s, A s -> R) (s : X)
    : pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1 s ≤ Vσ s.
  Proof. exact (pol_value_le_super (softmax acts ne θ) Vσ hopt s). Qed.

End Optimal.

(** * 2. The gap *)

Section Gap.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ : forall x, 0 < μ x)
    (hμ1 : fsum μ = 1) (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s))
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x).

  Local Notation ι := (/ (1 - γ)).
  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation J := (softmax_objective t reward acts ne γ hγ0 hγ1 μ).
  Local Notation g θ := (softmax_grad t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation G θ := (grad_sq t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation n := (fsum (fun _ : X => 1)).
  Local Notation V θ := (pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1).
  Local Notation Q θ := (pol_q t reward acts (softmax acts ne θ) γ hγ0 hγ1).

  Local Notation hμ0 s := (Rlt_le_incl _ _ (hμ s)).

  (** The gap to [σ] from [μ]. *)
  Definition softmax_gap (θ : forall s, A s -> R) : R := fsum (fun s => μ s * Vσ s) - J θ.

  Lemma softmax_gap_sum (θ : forall s, A s -> R)
    : softmax_gap θ = fsum (fun s => μ s * (Vσ s - V θ s)).
  Proof.
    unfold softmax_gap, softmax_objective.
    rewrite <- fsum_neg, <- fsum_plus. apply fsum_ext. intros s. ring_paths.
  Qed.

  Lemma softmax_gap_bounds (θ : forall s, A s -> R) : 0 ≤ softmax_gap θ /\ softmax_gap θ ≤ ι.
  Proof.
    rewrite softmax_gap_sum. split.
    - apply fsum_nonneg. intros s. apply Rmult_le_pos; [exact (hμ0 s) |].
      pose proof (softmax_le_optimal t reward acts ne γ hγ0 hγ1 σ hopt θ s). linarith.
    - transitivity (fsum (fun s => ι * μ s)).
      + apply fsum_le. intros s.
        pose proof (ltv_le_bound t reward hr1 γ hγ0 hγ1 σ s) as h1.
        pose proof (fst (pol_value_bounds t reward hr0 hr1 acts γ hγ0 hγ1 (softmax acts ne θ) s))
          as h2.
        refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (hμ0 s) (_ : _ ≤ ι))); [ring_paths |].
        set (a1 := Vσ s) in *. set (a2 := V θ s) in *. clearbody a1 a2. linarith.
      + rewrite <- fsum_mult_l, hμ1. refine (Rle_rewrite_r _ (Rle_refl _)). ring_paths.
  Qed.

End Gap.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (σ : DecRule (A := A))
    (θ1 : forall s, A s -> R).

  (** The gap and the objective add up to the optimal rule's weighted
      value. *)
  Example softmax_gap_plus_objective
    : softmax_gap t reward acts ne γ hγ0 hγ1 μ σ θ1
      + softmax_objective t reward acts ne γ hγ0 hγ1 μ θ1
      = fsum (fun s => μ s * ltv t reward σ γ hγ0 hγ1 s).
  Proof. unfold softmax_gap. ring_paths. Qed.

End Examples.
