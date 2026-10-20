(** Stochastic policies on a listed support of actions. At every state
    [s] a list [acts s] of actions is fixed; a policy weighs them with
    non-negative weights summing to 1 over the list, so it is a mass
    function on the actions whose expectation of [f] is
    [Σ_{a ∈ acts s} π(a | s) f(a)]. Following the policy is the MDP with
    one action at every state, moving by the mixture
    [s' ~ t(s, a), a ~ π(· | s)] and paid the policy's expected one-step
    reward; its long-term value is the value of the policy. Its Bellman
    operator is the policy's average of the action values, so the value
    satisfies [V(x) = Σ_a π(a | x) Q(x, a)], where the Q-value
    [Q(x, a) = E_{t(x, a)} (r + γ V)] is the action value of
    BellmanOptimal at the policy's value. The weights are given on a
    list rather than on a finite type so that the mass function is built
    from them; a deterministic rule is a policy with one listed action.
    Example: a list of one action with weight 1 makes the policy's
    expectation the value at that action.

    Original, following Sutton, McAllester, Singh and Mansour (2000),
    section 1, and Agarwal, Jiang, Kakade and Sun, *Reinforcement
    Learning: Theory and Algorithms*, chapter 1, for stochastic policies;
    nothing copied.

    Contents:
    1. Mass functions from weights on a list
    2. Policies and their MDP
    3. The value and the Q-values
    4. Examples

    Layer: MDP.
    Dependencies: Mdp, BellmanPolicy, BellmanOptimal, Pmf,
    PmfExpectation; Combinatorics ListSum; Reals Axioms, Ring, Order,
    Inequalities;
    Hierarchy Operations, Notations; HoTT Basics, Types, Spaces.List,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanOptimal.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Mass functions from weights on a list *)

Section ListPmf.

  Context {B : Type} (l : list B) (w : B -> R).

  Definition list_outcomes : list (R * B) := list_map (fun b => (w b, b)) l.

  Lemma list_outcomes_weight : weight_sum list_outcomes = list_sum (list_map w l).
  Proof.
    unfold list_outcomes. induction l as [| b l' IH]; [reflexivity |].
    exact (ap (plus (w b)) IH).
  Qed.

  Lemma list_outcomes_nonneg (hw : forall b, 0 ≤ w b) : for_all nonneg_weight list_outcomes.
  Proof. unfold list_outcomes. induction l as [| b l' IH]; [exact tt | exact (hw b, IH)]. Qed.

  Lemma list_outcomes_expect (f : B -> R)
    : outcome_expect list_outcomes f = list_sum (list_map (fun b => w b * f b) l).
  Proof.
    unfold list_outcomes. induction l as [| b l' IH]; [reflexivity |].
    change (f b * w b + outcome_expect (list_map (fun b => (w b, b)) l') f
            = w b * f b + list_sum (list_map (fun b => w b * f b) l')).
    rewrite IH. ring_paths.
  Qed.

End ListPmf.

Definition list_pmf {B : Type} (l : list B) (w : B -> R) (hw : forall b, 0 ≤ w b)
  (hs : list_sum (list_map w l) = 1)
  : Pmf B
  := Build_Pmf (list_outcomes l w) (list_outcomes_nonneg l w hw) (list_outcomes_weight l w @ hs).

Theorem list_pmf_expect {B : Type} (l : list B) (w : B -> R) (hw : forall b, 0 ≤ w b)
  (hs : list_sum (list_map w l) = 1) (f : B -> R)
  : pmf_expect (list_pmf l w hw hs) f = list_sum (list_map (fun b => w b * f b) l).
Proof. exact (list_outcomes_expect l w f). Qed.

Lemma list_sum_map_minus {B : Type} (l : list B) (f g : B -> R)
  : list_sum (list_map (fun b => f b - g b) l)
    = list_sum (list_map f l) - list_sum (list_map g l).
Proof.
  induction l as [| b l IH]; [change (0 = 0 - 0); ring_paths |].
  change (f b - g b + list_sum (list_map (fun b => f b - g b) l)
          = f b + list_sum (list_map f l) - (g b + list_sum (list_map g l))).
  rewrite IH. ring_paths.
Qed.

Lemma list_sum_map_scal {B : Type} (l : list B) (c : R) (f : B -> R)
  : list_sum (list_map (fun b => c * f b) l) = c * list_sum (list_map f l).
Proof.
  induction l as [| b l IH]; [change (0 = c * 0); ring_paths |].
  change (c * f b + list_sum (list_map (fun b => c * f b) l)
          = c * (f b + list_sum (list_map f l))).
  rewrite IH. ring_paths.
Qed.

Lemma list_sum_map_add {B : Type} (l : list B) (f g : B -> R)
  : list_sum (list_map (fun b => f b + g b) l)
    = list_sum (list_map f l) + list_sum (list_map g l).
Proof.
  induction l as [| b l IH]; [change (0 = 0 + 0); ring_paths |].
  change (f b + g b + list_sum (list_map (fun b => f b + g b) l)
          = f b + list_sum (list_map f l) + (g b + list_sum (list_map g l))).
  rewrite IH. ring_paths.
Qed.

Lemma list_sum_map_ext' {B : Type} (l : list B) (f g : B -> R) (h : forall b, f b = g b)
  : list_sum (list_map f l) = list_sum (list_map g l).
Proof.
  induction l as [| b l IH]; [reflexivity |]. exact (ap011 plus (h b) IH).
Qed.

(** * 2. Policies and their MDP *)

Section Policy.

  Context {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (acts : forall s, list (A s)).

  Record ListPolicy := {
    lp_weight : forall s, A s -> R ;
    lp_nonneg : forall s a, 0 ≤ lp_weight s a ;
    lp_sum : forall s, list_sum (list_map (lp_weight s) (acts s)) = 1 }.

  Context (pol : ListPolicy).

  Definition pol_pmf (s : X) : Pmf (A s) := list_pmf (acts s) (lp_weight pol s) (lp_nonneg pol s) (lp_sum pol s).

  Lemma pol_pmf_expect (s : X) (f : A s -> R)
    : pmf_expect (pol_pmf s) f = list_sum (list_map (fun a => lp_weight pol s a * f a) (acts s)).
  Proof. exact (list_pmf_expect _ _ _ _ f). Qed.

  (** The policy's MDP: one action at every state. *)
  Definition pol_kernel (s : X) (_ : Unit) : Pmf X := pmf_bind (pol_pmf s) (t s).

  Definition pol_reward (s : X) : R := pmf_expect (pol_pmf s) (fun a => pmf_expect (t s a) (reward s a)).

  Definition pol_rule : DecRule (A := fun _ : X => Unit) := fun _ => tt.

  Lemma pol_step_reward (s : X)
    : step_reward pol_kernel (fun s _ _ => pol_reward s) pol_rule s = pol_reward s.
  Proof. exact (pmf_expect_const _ _). Qed.

  Lemma pol_kernel_expect (s : X) (f : X -> R)
    : pmf_expect (pol_kernel s tt) f
      = list_sum (list_map (fun a => lp_weight pol s a * pmf_expect (t s a) f) (acts s)).
  Proof. unfold pol_kernel. rewrite pmf_expect_bind. exact (pol_pmf_expect s _). Qed.

  (** * 3. The value and the Q-values *)

  Context `{Finite X} (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Definition pol_value : X -> R
    := ltv pol_kernel (fun s _ _ => pol_reward s) pol_rule γ hγ0 hγ1.

  Definition pol_bellman (W : X -> R) (s : X) : R
    := bellman_op pol_kernel (fun s _ _ => pol_reward s) γ pol_rule W s.

  Definition pol_q (x : X) (a : A x) : R := act_value t reward γ pol_value x a.

  (** The policy's Bellman operator averages the action values. *)
  Lemma pol_bellman_expand (W : X -> R) (x : X)
    : pol_bellman W x
      = list_sum (list_map (fun a => lp_weight pol x a * act_value t reward γ W x a) (acts x)).
  Proof.
    unfold pol_bellman, bellman_op. rewrite pol_step_reward, pol_kernel_expect.
    unfold pol_reward. rewrite pol_pmf_expect, <- list_sum_map_scal, <- list_sum_map_add.
    apply list_sum_map_ext'. intros a. unfold act_value. ring_paths.
  Qed.

  Theorem pol_value_bellman (x : X)
    : pol_value x = list_sum (list_map (fun a => lp_weight pol x a * pol_q x a) (acts x)).
  Proof.
    refine ((ltv_bellman pol_kernel (fun s _ _ => pol_reward s) γ hγ0 hγ1 pol_rule x)^ @ _).
    exact (pol_bellman_expand pol_value x).
  Qed.

End Policy.

(** * 4. Examples *)

Example list_pmf_one {B : Type} (b : B) (f : B -> R)
  : pmf_expect (list_pmf (b :: nil) (fun _ => 1) (fun _ => Rlt_le_incl _ _ Rlt_0_1)
                  (Rplus_0_r 1)) f
    = 1 * f b + 0.
Proof. exact (list_pmf_expect _ _ _ _ f). Qed.
