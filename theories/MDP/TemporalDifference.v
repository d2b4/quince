(** Tabular TD(0) policy evaluation converges almost surely to the
    value of the policy. At step [k] the estimate [Vₖ] moves at each
    state [s] towards the sampled target [r(s, σ s, s') + γ Vₖ(s')] by
    the step size [αₖ(s)], where [s'] is a next state drawn from
    [t(s, σ s)]. These are the Q-learning iterates of the MDP whose one
    action at each state is the rule's, so [MDP/QLearnConverge] gives
    convergence to a fixed point of that MDP's Bellman operator on
    Q-functions; the long-term value of [σ] is one, by
    [MDP/BellmanPolicy].

    Original, following Jaakkola, Jordan and Singh, Neural Computation
    6(6), 1994, the section on TD(λ) (p. 8 of the authors' copy), where
    TD(λ) converges to the same predictions as Q-learning with one
    action at each state; here TD(0) is that Q-learning; nothing
    copied. As in [MDP/QLearnIterates], a next
    state is sampled at every state at every step, and a state not
    updated has step size 0.

    Contents:
    1. The iterates, as Q-learning on the rule's one-action MDP
    2. The value a fixed point of that MDP's Bellman operator
    3. Convergence
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders Subsets RangeSum
  Projective CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Analysis Require Import Sequences ProductDivergent FiniteArgmax.
From Quince.Measure Require Import SigmaAlgebra AlmostEverywhere UniformAE.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect Mdp BellmanOptimal BellmanPolicy QValues
  QLearnIterates QLearnConverge.

Local Open Scope hierarchy_scope.

(** * 1. The iterates *)

Section Iterates.

  Context {X : Type} `{Finite X} {A : X -> Type} (σ : forall s, A s)
    (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} (ns : nat -> X -> Ω -> X) (alpha : nat -> X -> Ω -> R) (V0 : X -> R).

  Fixpoint td (k : nat) : X -> Ω -> R
    := match k with
       | 0%nat => fun s _ => V0 s
       | S k => fun s z => (1 - alpha k s z) * td k s z
                           + alpha k s z * (reward s (σ s) (ns k s z) + γ * td k (ns k s z) z)
       end.

  (** The rule's MDP: one action at each state. *)
  Local Notation inh1 := (fun _ : X => tr tt : merely Unit).
  Local Notation reward1 := (fun s (_ : Unit) => reward s (σ s)).

  Lemma qmax_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : {s : X & Unit} -> R) (x : X) : qmax inh1 Q x = Q (x; tt).
  Proof. exact (amax_at (fun a => Q (x; a)) (tr tt) tt (fun a => match a with tt => Rle_refl _ end)). Qed.

  Theorem td_qlearn `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (s : X) (z : Ω)
    : td k s z = qlearn inh1 reward1 γ (fun k sa => ns k sa.1) (fun k sa => alpha k sa.1)
                   (fun sa => V0 sa.1) k (s; tt) z.
  Proof.
    revert s. induction k as [|k IH]; intro s.
    - reflexivity.
    - cbn. unfold qtarget. rewrite qmax_unit. cbn. rewrite !IH. reflexivity.
  Qed.

End Iterates.

(** * 2. The value a fixed point *)

Section Value.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (σ : forall s, A s) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation inh1 := (fun _ : X => tr tt : merely Unit).
  Local Notation t1 := (fun s (_ : Unit) => t s (σ s)).
  Local Notation reward1 := (fun s (_ : Unit) => reward s (σ s)).
  Local Notation V := (ltv t reward σ γ hγ0 hγ1).

  (** The value of [σ], at every action of the rule's MDP, is a fixed point of its Bellman
      operator on Q-functions. *)
  Theorem ltv_bellman_q_unit `{lem : ExcludedMiddle} `{ua : Univalence}
    : bellman_q inh1 t1 reward1 γ (fun sa => V sa.1) = (fun sa => V sa.1).
  Proof.
    apply path_forall. intros [s []]. unfold bellman_q, act_value. cbn.
    rewrite (path_forall _ _ (qmax_unit (fun sa : {_ : X & Unit} => V sa.1))).
    exact (ltv_bellman t reward γ hγ0 hγ1 σ s).
  Qed.

End Value.

(** * 3. Convergence *)

Section Converge.

  Context `{HasTrChoice 0 nat} {X : Type} `{Finite X}
    {A : X -> Type} (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (σ : forall s, A s) (γ : R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (ns : nat -> X -> Ω -> X) (alpha : nat -> X -> Ω -> R) (V0 : X -> R)
    (Rm B : R) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hB : Rm + γ * B ≤ B)
    (ha : forall k s z, (0 ≤ alpha k s z) * (alpha k s z ≤ 1)).

  Local Notation inh1 := (fun _ : X => tr tt : merely Unit).
  Local Notation t1 := (fun s (_ : Unit) => t s (σ s)).
  Local Notation reward1 := (fun s (_ : Unit) => reward s (σ s)).
  Local Notation V := (ltv t reward σ γ hγ hγ1).

  Local Definition hdiv1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (hdiv : ae (pmeasure P) (fun z => forall s, cv_infty (sum_range (fun k => alpha k s z))))
    : ae (pmeasure P) (fun z => forall sa : {_ : X & Unit}, cv_infty (sum_range (fun k => alpha k sa.1 z)))
    := ae_mono _ _ _ (fun z h sa => h sa.1) hdiv.

  (** From convergence of the Q-learning iterates at the actions [tt]. *)
  Local Definition td_of_qlearn `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh1 reward1 γ
            (fun k sa => ns k sa.1) (fun k sa => alpha k sa.1) (fun sa => V0 sa.1) k sa z) (V sa.1)))
    : ae (pmeasure P) (fun z => forall s, Un_cv (fun k => td σ reward γ ns alpha V0 k s z) (V s))
    := ae_mono _ _ _ (fun z h s => transport (fun f => Un_cv f (V s))
                                   (path_forall _ _ (fun k => (td_qlearn σ reward γ ns alpha V0 k s z)^))
                                   (h (s; tt))) h.

  (** TD(0) converges almost surely to the value of [σ] when the sums of [αₜ(s)²] are bounded
      almost surely; merely, since the states are merely equivalent to [Fin n]. *)
  Theorem td_converges `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k s x, F (S k) (fun z => Build_HProp (ns k s z = x)))
      (ma : forall s, IsAdapted F (fun k => alpha k s))
      (hind : forall k s x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k s z = x)))
                                    = P U * P (fun z => Build_HProp (ns k s z = x)))
      (hdist : forall k s x, P (fun z => Build_HProp (ns k s z = x))
                           = pmf_expect (t s (σ s)) (fun y => point_ind y x))
      (hR : forall s x, Rabs (reward s (σ s) x) ≤ Rm) (hV0 : forall s, Rabs (V0 s) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall s, cv_infty (sum_range (fun k => alpha k s z))))
      (Cb : R)
    (hC : forall s, ae (pmeasure P) (fun z => forall N, sum_range (fun k => alpha k s z * alpha k s z) N ≤ Cb))
    : merely (ae (pmeasure P) (fun z => forall s, Un_cv (fun k => td σ reward γ ns alpha V0 k s z) (V s))).
  Proof.
    refine (Trunc_functor (-1) (fun e => td_of_qlearn _) (merely_equiv_fin {_ : X & Unit})).
    exact (qlearn_converges inh1 t1 reward1 γ P F _ _ _ Rm B
             hγ hγ1 hB (fun k sa z => ha k sa.1 z) e _
             (fun k sa x => hns k sa.1 x) (fun sa => ma sa.1) (fun k sa x U => hind k sa.1 x U) (fun k sa x => hdist k sa.1 x) (fun s _ x => hR s x) (fun sa => hV0 sa.1)
             (hdiv1 hdiv) (ltv_bellman_q_unit t reward σ γ hγ hγ1) Cb (fun sa => hC sa.1)).
  Qed.

  (** The same when the sums of [αₜ(s)²] converge uniformly almost everywhere. *)
  Theorem td_converges_uniformly `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k s x, F (S k) (fun z => Build_HProp (ns k s z = x)))
      (ma : forall s, IsAdapted F (fun k => alpha k s))
      (hind : forall k s x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k s z = x)))
                                    = P U * P (fun z => Build_HProp (ns k s z = x)))
      (hdist : forall k s x, P (fun z => Build_HProp (ns k s z = x))
                           = pmf_expect (t s (σ s)) (fun y => point_ind y x))
      (hR : forall s x, Rabs (reward s (σ s) x) ≤ Rm) (hV0 : forall s, Rabs (V0 s) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall s, cv_infty (sum_range (fun k => alpha k s z))))
      (L : X -> Ω -> R)
    (hU : forall s, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => alpha k s z * alpha k s z) m) (L s))
    : merely (ae (pmeasure P) (fun z => forall s, Un_cv (fun k => td σ reward γ ns alpha V0 k s z) (V s))).
  Proof.
    refine (Trunc_functor (-1) (fun e => td_of_qlearn _) (merely_equiv_fin {_ : X & Unit})).
    exact (qlearn_converges_uniformly inh1 t1 reward1 γ P F _ _ _ Rm
             B hγ hγ1 hB (fun k sa z => ha k sa.1 z)
             e _ (fun k sa x => hns k sa.1 x) (fun sa => ma sa.1) (fun k sa x U => hind k sa.1 x U) (fun k sa x => hdist k sa.1 x) (fun s _ x => hR s x) (fun sa => hV0 sa.1)
             (hdiv1 hdiv) (ltv_bellman_q_unit t reward σ γ hγ hγ1) (fun sa => L sa.1) (fun sa => hU sa.1)).
  Qed.

End Converge.

(** * 4. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} {A : X -> Type} (σ : forall s, A s)
    (reward : forall s, A s -> X -> R) (γ : R)
    {Ω : Type} (ns : nat -> X -> Ω -> X) (alpha : nat -> X -> Ω -> R) (V0 : X -> R).

  (** The first step, by computation. *)
  Example td_one (s : X) (z : Ω)
    : td σ reward γ ns alpha V0 1 s z
      = (1 - alpha 0%nat s z) * V0 s + alpha 0%nat s z * (reward s (σ s) (ns 0%nat s z) + γ * V0 (ns 0%nat s z))
    := idpath.

  (** With step size 0 at every step, the estimate stays at [V0]. *)
  Example td_zero_steps `{ua : Univalence} (k : nat) (s : X) (z : Ω)
    : td σ reward γ ns (fun _ _ _ => 0) V0 k s z = V0 s.
  Proof.
    revert s. induction k as [|k IH]; intro s.
    - reflexivity.
    - cbn. rewrite IH. cring_paths.
  Qed.

End Examples.
