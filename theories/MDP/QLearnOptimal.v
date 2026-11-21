(** Q-learning converges almost surely to the optimal Q-function. The
    state-action pairs of a finite MDP are merely equivalent to [Fin n],
    and the optimal Q-function is the fixed point of the Bellman operator
    on Q-functions ([MDP/QValues]), so [MDP/QLearnConverge] gives the
    convergence merely, under each of its hypotheses on the step sizes.

    Re-proved from FormalML (QLearn/jaakkola_vector, [qlearn_jaakkola],
    lines 6606-7582 read; the module names no author; IBM's FormalML
    project).
    Changes: the limit the optimal Q-function of [MDP/QValues], a fixed
    point given there, in place of a fixed point taken as a hypothesis;
    the equivalence with [Fin n] merely, so the conclusion merely.
    Against Theorem 2 of Jaakkola, Jordan and Singh (Neural Computation
    6(6), 1994, p. 1190): the reward a bounded function of state, action
    and next state, where the theorem allows random costs of finite
    variance (its condition 3); [γ < 1], where its condition 4 allows
    [γ = 1] when all policies reach a cost-free terminal state.

    Contents:
    1. Convergence to the optimal Q-function
    2. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`qlearn_jaakkola`, lines 6606-7582 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders Subsets RangeSum
  Projective.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra AlmostEverywhere UniformAE.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect QValues QLearnIterates QLearnConverge.

Local Open Scope hierarchy_scope.

(** * 1. Convergence to the optimal Q-function *)

Section Optimal.

  Context `{HasTrChoice 0 nat} {X : Type} `{Finite X} {A : X -> Type}
    `{forall s, Finite (A s)} (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (ns : nat -> {s : X & A s} -> Ω -> X)
    (alpha : nat -> {s : X & A s} -> Ω -> R) (Q0 : {s : X & A s} -> R) (Rm B : R) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) (hB : Rm + γ * B ≤ B)
    (ha : forall k sa z, (0 ≤ alpha k sa z) * (alpha k sa z ≤ 1)).

  Local Notation Qopt := (opt_q inh t reward γ hγ hγ1).

  (** Q-learning converges to the optimal Q-function, merely since the state-action pairs are
      merely equivalent to [Fin n]. *)
  Theorem qlearn_optimal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall sa, cv_infty (sum_range (fun k => alpha k sa z))))
      (Cb : R)
    (hC : forall sa, ae (pmeasure P) (fun z => forall N, sum_range (fun k => alpha k sa z * alpha k sa z) N ≤ Cb))
    : merely (ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh reward γ ns alpha Q0 k sa z) (Qopt sa))).
  Proof.
    refine (Trunc_functor (-1) (fun e => _) (merely_equiv_fin {s : X & A s})).
    exact (qlearn_converges inh t reward γ P F ns alpha Q0 Rm B hγ hγ1 hB ha e Qopt hns ma hind hdist hR hQ0
             hdiv (opt_q_fixed inh t reward γ hγ hγ1) Cb hC).
  Qed.

  (** The same when the sums of [αₜ(s, a)²] converge uniformly almost everywhere. *)
  Theorem qlearn_optimal_uniformly `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hns : forall k sa x, F (S k) (fun z => Build_HProp (ns k sa z = x)))
      (ma : forall sa, IsAdapted F (fun k => alpha k sa))
      (hind : forall k sa x U, F k U -> P (U ⊓ (fun z => Build_HProp (ns k sa z = x)))
                                     = P U * P (fun z => Build_HProp (ns k sa z = x)))
      (hdist : forall k sa x, P (fun z => Build_HProp (ns k sa z = x))
                            = pmf_expect (t sa.1 sa.2) (fun y => point_ind y x))
      (hR : forall s a x, Rabs (reward s a x) ≤ Rm) (hQ0 : forall sa, Rabs (Q0 sa) ≤ B)
      (hdiv : ae (pmeasure P) (fun z => forall sa, cv_infty (sum_range (fun k => alpha k sa z))))
      (L : {s : X & A s} -> Ω -> R)
    (hU : forall sa, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => alpha k sa z * alpha k sa z) m) (L sa))
    : merely (ae (pmeasure P) (fun z => forall sa, Un_cv (fun k => qlearn inh reward γ ns alpha Q0 k sa z) (Qopt sa))).
  Proof.
    refine (Trunc_functor (-1) (fun e => _) (merely_equiv_fin {s : X & A s})).
    exact (qlearn_converges_uniformly inh t reward γ P F ns alpha Q0 Rm B hγ hγ1 hB ha e Qopt hns ma hind hdist hR
             hQ0 hdiv (opt_q_fixed inh t reward γ hγ hγ1) L hU).
  Qed.
End Optimal.

(** * 2. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R).

  (** The limit is a fixed point: here for [γ = 0], where [Q*] is the expected reward. *)
  Example opt_q_fixed_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : bellman_q inh t reward 0 (opt_q inh t reward 0 (Rle_refl 0) Rlt_0_1)
      = opt_q inh t reward 0 (Rle_refl 0) Rlt_0_1
    := opt_q_fixed inh t reward 0 (Rle_refl 0) Rlt_0_1.

End Examples.
