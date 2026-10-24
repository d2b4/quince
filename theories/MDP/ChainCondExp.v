(** The Markov property of a chain as a conditional expectation. For
    the chain of [MDP/ChainProcess], the integral of [f(sₙ₊ₖ)] over a
    set [U] of the past [Fₖ] is [Σ_y f(y) P(U ∩ {sₙ₊ₖ = y})], which is
    [Σ_x (Pⁿ f)(x) P(U ∩ {sₖ = x})], the integral of [(Pⁿ f)(sₖ)] over
    [U]. A function of the state at time [k] is [Fₖ]-measurable and
    bounded, so in [L²], and an element of [L²] whose integrals over the
    sets of [Fₖ] are those of [u] is the conditional expectation of [u]
    ([Measure/CondExpSets]). So [E[f(sₙ₊ₖ) | Fₖ] = (Pⁿ f)(sₖ)], and for
    [n = 1] and [f] the indicator of [y],
    [P(sₖ₊₁ = y | Fₖ) = t(sₖ)(y)].

    Original, following D. Williams, *Probability with Martingales*,
    chapter 9, for conditional expectation by its integrals over the
    sets of the past; nothing copied.

    Contents:
    1. A function of the state in L²
    2. Conditional expectation
    3. Examples

    Layer: MDP.
    Dependencies: ChainProcess, ChainMixing, StationaryNorm,
    FiniteSelect, PmfSelect, Pmf, DvoretzkyL2; Probability Filtration,
    LebesgueExpectation, ProbabilityMeasure, FiniteSpace; Measure
    CondExpSets, CondExpPosExists, CondExpPos, CondExpL2, L2Sub,
    L2Hilbert, LpSpace, LpIntegrable, MeasurableSelect, IndicatorReal,
    MeasurableReal, Measure, ExtendedSeries, ExtendedReal, Borel,
    MeasurableMap, SigmaAlgebra; Combinatorics FiniteSum, FiniteSumRing,
    FiniteTypes; Reals Axioms, Order, Abs; Hierarchy Operations,
    Notations, Orders, HPropLattice, Subsets, Projective, FinInduction,
    FinNat, FinSeq, FinSets; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Order Abs.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure MeasurableReal
  IndicatorReal MeasurableSelect LpIntegrable LpSpace L2Hilbert L2Sub CondExpL2 CondExpPos CondExpPosExists
  CondExpSets.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration FiniteSpace.
From Quince.MDP Require Import Pmf PmfSelect FiniteSelect StationaryNorm ChainMixing ChainProcess
  DvoretzkyL2.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExp.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Finite X}
    (t : X -> Pmf X).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F} (s : nat -> Ω -> X)
    (hs : forall k x, F k (chain_event s k x))
    (hmk : forall k x y U, F k U
           -> P (U ⊓ chain_event s k x ⊓ chain_event s (S k) y)
              = P (U ⊓ chain_event s k x) * chain_prob t x y).

  Local Notation mu := (pmeasure P).

  (** * 1. A function of the state in L² *)

  Lemma chain_measurable (j : nat) (f : X -> R) : @IsMeasurableMap Ω R (F j) _ (fun z => f (s j z)).
  Proof.
    exact (@measurable_select _ _ Ω (F j) (filtration_sigma j) X _ (s j) (hs j) (fun x _ => f x)
             (fun x => @measurable_real_const _ _ Ω (F j) (filtration_sigma j) (f x))).
  Qed.

  Lemma chain_abs_le (j : nat) (f : X -> R) (z : Ω) : Rabs (f (s j z)) ≤ fsum (fun x => Rabs (f x)).
  Proof. exact (fsum_term_le (fun x => Rabs (f x)) (fun x => Rabs_pos _) (s j z)). Qed.

  Global Instance islp_chain (j : nat) (f : X -> R) : IsLp mu 2 (fun z => f (s j z)).
  Proof.
    exact (@islp_bounded _ _ Ω _ _ mu _ (fun U => of_real_ne_infty (P U)) (fun z => f (s j z))
             (measurable_of_sub _ (filtration_sub j) _ (chain_measurable j f))
             (fsum (fun x => Rabs (f x))) (fsum_nonneg _ (fun x => Rabs_pos _)) (chain_abs_le j f)).
  Qed.

  (** [f(sⱼ)] as an element of [L²]. *)
  Definition chain_l2 (j : nat) (f : X -> R) : Lp mu 2 := l2_class mu (fun z => f (s j z)).

  (** * 2. Conditional expectation *)

  (** The Markov property: [E[f(sₙ₊ₖ) | Fₖ] = (Pⁿ f)(sₖ)]. *)
  Theorem chain_cond_exp (n k : nat) (f : X -> R)
    : cond_exp mu (F k) (filtration_sigma k) (filtration_sub k) (chain_l2 (n + k) f)
      = chain_l2 k (chain_iter t n f).
  Proof.
    apply (cond_exp_unique_sets mu (fun U => of_real_ne_infty (P U)) (F k) (filtration_sigma k)
             (filtration_sub k)).
    - exact (snd (l2_sub_iff mu (F k) _)
               (tr (Build_LpFun mu 2 _ (islp_chain k (chain_iter t n f)); (chain_measurable k _, idpath)))).
    - intros A a. pose proof (filtration_sub k A a) as mA.
      change (expectation P (fun z => chain_iter t n f (s k z) * rind A z)
              = expectation P (fun z => f (s (n + k) z) * rind A z)).
      rewrite (chain_expect_sets P F s hs k _ A mA), (chain_expect_sets P F s hs (n + k) f A mA).
      exact (chain_iter_sets t P F s hs hmk n k f A a)^.
  Qed.

  (** One step: [P(sₖ₊₁ = y | Fₖ) = t(sₖ)(y)]. *)
  Corollary chain_cond_prob (k : nat) (y : X)
    : cond_exp mu (F k) (filtration_sigma k) (filtration_sub k) (chain_l2 (S k) (fun z => point_ind z y))
      = chain_l2 k (fun x => chain_prob t x y).
  Proof. exact (chain_cond_exp 1 k (fun z => point_ind z y)). Qed.

End CondExp.

(** * 3. Examples *)

Section Examples.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Finite X}
    {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F} (s : nat -> Ω -> X)
    (hs : forall k x, F k (chain_event s k x)).

  Example chain_l2_at (j : nat) (f : X -> R)
    : chain_l2 P F s hs j f
      = lp_class (pmeasure P) 2 (Build_LpFun (pmeasure P) 2 (fun z => f (s j z)) (islp_chain P F s hs j f))
    := idpath.

End Examples.
