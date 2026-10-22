(** Independence of a block of an independent sequence from the next
    term, for the σ-algebra the block generates. Let [f] be an
    independent sequence of random variables. The intersections
    [f 0⁻¹(A 0) ∩ ... ∩ f (n-1)⁻¹(A (n-1))] over Borel sets [A k] form a
    π-system, and on it the finite measures [U ↦ P (U ∩ W)] and
    [U ↦ P W · P U] agree for every [W = f n⁻¹(B)], by mutual
    independence; so they agree on the σ-algebra it generates
    ([Measure/MeasureUnique]), for which every [f k] with [k < n] is
    measurable.

    The generated σ-algebra is read below the σ-algebra of [X] here:
    independence is taken at a universe of Borel sets below the one
    [X]'s measurable maps use, while measurability for the generated
    σ-algebra extends from rays to Borel sets only at a universe above
    it. Dynkin's theorem at every universe ([measure_unique_choice])
    needs countable choice for sets, so this file takes
    [HasTrChoice 0 nat] as a section hypothesis. Expectations of
    products need none of this (IndependentBlock).

    Original; Durrett, *Probability: Theory and Examples*, Theorems
    2.1.7 and 2.1.12 (the π-λ route to grouping independent variables),
    for the statements.

    Contents:
    1. Blocks of an independent sequence
    2. The block is independent of the next term
    3. Measurability for the block's σ-algebra

    Layer: Probability.
    Dependencies: Independence, FiniteSelection, IndependentComplements,
    LebesgueExpectation, ProbabilityMeasure; Measure MeasureUnique,
    SigmaGenerated, PiLambda, FiniteMeasure, Integrable, MeasurableReal,
    MeasurableMap, Borel, SigmaAlgebra; Reals Axioms, Ring; Hierarchy
    Operations, Notations, HPropLattice, Subsets, RangeSum; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core Projective.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms Ring.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  FiniteMeasure PiLambda SigmaGenerated MeasureUnique.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSelection
  Independence IndependentComplements.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Blocks of an independent sequence *)

(** The events [f 0⁻¹(A 0) ∩ ... ∩ f (n-1)⁻¹(A (n-1))] over Borel [A]. *)
Definition block_event {X : Type} (f : nat -> X -> R) (n : nat) (U : X -> HProp) : Type
  := {A : nat -> R -> HProp & ((forall k, is_measurable (A k))
        * (U = sel_inter (fun k => preimage (f k) (A k)) (fun _ => true) n))%type}.

Example block_event_zero `{Univalence} {X : Type} (f : nat -> X -> R)
  : block_event f 0 ⊤
  := ((fun _ => ⊤); ((fun _ => measurable_top), idpath)).

Section BlockSigma.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f).

  Global Instance ispisystem_block (n : nat) : IsPiSystem (block_event f n).
  Proof.
    intros U V [A [mA eU]] [B [mB eV]].
    refine ((fun k => A k ⊓ B k); ((fun k => measurable_meet _ _ (mA k) (mB k)), _)).
    rewrite eU, eV. exact (sel_inter_meet _ _ _ n).
  Qed.

  Lemma measurable_block (n : nat) (U : X -> HProp) (b : block_event f n U) : is_measurable U.
  Proof.
    destruct b as [A [mA e]]. rewrite e.
    exact (measurable_sel_inter _ (fun k => hm k _ (mA k)) _ n).
  Qed.

  (** * 2. The block is independent of the next term *)

  Lemma block_independent (n : nat) (B : R -> HProp) (mB : is_measurable B)
    (U : X -> HProp) (b : block_event f n U)
    : P (U ⊓ preimage (f n) B) = P (preimage (f n) B) * P U.
  Proof.
    destruct b as [A [mA e]].
    set (A' := seq_update A n B).
    assert (mA' : forall k, is_measurable (A' k)).
    { intros k. unfold A', seq_update. destruct (dec (k = n)); [exact mB | exact (mA k)]. }
    pose proof (hi A' mA' (fun _ => true) (S n)) as M1.
    pose proof (hi A' mA' (fun _ => true) n) as M0.
    assert (c : sel_inter (fun k => preimage (f k) (A' k)) (fun _ => true) n = U).
    { rewrite e. apply sel_inter_congr. intros k lt _. unfold A'. rewrite update_ne; [reflexivity |].
      intros q. destruct q. exact (lt_irrefl _ lt). }
    assert (an : A' n = B) by exact (update_eq A n B).
    cbn in M1. rewrite c, an in M1. rewrite c in M0. rewrite M1, M0. apply Rmult_comm.
  Qed.

  Theorem generated_block_independent (n : nat) (B : R -> HProp) (mB : is_measurable B)
    (U : X -> HProp) (g : measurable_generated (block_event f n) U)
    : P (U ⊓ preimage (f n) B) = P U * P (preimage (f n) B).
  Proof.
    set (W := preimage (f n) B).
    assert (mW : is_measurable W) by exact (hm n B mB).
    assert (pW : 0 ≤ P W) by exact (measure_nonneg W mW).
    pose proof (isfinitemeasure_restrict W mW P) as i1.
    pose proof (isfinitemeasure_scal (P W) pW P) as i2.
    assert (htop : P (⊤ ⊓ W) = P W * P ⊤).
    { rewrite probability_top.
      assert (t : ⊤ ⊓ W = W) by (apply path_subset; intros x u; [exact (snd u) | exact (tt, u)]).
      rewrite t. ring_paths. }
    pose proof (measure_unique_choice (fun U => P (U ⊓ W)) (fun U => P W * P U) (block_event f n)
                  (measurable_block n) (fun V b => block_independent n B mB V b) htop U g) as q.
    cbv beta in q. rewrite q. apply Rmult_comm.
  Qed.

  (** * 3. Measurability for the block's σ-algebra *)

  Lemma measurable_block_term (n k : nat) (lt : (k < n)%nat)
    : @IsMeasurableMap X R (measurable_generated (block_event f n)) _ (f k).
  Proof.
    intros A mA. apply generated_base.
    set (A' := seq_update (fun _ : nat => ⊤) k A).
    refine (A'; (_, _)).
    - intros j. unfold A', seq_update. destruct (dec (j = k)); [exact mA | exact measurable_top].
    - apply path_subset; intros x a.
      + apply (snd (sel_inter_iff _ _ n x)). intros j _ _. unfold A', seq_update.
        destruct (dec (j = k)) as [q | q]; [destruct q; exact a | exact tt].
      + pose proof (fst (sel_inter_iff _ _ n x) a k lt idpath) as w. cbn in w. unfold A' in w.
        rewrite update_eq in w. exact w.
  Qed.

End BlockSigma.
