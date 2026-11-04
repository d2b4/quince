(** An independent sequence stays independent along an injective
    reindexing: if [Z] is an independent sequence of real random
    variables and [σ : nat -> nat] has a left inverse [τ], then
    [k ↦ Z (σ k)] is independent ([independent_seq_reindex]); with
    excluded middle, an injective [σ] has one ([independent_seq_inj]).

    Given Borel sets [B k] and a selection of the first [N] indices,
    each event [Z (σ k)⁻¹(B k)], [k < N], is the intersection over the
    coordinates [j < n] labelled [k] by [τ] of the events [Z j⁻¹(A j)],
    with [A (σ k) = B k] and [A j = R] at the other coordinates, once
    [n] bounds [σ k] for [k < N] ([reindex_bound]). Past [N] take [⊤].
    Probability/IndependentGroup's [group_event_independent] makes these
    events independent.

    Original. This is a reindexing step of the route of
    docs/hints/22-statistics.md to the laws in Cochran's theorem.

    Contents:
    1. A bound for the first values
    2. Reindexing

    Layer: Probability.
    Dependencies: IndependentGroup, FibreSelection, Independence,
    FiniteSelection; Measure Borel, SigmaAlgebra; Reals Axioms;
    Hierarchy Operations, Notations, BoundedLattice, HPropLattice,
    Subsets, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations BoundedLattice HPropLattice Subsets
  Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra Borel.
From Quince.Probability Require Import FiniteSelection Independence FibreSelection
  IndependentGroup.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. A bound for the first values *)

Fixpoint reindex_bound (σ : nat -> nat) (N : nat) : nat
  := match N with
     | O => O
     | S N' => nat_add (reindex_bound σ N') (S (σ N'))
     end.

Example reindex_bound_at : reindex_bound (fun k => nat_add k k) 3 = 9%nat := idpath.

Lemma reindex_bound_lt (σ : nat -> nat) (N k : nat) (lk : (k < N)%nat)
  : (σ k < reindex_bound σ N)%nat.
Proof.
  induction N as [| N IH]; [destruct (not_lt_zero_r _ lk) |]. cbn [reindex_bound].
  destruct (dec (k = N)) as [p | np].
  - destruct p. exact (leq_add_l _ _).
  - refine (leq_trans (IH _) (leq_add_r _ _)).
    destruct (equiv_leq_lt_or_eq (leq_pred' lk)) as [l | p]; [exact l | destruct (np p)].
Qed.

(** * 2. Reindexing *)

Section Reindex.

  Context `{Univalence} {X : Type} (P : (X -> HProp) -> R) (Z : nat -> X -> R)
    (hi : IndependentRVSeq P Z).

  Theorem independent_seq_reindex (σ τ : nat -> nat) (hστ : forall k, τ (σ k) = k)
    : IndependentRVSeq P (fun k => Z (σ k)).
  Proof.
    intros B mB s N.
    set (n := reindex_bound σ N).
    set (A := fun j => if dec (σ (τ j) = j) then B (τ j) else (⊤ : R -> HProp)).
    assert (mA : forall j, is_measurable (A j)).
    { intros j. unfold A. destruct (dec (σ (τ j) = j)); [exact (mB _) | exact measurable_top]. }
    set (U := fun k => if dec (k < N)%nat then preimage (Z (σ k)) (B k) else (⊤ : X -> HProp)).
    assert (gU : forall k, group_event Z τ n k (U k)).
    { intros k. unfold U. destruct (dec (k < N)%nat) as [lk | _]; [| exact (group_event_top _ _ _ _)].
      refine (A; (mA, _)). apply path_subset; intros x a.
      - apply (snd (sel_inter_iff _ _ n x)). intros j _ f.
        destruct (fibre_sel_true τ k j f). unfold A, preimage.
        destruct (dec (σ (τ j) = j)) as [q | _]; [| exact tt].
        exact (transport (fun j' => B (τ j) (Z j' x)) q a).
      - assert (f : fibre_sel τ k (σ k) = true).
        { exact (transport (fun i => fibre_sel τ i (σ k) = true) (hστ k) (fibre_sel_self τ (σ k))). }
        pose proof (fst (sel_inter_iff _ _ n x) a (σ k) (reindex_bound_lt σ N k lk) f) as w.
        unfold A, preimage in w. destruct (dec (σ (τ (σ k)) = σ k)) as [_ | nq].
        + rewrite hστ in w. exact w.
        + destruct (nq (ap σ (hστ k))). }
    pose proof (group_event_independent P Z hi τ n U gU s N) as e.
    refine (_ @ e @ _).
    - apply ap. apply sel_inter_congr. intros k lk _. unfold U.
      destruct (dec (k < N)%nat) as [_ | nl]; [reflexivity | destruct (nl lk)].
    - apply sel_prod_congr. intros k lk _. unfold U.
      destruct (dec (k < N)%nat) as [_ | nl]; [reflexivity | destruct (nl lk)].
  Qed.

  (** With excluded middle, an injective [σ] has a left inverse. *)
  Corollary independent_seq_inj `{ExcludedMiddle} (σ : nat -> nat)
    (inj : forall k k', σ k = σ k' -> k = k')
    : IndependentRVSeq P (fun k => Z (σ k)).
  Proof.
    assert (hp : forall j, IsHProp {k : nat & σ k = j}).
    { intros j. apply hprop_allpath. intros [k p] [k' p'].
      apply path_sigma_hprop. exact (inj _ _ (p @ p'^)). }
    set (τ := fun j => match LEM {k : nat & σ k = j} (hp j) with
                       | inl w => w.1
                       | inr _ => O
                       end).
    refine (independent_seq_reindex σ τ _).
    intros k. unfold τ. destruct (LEM {k' : nat & σ k' = σ k} (hp (σ k))) as [[k' p] | nw].
    - exact (inj _ _ p).
    - destruct (nw (k; idpath)).
  Qed.

End Reindex.
