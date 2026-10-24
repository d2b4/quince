(** The Boolean algebra of subsets, and ultrafilters from prime
    filters (the bridge from Stone's representation theorem to
    Tychonoff's theorem). Under [ExcludedMiddle] a subset and its
    complement join to [⊤], so the subsets of a type form a Boolean
    algebra ([isbooleanalgebra_subset]). A filter's finite meets are
    members ([filter_list_meet]), so nonzero, and a homomorphism into
    [Bool] that is [true] on every member is an ultrafilter finer than
    the filter: Hierarchy/LatticeHom's prime filter principle for the
    subsets of [X] gives Topology/Ultrafilter's ultrafilter principle
    for [X] ([hasultrafilters_of_primefilters]).

    Original, following Gehrke and van Gool, *Topological Duality for
    Distributive Lattices*, arXiv:2203.03286v5, Lemma 3.9 (p. 54), a
    prime filter as a homomorphism into [2].

    Contents:
    1. Subsets, prime filters and ultrafilters
    2. Examples

    Layer: Topology.
    Dependencies: Filter, Ultrafilter; Hierarchy List, Operations,
    Notations, Lattice, BooleanAlgebra, LatticeHom, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Lattice BooleanAlgebra
  LatticeHom HPropLattice Subsets.
From Quince.Topology Require Import Filter Ultrafilter.

Local Open Scope hierarchy_scope.

(** * 1. Subsets, prime filters and ultrafilters *)

Section SubsetAlgebra.

  Context `{ExcludedMiddle} `{Univalence} {X : Type}.

  Global Instance isbooleanalgebra_subset : IsBooleanAlgebra (X -> HProp).
  Proof.
    refine {| boolean_algebra_complement := fun U => (complement U; (_, _)) |}.
    - apply path_subset; intros x u. 1: exact tt.
      destruct (LEM (U x) _) as [v | v]; [exact (tr (inl v)) | exact (tr (inr v))].
    - apply path_subset; intros x u. 2: destruct u.
      destruct u as [u v]. exact (v u).
  Defined. (* data: the complement *)

  Lemma filter_list_meet (F : (X -> HProp) -> HProp) `{!IsPreFilter F}
    (l : list {P : X -> HProp & F P})
    : F (list_meet pr1 l).
  Proof.
    induction l as [| [P f] l IH]; cbn.
    - exact filter_top.
    - exact (filter_meet _ _ f IH).
  Qed.

  Global Instance hasultrafilters_of_primefilters `{!HasPrimeFilters (X -> HProp)}
    : HasUltrafilters X.
  Proof.
    intros F fF.
    assert (nz : forall l : list {P : X -> HProp & F P}, list_meet pr1 l <> ⊥).
    { intros l e. apply (filter_not_bot F). rewrite <- e. exact (filter_list_meet F l). }
    pose proof (prime_filter_above _ pr1 nz) as m. strip_truncations.
    destruct m as [h [hh t]].
    pose (G := fun P : X -> HProp => Build_HProp (h P = true)).
    refine (tr (G; (_, fun P f => t (P; f)))).
    repeat split; unfold G; cbn.
    - intros P Q s u.
      assert (e : Q = P ⊔ Q).
      { apply path_subset; intros x v. 1: exact (tr (inr v)).
        strip_truncations. destruct v as [v | v]; [exact (s x v) | exact v]. }
      rewrite e, latticehom_join, u. reflexivity.
    - exact latticehom_top.
    - intros P Q u v. rewrite latticehom_meet, u, v. reflexivity.
    - intros P u. destruct (LEM (merely {x : X & P x}) _) as [y | n]. 1: exact y.
      assert (e : P = ⊥).
      { apply path_subset; intros x v. 2: destruct v. exact (n (tr (x; v))). }
      rewrite e, latticehom_bot in u. discriminate u.
    - intros P Q u. rewrite latticehom_join in u. cbn in u.
      destruct (h P). 1: exact (tr (inl idpath)). exact (tr (inr u)).
  Qed.

End SubsetAlgebra.

(** * 2. Examples *)

Example compl_subset `{ExcludedMiddle} `{Univalence} {X : Type} (U : X -> HProp)
  : compl U = complement U
  := idpath.
