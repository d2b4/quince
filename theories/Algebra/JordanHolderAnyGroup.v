(** The Jordan–Hölder theorem with isomorphic factors for any group.
    Under Univalence the subgroups of a group are a Jordan–Hölder
    lattice under maximal normality ([MaximalNormalSubgroups]), a set
    ([ishset_subgroups]), and intervals related by [JHIso] have
    isomorphic factors ([FactorAnyGroup]). Under [ExcludedMiddle] the
    subgroups have decidable paths, which the proof of [JordanHolder]
    uses to compare two maximal normal subgroups; so any two series of
    maximal normal steps with the same ends, in particular any two
    composition series from the trivial subgroup to the whole group,
    have the same length ([jordan_holder_any_length]) and the same
    factors up to order and isomorphism ([jordan_holder_factors_any]).
    No finiteness is assumed; a group need not have a composition
    series.

    [JordanHolderGroup] and [FactorSecondIso] are the case of a finite
    group, with subgroups as maps to [Bool] and without
    [ExcludedMiddle], since equality of such subgroups is decidable;
    this file is their form for any group, not a second definition of
    the same structure.

    Original; the statement is Mathlib's [CompositionSeries.jordan_holder]
    (Order/JordanHolder.lean, at commit [56a00585]) for the lattice of
    subgroups, an instance that file's TODO says Mathlib lacks, with
    [JHIso] made into isomorphisms of quotients; Mathlib's proof is
    classical, as the decidable paths here are; nothing is copied.

    Contents:
    1. Isomorphic factors up to order
    2. The theorem

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.HSet ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid AlgebraStructures Lattice
  LatticeOrder.
From Quince.Algebra Require Import Subgroup SubgroupCompleteLattice JordanHolderLattice
  CompositionSeries JordanHolder MaximalNormalSubgroups SubgroupFactor FactorAnyGroup.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

Section JordanHolderAnyGroup.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv}.

  Local Notation SG := (Subgroups (op := op) (e := e) (inv := inv)).

  #[local] Instance issubgroup_pr1 (s : SG) : IsSubgroup op e inv s.1 := s.2.

  (** * 1. Isomorphic factors up to order *)

  (** Lists of intervals equal up to order and isomorphic factors. *)
  Definition PermFactorAny : list (SG * SG) -> list (SG * SG) -> Type := PermRel FactorIsoAny.

  Example permfactor_one_any (a : SG * SG) : PermFactorAny (a :: nil) (a :: nil)
    := permrel_cons a a nil nil (factorisoby_refl a) permrel_nil.

  (** * 2. The theorem *)

  (** The subgroups form a set: their paths are the hprop of having the
      same elements. *)
  Global Instance ishset_subgroups : IsHSet SG.
  Proof.
    pose (R := fun P Q : SG => forall x, P.1 x <-> Q.1 x).
    assert (Reflexive R) by (intros P x; exact (idmap, idmap)).
    assert (is_mere_relation SG R) by (intros P Q; unfold R; exact _).
    exact (ishset_hrel_subpaths (R := R) path_subgroups).
  Defined. (* data: an instance *)

  Context `{ExcludedMiddle}.

  Definition decidablepaths_subgroups : DecidablePaths SG
    := fun P Q => LEM (P = Q) _.

  #[local] Existing Instance decidablepaths_subgroups.

  Example decidablepaths_subgroups_refl (P : SG) : Decidable (P = P)
    := decidablepaths_subgroups P P.

  (** A series of maximal normal steps from [b] to [t]. *)
  Definition NormalSeriesAny (b t : SG) : Type := Series IsMaximalNormalAny b t.

  Example normalseries_nil_any (b : SG) : NormalSeriesAny b b := series_nil.

  (** A composition series: from the trivial subgroup to the whole group. *)
  Definition CompositionSeriesAny : Type := NormalSeriesAny subgroups_trivial subgroups_whole.

  Example compositionseries_at_any
    : CompositionSeriesAny = Series IsMaximalNormalAny subgroups_trivial subgroups_whole := idpath.

  (** Two series of maximal normal steps with the same ends are
      equivalent, Mathlib's [CompositionSeries.jordan_holder] for
      subgroups. *)
  Theorem jordan_holder_any {b t : SG} (s1 s2 : NormalSeriesAny b t) : SeriesEquiv s1 s2.
  Proof. exact (jordan_holder s1 s2). Qed.

  Corollary jordan_holder_any_length {b t : SG} (s1 s2 : NormalSeriesAny b t)
    : series_length s1 = series_length s2.
  Proof. exact (jordan_holder_length_eq s1 s2). Qed.

  (** The Jordan–Hölder theorem for any group: two series of maximal
      normal steps with the same ends, in particular two composition
      series, have the same factors up to order and isomorphism. *)
  Theorem jordan_holder_factors_any {b t : SG} (s1 s2 : NormalSeriesAny b t)
    : PermFactorAny (factors s1) (factors s2).
  Proof. exact (permrel_map _ _ jhiso_factoriso_any _ _ (jordan_holder_any s1 s2)). Defined. (* data: the permutation and the isomorphisms *)

  Corollary jordan_holder_composition (s1 s2 : CompositionSeriesAny)
    : PermFactorAny (factors s1) (factors s2).
  Proof. exact (jordan_holder_factors_any s1 s2). Defined. (* data: the permutation and the isomorphisms *)

End JordanHolderAnyGroup.
