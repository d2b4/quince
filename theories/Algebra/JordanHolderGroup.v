(** The Jordan–Hölder theorem for finite groups. A composition series of
    a finite group is a series of subgroups (as maps to [Bool]) from the
    trivial subgroup to the whole group, each maximal normal in the
    next ([MaximalNormal]). The subgroups form a Jordan–Hölder lattice
    with decidable paths, so the theorem of [JordanHolder] applies: any
    two composition series, and more generally any two series of
    maximal normal steps with the same ends, are equivalent, their
    factors the same up to order and the equivalence [JHIso] generated
    by the second isomorphisms; so they have the same length.

    Original; the statement is Mathlib's [CompositionSeries.jordan_holder]
    (Order.JordanHolder) for the lattice of subgroups; nothing is
    copied.

    Contents:
    1. The trivial subgroup
    2. Composition series and the theorem

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, SylowSet, SubgroupLattice,
    MaximalNormal, JordanHolderLattice, CompositionSeries, JordanHolder;
    Hierarchy Operations, Notations, Monoid, AlgebraStructures;
    Combinatorics FiniteTypes; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup SylowSet SubgroupLattice MaximalNormal
  JordanHolderLattice CompositionSeries JordanHolder.

Section JordanHolderGroup.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).

  (** * 1. The trivial subgroup *)

  Definition subgroup_bot : SB.
  Proof.
    refine (bool_of (fun x => x = e); _).
    snapply Build_IsSubgroup; [exact _ | | |].
    - apply bool_of_iff. reflexivity.
    - intros x y hx hy. apply bool_of_iff in hx, hy. apply bool_of_iff.
      refine (ap011 op hx hy @ _). group_paths op e inv.
    - intros x hx. apply bool_of_iff in hx. apply bool_of_iff.
      refine (ap inv hx @ _). group_paths op e inv.
  Defined. (* data: the subgroup *)

  Example subgroup_bot_unit : bool_pred subgroup_bot.1 e.
  Proof. exact (snd (bool_of_iff (fun x => x = e) e) idpath). Qed.

  (** * 2. Composition series and the theorem *)

  (** A series from [b] to [t] whose steps are maximal normal. *)
  Definition NormalSeries (b t : SB) : Type := Series IsMaximalNormal b t.

  Example normalseries_nil (b : SB) : NormalSeries b b := series_nil.

  Definition CompositionSeries : Type := NormalSeries subgroup_bot subgroup_top.

  Example compositionseries_at
    : CompositionSeries = Series IsMaximalNormal subgroup_bot subgroup_top := idpath.

  (** Two series of maximal normal steps with the same ends are equivalent. *)
  Theorem jordan_holder_normalseries {b t : SB} (s1 s2 : NormalSeries b t)
    : SeriesEquiv s1 s2.
  Proof. exact (jordan_holder s1 s2). Qed.

  (** The Jordan–Hölder theorem for a finite group. *)
  Theorem jordan_holder_group (s1 s2 : CompositionSeries) : SeriesEquiv s1 s2.
  Proof. exact (jordan_holder s1 s2). Qed.

  Corollary jordan_holder_group_length (s1 s2 : CompositionSeries)
    : series_length s1 = series_length s2.
  Proof. exact (jordan_holder_length_eq s1 s2). Qed.

End JordanHolderGroup.
