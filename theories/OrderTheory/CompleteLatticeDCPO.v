(** Complete lattices as DCPOs: the supremum [sup f] of a complete
    lattice is a least upper bound of [f] in the lattice order, in the
    sense of [DCPOs]' [is_least_upperbound], whose upper bounds are
    [CompleteLattice]'s [is_upper_bound]; so every complete lattice is
    a DCPO [complete_lattice_dcpo], its directed suprema its [sup].

    Original. Joins the two notions of least upper bound, which the
    review of concept-map section 3 (2026-10-20) found defined apart.

    Contents:
    1. [sup] as a least upper bound; the DCPO

    Layer: OrderTheory.
    Dependencies: DCPOs, DirectedSets, Hierarchy Operations,
    Lattice, LatticeOrder, CompleteLattice, HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Lattice LatticeOrder CompleteLattice.
From Quince.OrderTheory Require Import DirectedSets LeastUpperBounds DCPOs.

(** * 1. [sup] as a least upper bound; the DCPO *)

Section CompleteLatticeDCPO.

  Context `{Funext} {A : Type} `{IsCompleteLattice A}.

  Definition is_least_upperbound_sup {I : Type} (f : I -> A)
    : is_least_upperbound le f (sup f)
    := (sup_upper_bound f, sup_least f).

  Definition sup_lub {I : Type} (f : I -> A) : Lub le f
    := Build_Lub (sup f) (is_least_upperbound_sup f).

  Definition is_dcpo_complete_lattice : is_dcpo (X := A) le
    := fun I D _ => sup_lub D.

  Definition complete_lattice_dcpo : DCPO
    := make_dcpo A le _ antisymm_lattice_le _ is_dcpo_complete_lattice.

  Example sup_lub_element {I : Type} (f : I -> A) : lub_element (sup_lub f) = sup f
    := idpath.

  Example complete_lattice_dcpo_lub (D : DirectedSet (dcpo_rel complete_lattice_dcpo))
    : dcpo_lub D = sup (ds_map D)
    := idpath.

End CompleteLatticeDCPO.
