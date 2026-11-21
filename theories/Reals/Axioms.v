(** The real numbers, under the names that every file over [R] imports.
    Until 2026-11-18 this file declared [R] and its operations as nine
    axioms, with the laws of Rocq Stdlib's Raxioms.v projected from a
    structure axiom; since the switch of the foundation gap "The
    Dedekind cuts as the reals" (concept map), it declares nothing and
    re-exports Reals/Dedekind, where [R] is the type of Dedekind cuts,
    with Reals/Structure and Reals/Laws, where every name this file gave
    is defined, with the same statement
    up to two hypotheses: a declaration that needs excluded middle or
    univalence takes [ExcludedMiddle] and [Univalence] as instance
    arguments, and no global instance of either exists. The axiomatic
    version is at commit 4a036699 ([git show 4a036699:theories/Reals/Axioms.v]).

    Original: re-exports Reals/Dedekind, Reals/Structure and Reals/Laws;
    nothing is ported.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From Quince.Reals Require Export Dedekind Structure Laws.
