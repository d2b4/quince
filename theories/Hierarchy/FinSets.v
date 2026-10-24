(** The canonical finite sets [Fin n], a facade: it re-exports the
    files that re-prove Coq-HoTT's Spaces.Finite.Fin, so a file that
    imported that kernel module imports this one. Fin (the sets, their
    elements and decidable paths, with the tactics of
    Spaces.Finite.Tactics), FinTranspose (transpositions), FinEquiv
    (equivalences of [Fin n] and [Fin m]) and FinSegments (initial
    segments, [fin_nat], Sperner's lemma in dimension one).

    Re-exported from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Fin; the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md).

    Layer: Hierarchy.
    Dependencies: Hierarchy Fin, FinTranspose, FinEquiv, FinSegments.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From Quince.Hierarchy Require Export Fin FinTranspose FinEquiv FinSegments.
