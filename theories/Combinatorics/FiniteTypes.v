(** Finite types, a facade: it re-exports the files that re-prove
    Coq-HoTT's Spaces.Finite.Finite, so a file that imported that
    kernel module imports this one. FiniteType (finite types and their
    cardinality), FiniteDecidable (decidability, induction, finite
    choice), FiniteClosure (sums, products, function and automorphism
    types), FiniteSigma (sigma types, [finadd], [finmult]),
    FiniteSubset (detachable subsets, quotients) and FiniteInjSurj
    (injections, surjections, enumerations).

    Re-exported from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).

    Layer: Combinatorics.
    Dependencies: Combinatorics FiniteType, FiniteDecidable,
    FiniteClosure, FiniteSigma, FiniteSubset, FiniteInjSurj.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From Quince.Combinatorics Require Export FiniteType FiniteDecidable
  FiniteClosure FiniteSigma FiniteSubset FiniteInjSurj.
