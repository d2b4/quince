# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: `Dockerfile` and `.github/workflows/verify.yml` were
  written but have not been run; confirm the clean-machine build passes
  (`docker build .`) and that the CI cache key works, then remove this
  line.
- 2026-10-16: `theories/Reals/Construction/QOrder.v` leaves two
  quotient-respect proofs as axioms; the rationals' order is the
  blocker for a constructive `R`.
- 2026-10-16: Foundation gaps that block further StatProofBook ports:
  finite sums over lists, `ln`/`exp`/`sqrt`/`pow` as axiomatic stubs.
- 2026-10-16: Port the remaining StatProofBook ring/field proofs (about
  85 Stdlib proofs kept outside the repository, judged mechanical by the
  original experiment).
- 2026-10-16: Next UniMath batch candidates, by what they unlock:
  `OrderTheory.DCPOs.Examples.IdealCompletion` (745), the last DCPO
  module apart from AlternativeDefinitions, which needs a treatment of
  the universe of ideals (upstream uses propositional resizing);
  `Combinatorics.Lists` (411), `Vectors` (358) and `MoreLists` (441),
  which need a port of `StandardFiniteSets` or a restatement over
  Coq-HoTT's `Fin`; `Combinatorics.Graph` (143) and `CGraph` (287),
  which depend on nothing unported; `Combinatorics.MetricTree` (102),
  which needs the natural-number distance lemmas of UniMath's
  `MoreFoundations.Nat`; `Combinatorics.WellFoundedRelations` (277),
  heavy on function-extensionality path algebra.
- 2026-10-16: Coherence defects named in `docs/concept-map.md`: refound
  the lattice files as `IsX` classes over an explicit carrier; replace
  sigma-packaged monotone maps and sub-DCPOs with named records; create
  `theories/Hierarchy/` operation classes and switch the thirty-five
  `HoTT.Classes` imports to them (`docs/standards/kernel.md`, migration
  step 1).
- 2026-10-16: `scripts/check_standards.sh` lacks the checks the new
  standards name: `From HoTT` imports limited to kernel directories
  (warn until the notation migration lands, then error), duplicate
  structure definitions, packed carriers in records, and a generated
  `Print Assumptions` table for the audited-assumptions measure.
