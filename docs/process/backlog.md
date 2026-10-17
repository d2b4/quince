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
- 2026-10-16: Foundation gap that blocks further StatProofBook ports:
  finite sums over lists (the transcendental stubs landed 2026-10-17).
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
- 2026-10-16: Coherence defect named in `docs/concept-map.md`: move the
  three remaining `HoTT.Classes` imports (`Reals/Construction/`) onto
  the hierarchy (`docs/standards/kernel.md`, migration steps 2 and 3);
  `Combinatorics/EquivRelClosure` migrated 2026-10-17.
- 2026-10-17: Coherence defect named in `docs/concept-map.md`: refound
  the `DCPO` record of `OrderTheory/DCPOs` on `Hierarchy/Orders` as
  `OrderTheory/PartialOrder` was the same day, with the three law
  fields replaced by one `IsPartialOrder` (or a `PartialOrder`) field
  and `dcpo_preorder`, `dcpo_antisymm`, `dcpo_mere_rel` derived; nine
  `Build_DCPO` sites change.
- 2026-10-16: `scripts/check_standards.sh` lacks the checks the new
  standards name: duplicate structure definitions, packed carriers in
  records, and a generated `Print Assumptions` table for the
  audited-assumptions measure; its kernel-line warning (added
  2026-10-17) becomes an error when the last `HoTT.Classes` import
  migrates.
