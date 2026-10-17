# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: `Dockerfile` and `.github/workflows/verify.yml` were
  written but have not been run; confirm the clean-machine build passes
  (`docker build .`) and that the CI cache key works, then remove this
  line.
- 2026-10-17: Section 2 "Reals, constructed" is blocked by a design
  decision, not a prerequisite: HoTT Book 11.3's Cauchy completion is a
  higher inductive-inductive type that Coq-HoTT builds with a private
  inductive in its re-prove directory `Classes`, and kernel.md reserves
  private inductives to the kernel; the alternative, UniMath
  `RealNumbers.DedekindCuts` (587 lines), lands a universe higher and
  needs resizing or a bump in `Reals/Axioms`. Decide between a
  Quince-owned private inductive and Dedekind cuts, then split the node
  into sub-nodes (completion, operations, order, agreement with the
  axioms) before starting.
- 2026-10-17: Section 2 "Linear arithmetic decision procedure" is
  blocked for want of a source: Rocq's `lra` is a plugin fixed to
  Stdlib's `R`, so the node is an original reflective procedure over
  `IsOrderedField`; sized at several files, to be split before work
  starts. The `Reals/Order` and `Inequalities` lemmas cover the
  statistics line so far.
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
- 2026-10-17: The `PartialOrder` and `DCPO` records of `OrderTheory/`
  were refounded on `Hierarchy/Orders` the same day; the remaining
  restatements of hierarchy laws in `OrderTheory/` are the explicit
  `PreOrder`/`IsHProp` contexts of `DirectedSets`, `Preorders` and
  the `Lub` sections of `DCPOs`, which quantify over the kernel's
  classes rather than `IsPreOrder` and are not duplicates.
- 2026-10-16: `scripts/check_standards.sh` lacks the checks the new
  standards name: duplicate structure definitions, packed carriers in
  records, and a generated `Print Assumptions` table for the
  audited-assumptions measure; its kernel-line warning (added
  2026-10-17) becomes an error when the last `HoTT.Classes` import
  migrates.
- 2026-10-17: Section 5 "Completeness" is blocked by the same decision
  as section 2's constructed reals: `Reals/Axioms` is an Archimedean
  ordered field with nine axioms and no least-upper-bound axiom, so
  monotone and Cauchy convergence cannot be proved. Either add a tenth
  axiom (the shape of Stdlib `Raxioms.completeness`, over a predicate
  `R -> HProp`) and extend the allow-list and the axiom count in
  `docs/standards/proofs.md`, or wait for the constructed reals and
  prove it. The sequence, limit and series rows do not need it.
