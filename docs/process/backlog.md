# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: `Dockerfile` and `.github/workflows/verify.yml` were
  written but have not been run; confirm the clean-machine build passes
  (`docker build .`) and that the CI cache key works, then remove this
  line.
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
  audited-assumptions measure. (Its kernel-line check, added as a
  warning on 2026-10-17, became an error the same day.)
- 2026-10-17: `R` rests on ten axioms; the Dedekind cuts of section 2
  satisfy all ten under `ExcludedMiddle` and `Univalence`
  (`Numbers/CutsField`, `CutsComplete`), but nothing yet states the
  model as one record matching `Reals/Axioms` and `Reals/Completeness`
  field by field. Add that statement when a consumer needs it.
- 2026-10-17: Planning found no gap that can be started after section 5
  was completed (the exp and ln derivatives and integration (a) to (e)).
  Section 6 "Differential entropy and continuous information measures"
  has its prerequisites but no readable source: the StatProofBook route
  (Rocq Stdlib proofs kept outside the repository) contains no proof
  about continuous distributions, and no read-only checkout of the
  StatProofBook pages at the pinned commit is available to a session.
  To unblock it, either provide that checkout or re-source the row as
  original (textbook statements) and split it: the continuous uniform
  (`ln (b - a)`), the exponential (`1 - ln λ`, which needs
  `∫ x exp (- λ x)` over [0, ∞) by `FTC_Riemann`), and the normal,
  which needs a Gaussian-integral row in section 5 first. Section 2's
  linear arithmetic procedure stays blocked (no source; see the line
  above) and section 6's measure-theoretic probability stays long-run
  (no measure-theory node in the map).
