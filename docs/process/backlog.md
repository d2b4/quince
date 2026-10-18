# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns.

- 2026-10-16: `Dockerfile` and `.github/workflows/verify.yml` were
  written but have not been run; confirm the clean-machine build passes
  (`docker build .`) and that the CI cache key works, then remove this
  line.
- 2026-10-16: Next UniMath batch candidates, by what they unlock:
  `OrderTheory.DCPOs.Examples.IdealCompletion` (745), the last DCPO
  module apart from AlternativeDefinitions, which needs a treatment of
  the universe of ideals (upstream uses propositional resizing);
  `Combinatorics.Lists` (411), `Vectors` (358) and `MoreLists` (441),
  which need a port of `StandardFiniteSets` or a restatement over
  Coq-HoTT's `Fin`; `Combinatorics.CGraph` (287), now over the ported
  `Combinatorics/Graph`; `Combinatorics.WellFoundedRelations` (277),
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
- 2026-10-17: `linarith` (`Numbers/Linarith`) works on the axiomatic
  reals (checked on `R` outside the tree), but the layer table lets
  neither `Reals/` nor `Analysis/` import `Numbers/`, so the files
  that most need it cannot call it. Either allow `Analysis/` to import
  the `Numbers/` files below `Linarith` (they depend only on
  `Hierarchy/` and the kernel), or move them to a lower layer; then
  replace hand-written inequality chains in `Analysis/`.
- 2026-10-18: `Analysis/ExpModel.v` proves that the exponential series
  `exps` satisfies the four axioms of `Analysis/Exp` (`exp_series_model`).
  Retiring those axioms, by defining `exp` as `exps` and the stated
  lemmas from the model, is a separate decision not taken here: it
  changes the trust base of every file that imports `Analysis/Exp` and
  should be made together with the logarithm row of section 5.
- 2026-10-18: `Analysis/LnModel.v` gives the matching model of the two
  `Analysis/Ln` axioms over `exp_series_model` (`ln_series_model`), so
  both stubs now have a model; retiring them remains the decision above.
- 2026-10-18: `Topology/Space` takes unions over type-indexed
  families, whose index universe is that of the subsets' `HProp`, so a
  subset which is a neighbourhood of each of its points is not shown
  open (UniMath `neighborhood_isOpen`), nor a map continuous at every
  point continuous (`Topology/FilterLimit`): the family of opens inside
  a subset is indexed by subsets, one universe up. Both hold in metric
  spaces, whose balls are indexed by a small type (`Topology/Metric`
  `open_of_locally`, `MetricLimit` `continuous_of_continuous_at`); so
  does the closedness of compact subsets, shown for metric spaces
  (`MetricCompact` `compact_closed`) but not for Hausdorff spaces. The
  general case needs propositional resizing (Coq-HoTT `PropResizing`,
  as a section hypothesis); decide when a non-metric consumer needs it.
