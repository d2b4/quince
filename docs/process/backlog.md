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
- 2026-10-18: `Analysis/ExpModel.v` proves that the exponential series
  `exps` satisfies the four axioms of `Analysis/Exp` (`exp_series_model`).
  Retiring those axioms, by defining `exp` as `exps` and the stated
  lemmas from the model, is a separate decision not taken here: it
  changes the trust base of every file that imports `Analysis/Exp` and
  should be made together with the logarithm row of section 5.
- 2026-10-18: `Analysis/LnModel.v` gives the matching model of the two
  `Analysis/Ln` axioms over `exp_series_model` (`ln_series_model`), so
  both stubs now have a model; retiring them remains the decision above.
- 2026-10-18: `linarith` now runs in `Analysis/` and the layers above
  it, and nineteen small inequality lemmas of `Analysis/` use it. The
  inequality chains inside larger proofs there (`Rle_rewrite_l _
  (Rle_rewrite_r _ (Rplus_le_compat ...))` and the like) are still
  written by hand; replace them when a file is next touched. `Reals/`
  may not import `Numbers/`, so `Reals/Inequalities` keeps its proofs.
- 2026-10-18: `Topology/NearestExists` takes countable choice for
  families of sets (the kernel's `HasTrChoice 0 nat`) as a section
  hypothesis, to choose a minimising sequence; `IsComplete` speaks of
  sequences, so some choice is needed with it. Since the nearest point
  is unique, a completeness notion for Cauchy filters or nested closed
  sets of shrinking diameter would give it without choice; consider it
  when section 6's conditional expectation, which inherits the
  hypothesis through `Topology/OrthoProjection`, is built.
- 2026-10-19: `IsComplete (lp_dist mu p hp)` and `IsComplete linf_dist`
  for the quotients of `Measure/LpSpace` and `LinfSpace` are not proved.
  `Measure/LpComplete` and `LinfComplete` give the limit of a Cauchy
  sequence of functions, and countable choice (`HasTrChoice 0 nat`)
  lifts a Cauchy sequence of classes to representatives, but the limit
  of the representatives cannot be put in the sequence's own `Lp` type:
  `islp_abs`, `islp_plus` and the lemmas built on them return `IsLp` at
  a higher universe than their arguments (a recursion `LpFun -> LpFun`
  through `lpf_plus` fails the same way), and rebuilding the `IsLp`
  record from its fields does not lower it. `IsMeasurableMap` and
  `IsIntegrable` alone do not raise (checked by closing
  `{f & IsMeasurableMap f}` and `{f & IsIntegrable mu f}` under sums),
  so the raise is in how `LpIntegrable`'s instances build the record.
  Fix it there, then state the two quotients complete; `Lᵖ` (b), `L²` a
  Hilbert space, waits on it.
