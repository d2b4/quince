# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns. Pitfalls met while proving are in
[pitfalls.md](pitfalls.md), not here.

- 2026-10-21: owner decision (Dan Blick, relayed by another session):
  port Coq-HoTT's re-prove directories, all of them, in dependency
  order, as map nodes rather than by source. His words: "in quince can
  we prioritize porting from coq-hott? it seems like these should be
  easy to port and quickly growing the library could leave us with
  useful tools later on", then "what about adding everything but in the
  order you suggest". The relaying session's plan, not yet taken: (A)
  one batch of inventory only, no `.v` edits. Map every module of the
  re-prove directories in `docs/standards/kernel.md` (Classes, Algebra,
  Categories, WildCat, Sets, Analysis, Misc) to exactly one of: covered
  by an existing Quince file (named in its ledger section or map row),
  part of an existing node, or a new node of at most about ten files,
  with prerequisites, in the section owning its directory. Record how
  WildCat relates to section 7's categories. (B) The order: what is
  left of Classes onto `Hierarchy/`; Algebra's Groups, AbGroups, Rings,
  Universal; WildCat; AbSES and Ext; what is left of Categories, onto
  section 7; Sets, Analysis, Misc. (C) A dated clause under item 4 of
  `selecting-sources.md`: until these nodes are filled, take them
  before other absent nodes, after reviews, defects and foundation
  gaps; remove it when the last lands.
- 2026-10-21: owner decisions of 2026-10-21 (backlog review), the
  scheduled work not yet done. The order is a suggestion; the selection
  rules apply.
  1. The citations (as checked against stored copies):
     `TypeTheory/ComprehensionCat` cites Jacobs, *Categorical Logic and
     Type Theory* (1999), Definition 10.4.2, p. 613, and drops "(from
     memory)"; `ComprehensionTypeCat` cites Ahrens and Lumsdaine,
     "Displayed Categories", LMCS 15(1) (2019), arXiv 1705.04296v4,
     Problem 6.3 and Construction 6.4, pp. 20:13–14, which credit
     Blanco (1991), Theorem 2.3 (Jacobs's nearest is Exercise 10.4.6);
     `Analysis/GammaConvex` cites Artin, *The Gamma Function* (transl.
     Butler, 1964), chapter 2, p. 13, by Theorem 1.9 of chapter 1,
     p. 10; `BohrMollerup` and `LogConvexUnique` cite Artin, Theorem
     2.1, p. 14, with Gubner, "The Gamma Function and Stirling's
     Formula" (2021), section 2, as an open second source, and Artin's
     credit (preface, p. vi) to Bohr and Mollerup, *Lærebog i
     matematisk Analyse* III (1922), pp. 149–164. Fix the headers and
     ledger notes.
  2. The other missing checks (the line below); the assumptions audit
     landed on 2026-10-21.
  3. Small fixes, one batch: `neq_not_Req` in `Reals/Order`, replacing
     the local copies in `Analysis/Reciprocal` and `ParamDerivative`
     (`Rh_neq`); delete `DecFieldTactic`'s unused example section; the
     local-agreement lemma (maps equal near a point have equal
     derivatives there) in `Analysis/Derivatives`.
  4. Retire the exp and ln axioms, one batch: define `exp` as the
     series `exps` and `ln` from `Analysis/LnModel`, so the four axioms
     of `Analysis/Exp` and the two of `Analysis/Ln` become lemmas
     (`exp_series_model`, `ln_series_model`), statements unchanged;
     update `proofs.md`'s axiom list.
  5. Instances over `R` and `Q`: `Reals/Axioms` exports what instance
     search needs for `IsCommutativeRing R` (`R_cring` is a Definition
     today), and `RationalsOrderedField` the same for `Q`; then sweep
     the imports this makes unneeded across `theories/`, and remove
     the import entries of `pitfalls.md`.
  6. Notations: a `Number Notation` for every numeral in
     `hierarchy_scope`; try binding the scope so that `1` inside `@`
     and `- 1` are read in it. What cannot be fixed stays in
     `pitfalls.md`.
  7. `linarith`, two batches (the line below).
  8. Investigate why instance search is slow: profile the
     `MDP/LinearTDNoise`/`Measure/FiniteMeasure` slowdown (`Typeclasses
     Debug`, timing); add `0 ≤ P U` to `Probability/ProbabilityMeasure`
     (removing LinearTDNoise's `FiniteMeasure.measure_nonneg`); include
     the `measurable_dist` `Global Instance` that ran out of memory as
     an instance and compiled at once as a `Lemma`; check whether
     `MDP/LinearTDChainShift` (about two minutes to build) has the same
     cause; add a standards line from what is found.
  9. Constructive reals: `ConstructiveField` and `IsConstructiveReals`
     take an inverse on the elements apart from zero, as the HoTT
     Book's 11.2.7 and Coq-HoTT's `Recip` do (no total inverse on the
     Dedekind cuts exists without `ExcludedMiddle`); adapt (a),
     `OfQConstructive` and `ApproxIVT`, then do (b) and (c). The
     classical `IsField` is unchanged.
  10. Measure and probability universes (the line below).
  11. Refound `Categories/Monoidal` as a skew-monoidal structure with
      inverses, sharing the tensor fields with `SkewMonoidal`, and adapt
      `MonoidalFunctor`, `MonoidalCoherence` and `CartesianMonoidal`.
- 2026-10-21: missing checks in `scripts/check_standards.py`, in this
  order: duplicate structures (two `Class`/`Record` declarations whose field
  sets coincide, `docs/standards/hierarchy.md`); packed carriers in
  records; and the header's `Layer:` line (item 3 of
  `docs/standards/file-layout.md`), which 63 files lack besides
  `Experiments/SpecEquiv` (S8-1): 60 in `StatsBook/`, `Reals/Order`,
  `Reals/Ring` and `Smoke.v`.
- 2026-10-21: `linarith` (section 2's linear arithmetic (d)), two
  batches (owner decision). (1) Equality hypotheses read as two
  inequalities; `Logic.False` and `Build_HProp` goals; atoms compared up
  to beta and convertibility; a "no certificate" message on failure.
  (2) Products distributed over sums, a monomial normal form for the
  atoms. The traps each removes are under linarith in `pitfalls.md`.
- 2026-10-21: measure and probability universes (owner decision). Pin
  `Probability/Filtration`'s `stop_le` and `stop_gt` to the
  filtration's universe (small), so `OptionalStopping`'s inline
  complement identity can live in `StoppedProcess`. Then take
  `Probability/IndependentBlock`'s choice-free route: it and
  `Hoeffding` take `HasTrChoice 0 nat` only because
  `independent_product` takes independence at Borel sets below `X`'s
  universe while measurability for the generated σ-algebra extends from
  rays only above it (`measure_unique_pi` inconsistent,
  `measure_unique_choice` not); prove `E Π h k ∘ f k = Π E (h k ∘ f k)`
  for simple `h k` by induction, peeling the last factor against
  intersections of later events, then pass to bounded and integrable
  `h k`. That unblocks Concentration (b2), McDiarmid's inequality,
  whose Doob-martingale increments need the freezing lemma (the joint
  law of independent blocks as a product measure by `Measure/Fubini`,
  and the σ-algebra a block generates); `Probability/Azuma` gives the
  inequality once they are bounded. Two traps stay worked around: the
  product σ-algebra's `swap_pair` puts the source's σ-algebra a
  universe above the target's, so `Measure/Tonelli` and `Fubini` take
  both orders from `IteratedIntegral` along a pairing with no swap; and
  `Probability/IndependentProduct` keeps `Rabs_Rmax_pos_le` and
  `Rabs_Rmax_neg_le` (`Reals/Parts`' `pos_part_abs` and `neg_part_abs`
  through `Rmax`), since citing `Parts` made `independent_product`'s
  universe constraints stricter and broke `VarianceSum` and
  `IndependentBlock`; removing them needs the file written with
  `pos_part`/`neg_part` throughout, or the constraint's cause found.
- 2026-10-18: design note on countable choice (owner decision,
  2026-10-21: no batch). `Topology/NearestExists` takes `HasTrChoice 0
  nat` to choose a minimising sequence; since the nearest point is
  unique, completeness for Cauchy filters or nested closed sets of
  shrinking diameter might give it without choice. The `Lp` classes
  (`Measure/LpSpaceComplete`, `L2Sub`, `CondExpL2` and everything built
  on them) pick representatives and need choice by design.
- 2026-10-20: two planning notes for section 17's universe row ("Glue
  types and a univalent universe"), kept until it is split into
  sub-nodes (owner request). Licata, Orton, Pitts and Spitters show
  that a universe of fibrations cannot be built in the internal
  language of the presheaf topos alone; it needs a step about global
  elements. So the universe row builds the universe on presheaves
  directly, as Hofmann and Streicher's lifting does, rather than from
  Orton and Pitts's axioms. And in the Coq-HoTT foundation the type of
  small sets is a groupoid, not a set, so the lifted universe is not
  directly a presheaf of sets; the universe row's first sub-node
  decides how to handle this, and records the choice.
- 2026-10-21: sections 22 to 30 of the concept map, their reading lists
  under `docs/literature/` and seven layers (`Complex/`, `Functional/`,
  `Differential/`, `Fourier/`, `PDE/`, `Synthetic/`,
  `AnalyticCombinatorics/`) were added at the owner's request, with
  rows appended to sections 5, 6, 7, 11, 12 and 13. Their chapter and
  section numbers not marked † in `docs/literature/` are from memory:
  check each against the work before a file header cites it.
- 2026-10-21: `Probability/SteinBound` (521 lines), `CentralLimit`
  (473), `LindebergBound` (440) and `IndependentLeaveOut` (314) pass
  the 250-line guideline. Split by subject: SteinBound's existence and
  second derivative (section 4) into a file of its own; CentralLimit's
  and LindebergBound's one-term bounds, whose proofs are most of each
  file, apart from the sums and the bounds. The two one-term bounds
  share their integrability and leave-out setup, which a lemma could
  hold once its universes allow it (`pitfalls.md`, Universes).
