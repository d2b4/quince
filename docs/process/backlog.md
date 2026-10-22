# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns. Pitfalls met while proving are in
[pitfalls.md](pitfalls.md), not here.

- 2026-10-21: `linarith` (section 2's linear arithmetic (d)), two
  batches (owner decision; open foundation gap 3 of the concept map). (1) Equality hypotheses read as two
  inequalities; `Logic.False` and `Build_HProp` goals; atoms compared up
  to beta and convertibility; a "no certificate" message on failure.
  (2) Products distributed over sums, a monomial normal form for the
  atoms. The traps each removes are under linarith in `pitfalls.md`.
- 2026-10-21: measure and probability universes (owner decision;
  known defect S6-16 of the concept map). Pin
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
