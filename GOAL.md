# Goal

The standing `/goal` for this repository, kept in the tree so any
contributor or agent can start a session on it. Run the session from
the repository root, replace `N` with a turn budget, and paste the block
under "Standing goal" after `/goal`. The section below it, "Current
batch", is the working state the goal maintains: the batch in progress,
or `(none)`. Edit it only through a cycle of the goal.

Landed batches are recorded in their commit messages, not here; each
batch commit carries its plan. `git log --format='%h %ad %s'
--date=short` lists them. Until 2026-10-18 this file also kept a batch
log, which grew with every batch and was read in full at the start of
every session; `git show 51851c3:GOAL.md` has its last version.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/concept-map.md until no gap can be started. One cycle is: (1) Plan. Following docs/process/selecting-sources.md, take the highest unblocked item: a coherence defect listed in the map, then a foundation gap that blocks several nodes, then the next absent node in map order whose prerequisites are present. Read its sources from read-only checkouts outside the repository; a new source first passes the license gate in docs/standards/licensing.md and has its license and commit recorded in its own file under docs/sources/ledger/, listed in the index docs/sources/ledger.md. Write the plan into GOAL.md under "Current batch" before building: the node, its current state, the files under theories/ it becomes, the sources with their pinned commits, and one line on why. (2) Build. Define onto the existing hierarchy per docs/standards/hierarchy.md, never naming a declaration above the kernel line in docs/standards/kernel.md, following docs/process/porting-workflow.md: header with source and License line, ledger row, in the file the index docs/sources/ledger.md names, with upstream line count and port kind, and a computing Example for each new definition. At most one file per batch has Admitted; it keeps the TODO: stuck marker and a backlog line naming what was tried. Remove any backlog line the batch resolves. (3) Land. make verify exits 0; update the node's state in docs/concept-map.md, and remove the backlog lines that name a row the batch lands; clear "Current batch" to (none); commit the batch on main as one commit with the plan in the commit message; push. Then start the next cycle. Stopping is allowed only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case the reason is recorded as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case any partial batch is committed with stuck markers and its state left in "Current batch".
```

## Current batch

Node: section 13, "Integration on `R`ⁿ (a4b)": linear change of
variables, `∫ f(A x) dx = (1 / |det A|) ∫ f` and
`λⁿ(A⁻¹ E) = |det A| λⁿ(E)`. State: partial (2026-10-24); the node
stays absent in the map. Done: `theories/Measure/LinearChange.v`
(measurability of `matrix_apply`, `vec_snoc (·, c)` and the last
coordinate's scaling; `measurable_vec_change`; `lintegral_dilate`;
Cavalieri along the last coordinate, `lebesgue_vec_sections` and
`lintegral_lebesgue_vec_S_r`). Stuck: the scaling of the last
coordinate, and so the upper triangular induction, applies the
section formula to both sides of one equation, and the two
`lebesgue_vec` occurrences take universe instances whose product
`is_rectangle` differ (docs/process/pitfalls.md, Universes; backlog
2026-10-24). Next: a foundation fix binding the universes of
`measurable_vec` and `lebesgue_vec` explicitly, then the planned route
in `docs/hints/13-measure.md` ("Route attempted for (a4b)"). Sources:
original, following Tao, *An Introduction to Measure Theory* (2011,
preliminary version), Exercises 1.2.21 and 1.3.16 (no upstream code).
Why: map order; the next absent node of section 13 with its
prerequisites present.
