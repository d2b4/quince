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

Subobjects and regular logic (c2), `docs/concept-map.md` section 19,
absent. Planned 2026-10-30.

- Files: `theories/Logic/FinitePowers.v` (binary products as chosen
  pullbacks over the terminal object, finite powers `X^n` bracketed to
  the left, tuples and projections with their laws, the diagonal as a
  subobject; Beck-Chevalley transferred to any commuting square that the
  chosen pullback maps into) and `theories/Logic/RegularSemantics.v`
  (interpretations of a signature on an object of a regular category,
  terms as morphisms, regular formulas as subobjects, the substitution
  lemma for an arbitrary substitution, and Butz's Lemmas 3.3 and 3.4 as
  its weakening and instantiation cases).
- Sources: Butz, "Regular categories and regular logic" (BRICS LS-98-2,
  October 1998), Remark 3.1 (p. 12), (T1)-(F4) (p. 13), Lemma 2.9
  (p. 10), Lemmas 3.3-3.4 (pp. 14-15), read as rendered pages; original
  file, MIT, no upstream commit.
- Why: the next absent row in map order, after (c1); no review, defect
  or foundation gap is due.
