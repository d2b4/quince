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
every session; `git show 51851c3:GOAL.md` has its last version. Commit titles
carry no batch number; an earlier batch is cited by its short commit
hash.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/concept-map.md until no gap can be started. One cycle is: (1) Plan. Following docs/process/selecting-sources.md, take the highest unblocked item: a coherence defect listed in the map, then a foundation gap that blocks several nodes, then the next absent node whose prerequisites are present, rows without a citation-sweep mark before marked ones, each in map order. Read its sources from read-only checkouts outside the repository; a new source first passes the license gate in docs/standards/licensing.md and has its license and commit recorded in its own file under docs/sources/ledger/, listed in the index docs/sources/ledger.md. Write the plan into GOAL.md under "Current batch" before building: the node (or up to four small marked rows of one section and source, as that document's "Sizing a batch" allows), its current state, the files under theories/ it becomes, the sources with their pinned commits, and one line on why. (2) Build. Define onto the existing hierarchy per docs/standards/hierarchy.md, never naming a declaration above the kernel line in docs/standards/kernel.md, following docs/process/porting-workflow.md: header with source and License line, ledger row, in the file the index docs/sources/ledger.md names, with upstream line count and port kind, and a computing Example for each new definition. At most one file per batch has Admitted; it keeps the TODO: stuck marker and a backlog line naming what was tried. Remove any backlog line the batch resolves. (3) Land. make verify exits 0; update the node's state in docs/concept-map.md, and remove the backlog lines that name a row the batch lands; clear "Current batch" to (none); commit the batch on main as one commit with the plan in the commit message; push. Then start the next cycle. Stopping is allowed only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case the reason is recorded as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case any partial batch is committed with stuck markers and its state left in "Current batch".
```

## Current batch

Foundation gap "The Dedekind cuts as the reals", step (18): the split
of `Reals/Dedekind`, item 2 of the split request and item 2 of "the
route for the reals" (`docs/process/decisions.md`). State: since step
(17) `R` is the cuts, and every law of `R`, the ring laws included, is
projected from the one opaque structure `R_structure`, which takes
`ExcludedMiddle` and `Univalence` (2,655 of 4,425 audited theorems take
excluded middle, 2,821 univalence). Files: a new
`theories/Hierarchy/LtOrEqOrderedRing.v` (a constructive ordered
field is a strictly ordered ring under "`<` or `=`", no excluded
middle); `theories/Reals/Dedekind.v`, whose commutative ring, strict
order, ordered and strictly ordered ring, `R1_neq_R0`, the ring and
strict-order laws, `INR_add` and `archimedes` take at most
`Univalence`, and whose decidable field, ordered field, Archimedean
field, `Rinv`, `Rlt_trichotomy` and `completeness` take both, built
over the constructive instances so the ring instances stay
convertible; downstream call sites the changed arities break. Tried in
a scratch copy first; the stable `Rle` probed in the same trial (kept
as it is if it breaks more than a mechanical rewrite fixes, with a
backlog line). Counts before and after, with the command, in the
backlog. Sources: the HoTT Book, first edition, section 11.2 (already
cited by `Numbers/Cuts`). Why: the owner's order puts the split right
after the switch.
