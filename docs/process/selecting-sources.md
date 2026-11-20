# Selecting work

**Choose work by finding a gap in the [concept map](../concept-map.md),
not by picking a source.** A session takes the next item of the order
below, reads the sources that item names, and ports or re-proves onto
Quince's hierarchy. A source is reference material for filling a gap;
it does not decide which gap comes next. Selecting by source rewards
whatever is cheapest to translate: under that rule one day of batches
added about fifty order-theory files on a lattice definition that then
had to be refounded, while the gaps blocking the statistics line were
not started.

## Choosing the next gap

Take the first of these that is not blocked.

1. **A review, when one is due** ([reviewing.md](reviewing.md), "When a
   review is due"). Fixing defects does not find them, so the process
   looks for them on a schedule.
2. **A known defect**, in the order the concept map lists them under
   "Known defects". Every file added on top of a defect makes it
   costlier to fix. An entry marked `Waits:`, a cosmetic finding in a
   widely imported file, is passed over until three waiting entries are
   open ([reviewing.md](reviewing.md), "Cosmetic findings").
3. **An open foundation gap**, in the order the concept map lists them
   under "Open foundation gaps". A gap is work that blocks several
   rows, or work the owner asked for that is not a map row: a tactic, a
   check, a change across the library. The session that records an
   owner's request enters its work there the same day
   ([decisions.md](decisions.md), "When a decision arrives"), because
   selection reads the map and not `decisions.md`.
4. **The next absent row whose prerequisites are present**, in four
   passes, each in its listed order:
   1. the rows [the Coq-HoTT inventory](../sources/coq-hott-inventory.md)
      lists, in the inventory's order (owner, 2026-10-21: they port
      quickly and give tools for later work);
   2. the rows of section 32 marked "closed-core decision 2026-10-23"
      (owner, 2026-10-23, [kernel.md](../standards/kernel.md));
   3. the other rows without a "citation sweep" or "candidates' sort"
      mark, in map order;
   4. the rows with such a mark, in map order (owner, 2026-11-13).

   The batch that lands the last row of pass 1 or 2 deletes that pass
   from this list.

**Prerequisites come first.** When a row of pass 3 needs a marked row,
port the marked row before it.

**Blocked.** A row is blocked when a prerequisite row is absent, or
when the backlog records an obstacle for it; search
[backlog.md](backlog.md) for the row's name before planning. Record a
newly found blocker as a dated backlog line and take the next item
instead. A row that waits for the owner goes under "Questions for the
owner" there.

**Hints.** When the chosen row links a hint in
[docs/hints/](../hints/README.md), read the hint before writing the
plan.

**Candidates are sorted on demand** (owner, 2026-11-13), not on a
schedule. A section's unsorted candidates under
[citation-sweep/](../sources/citation-sweep/) are sorted in two cases:
when a chosen row needs a prerequisite the map lacks (look for it there
and add it as a row, as part of that row's batch), and when pass 4
reaches a section whose marked rows are all taken (a batch of its own,
by [entry/citation-sweep.md](entry/citation-sweep.md)).

**StatProofBook rows that need measure theory** (owner, 2026-11-19).
`StatsBook/` may not import `Measure/` or `Probability/`, and that
stays. A row of section 6 blocked by it is proved in `Probability/`,
with its statement taken from Mathlib (statements only, as
[licensing.md](../standards/licensing.md) allows) or written fresh. Its
map row then points at the `Probability/` theorem and says the
StatProofBook page is not adapted. Such rows are taken in map order,
when selection reaches them. If a statement has no Mathlib counterpart
and cannot be written without adapting the page, record it in the
backlog and skip the row.

## Using a source for a gap

Before porting from a source for the first time:

1. Pass the license gate in [licensing.md](../standards/licensing.md)
   and record it in the source's own file under `docs/sources/ledger/`,
   listed in the index `docs/sources/ledger.md`. A source that fails
   the gate is not ported.
2. Pin the upstream commit the port reads from, in that ledger file.
   Later ports from the same source may use a newer commit; each file's
   row says which.
3. Read the whole upstream module before writing, and the Quince files
   the port lands on by their statements, so the port lands on the
   existing definitions and not beside them.

When two sources cover the same row, port the one whose definitions are
closest to Quince's hierarchy, then prove agreement with the other
where the notions differ. Record which was kept and why in the ledger.

**Prefer re-proving over importing.** Quince carries its own copy of
every result above the kernel line, so the library has one hierarchy
and one build. The kernel itself is imported and trusted
([kernel.md](../standards/kernel.md)).

## Sizing a batch

A batch is one map row, one defect class (fixed across the whole
library, [reviewing.md](reviewing.md)), one step of a foundation gap, or
one review, whichever the order above selects. It is not a count of
files. A row that needs more than about ten files is split into
sub-rows in the map before work starts, so each session lands a whole
row.

Several small marked rows may land in one batch (owner, 2026-11-13).
When rows of one section that carry a "citation sweep" or "candidates'
sort" mark draw on the same source, a batch may take up to four of
them, within the same limit of about ten files. Each row still gets its
own ledger row, Examples and map update. The batch is one commit, and
it counts once towards reviews and audits.

A mechanical change across many files (binders moved, an import
dropped, a name changed) is sized by its own rules, in
[entry/mechanical-change.md](entry/mechanical-change.md).
