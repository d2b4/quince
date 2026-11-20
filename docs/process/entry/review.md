# Entry: review and audit

A review reads one landed section of the map and records what it finds
as known defects. The audit checks one file against its source to
estimate the rate of undetected errors; it rides with whichever batch
comes next when due, so any kind of batch may carry one. The steps
common to every batch are in the [README](README.md).

## Read, for a review

1. [reviewing.md](../reviewing.md), all of it except "The audit" (below)
   and "Fixing a finding".
2. The section's map file under [concept-map/](../../concept-map.md),
   and "Open foundation gaps" and "Known defects" in
   [concept-map.md](../../concept-map.md).
3. The standards a finding may cite, from
   [standards/README.md](../../standards/README.md): mostly
   [hierarchy.md](../../standards/hierarchy.md),
   [imports-and-layers.md](../../standards/imports-and-layers.md),
   [naming.md](../../standards/naming.md) and
   [file-layout.md](../../standards/file-layout.md).
4. The section's files, by their statements: the `rocq-search` skill
   lists a module's declarations; read a proof only where a signal
   points at it.
5. The pitfalls file being consolidated, from the index
   [pitfalls.md](../pitfalls.md).

## Read, for the audit

1. "The audit" in [reviewing.md](../reviewing.md): which file, what is
   checked, what happens, the record and the estimate.
2. [audit-log.md](../../sources/audit-log.md): the earlier audits, for
   the totals.
3. The citation line of [review-checklist.md](../review-checklist.md).
4. The chosen file's main statements, then the cited result in the
   source, read in the work itself.

## Leave behind

- A review: what "What a review produces" in
  [reviewing.md](../reviewing.md) lists.
- An audit: a line in the audit log; a small error fixed in the batch, a
  larger one recorded as a known defect; the running totals in the
  commit message.
