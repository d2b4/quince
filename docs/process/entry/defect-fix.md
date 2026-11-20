# Entry: defect fix

A fix batch removes one known defect, every instance of its class
across the library, keeping every statement it does not mean to change.
The steps common to every batch are in the [README](README.md). When
one rewrite fixes many files, [mechanical-change.md](mechanical-change.md)
applies too. A cosmetic defect in a widely imported file is not a batch
of its own: "Cosmetic findings" in [reviewing.md](../reviewing.md) says
when it is fixed, and that a batch fixing waiting cosmetic entries fixes
only those entries, not their class across the library.

## Read

1. The defect's entry under "Known defects" in
   [concept-map.md](../../concept-map.md): what is wrong, the files, the
   fix sized to one batch.
2. "Fixing a finding" and "Cosmetic findings" in
   [reviewing.md](../reviewing.md). When the entry says an earlier
   review recorded the same kind of finding, also "From a finding to a
   rule" in [the process README](../README.md).
3. The standard the defect breaks, and the layer table of
   [imports-and-layers.md](../../standards/imports-and-layers.md) for any
   declaration that moves or import that is added; a moved declaration
   never names one above the line in [kernel.md](../../standards/kernel.md).
4. Every instance of the class, found with the `rocq-search` skill
   (`Search` by type finds copies under other names), not only those the
   entry names.
5. The files the fix changes, whole where proofs move.

Not needed: the porting workflow's source steps, the licensing gate and
the citation sweep's files, unless the fix moves a cited result, whose
header and ledger row then move with it.

## Leave behind

- The changed files, with the declaration lines of the statements not
  meant to change identical before and after, and `Print Assumptions`
  of the main theorems the same or smaller.
- The defect's entry deleted from the map, and any backlog line it
  resolves.
- A commit whose subject cites the ID, as `(fixes S22-5)`, and whose
  message names the statements that changed and why.
