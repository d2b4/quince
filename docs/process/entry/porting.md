# Entry: porting

A porting batch fills one map row or one step of a foundation gap: new
`.v` files on the existing hierarchy, each with its header, ledger row
and examples. The steps common to every batch are in the
[README](README.md).

## Read

1. "Using a source for a gap" and "Sizing a batch" in
   [selecting-sources.md](../selecting-sources.md).
2. The row in its section file under
   [concept-map/](../../concept-map.md), with its prerequisites, and the
   hint it links in [hints/](../../hints/README.md), before the plan.
3. [porting-workflow.md](../porting-workflow.md): the steps for one
   file.
4. The standards a new file must meet:
   - [file-layout.md](../../standards/file-layout.md): the header;
   - [hierarchy.md](../../standards/hierarchy.md): unbundled `IsX`
     classes over an explicit carrier;
   - [naming.md](../../standards/naming.md);
   - [proofs.md](../../standards/proofs.md): tactics, and what a
     theorem may assume;
   - [imports-and-layers.md](../../standards/imports-and-layers.md):
     the import rules, and the layer table's row for the file's
     directory.
5. "Files" and "Where a new row goes" in the ledger index
   [ledger.md](../../sources/ledger.md).
6. The upstream module whole, and the Quince files the port lands on, by
   their statements (the `rocq-search` skill).
7. [review-checklist.md](../review-checklist.md) before the commit.

Read when the batch needs it:

- [licensing.md](../../standards/licensing.md), for a source not used
  before: it passes the gate before its first file is written.
- [kernel.md](../../standards/kernel.md), when the batch re-proves a
  Coq-HoTT module or the kernel-line check fails. The script checks
  which Coq-HoTT modules a file may import.
- [foundation-and-build.md](../../standards/foundation-and-build.md),
  when a universe or a slow elaboration gets in the way.

Not needed: the review and audit rules (unless the audit is due), the
citation sweep's files, and the pitfalls until a step fails.

## Leave behind

- The `.v` files, each with its header, a `License:` line and an
  `Example` per new definition; at most one file with `Admitted`, marked
  `TODO: stuck`, with a backlog line naming what was tried.
- A ledger row per file, with the upstream line count and port kind.
- The row's state in its map file; the hint updated where the batch
  departed from it; the backlog lines the batch resolves removed.
