# Entry: porting

A porting batch fills one map node or one foundation gap: new `.v`
files on the existing hierarchy, each with its header, ledger row and
examples. The steps common to every batch are in the
[README](README.md).

## Read

1. "Choosing the next gap", "Using a source for a gap" and "Sizing a
   batch" in [selecting-sources.md](../selecting-sources.md).
2. The node's row in its section file under
   [concept-map/](../../concept-map.md), with its prerequisites, and the
   hint it links in [hints/](../../hints/README.md), before the plan.
3. [porting-workflow.md](../porting-workflow.md): the steps for one
   file.
4. The rules, from [standards/README.md](../../standards/README.md):
   [hierarchy.md](../../standards/hierarchy.md) (unbundled `IsX`
   classes), [kernel.md](../../standards/kernel.md) (the line no file
   names a declaration above),
   [imports-and-layers.md](../../standards/imports-and-layers.md),
   [file-layout.md](../../standards/file-layout.md),
   [naming.md](../../standards/naming.md) and
   [proofs.md](../../standards/proofs.md).
5. [source-attribution.md](../source-attribution.md) for the header and
   the ledger row; the index [ledger.md](../../sources/ledger.md) for the
   source's ledger file. For a source not used before,
   [licensing.md](../../standards/licensing.md) first: it passes the gate
   before its first file is written.
6. The upstream module whole, and the Quince files the port lands on, by
   their statements (the `rocq-search` skill).
7. [review-checklist.md](../review-checklist.md) before the commit,
   including the citation check: each numbered result the header cites
   is stated as cited, or the header names each difference.

Not needed: the review and audit rules (unless the audit is due), the
citation sweep's files, and the pitfalls until a step fails.

## Leave behind

- The `.v` files, each with its header, a `License:` line and an
  `Example` per new definition; at most one file with `Admitted`, marked
  `TODO: stuck`, with a backlog line naming what was tried.
- A ledger row per file, with the upstream line count and port kind.
- The node's state in its map file; the hint updated where the batch
  departed from it; the backlog lines the batch resolves removed.
