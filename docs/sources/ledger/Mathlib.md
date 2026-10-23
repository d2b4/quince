# Mathlib

- Upstream: <https://github.com/leanprover-community/mathlib4>
- License: Apache-2.0, `LICENSE` in the repository, read 2026-10-22 at
  the commit below; kept verbatim in `docs/sources/licenses/Mathlib.md`.
  It permits derivative work. Obligations (4(a)–(c)): the license
  travels with the files; an adapted file stays Apache-2.0, says in a
  `Changes:` line that it was changed, and keeps the upstream file's
  copyright line. No `NOTICE` file, no share-alike.
- Commit first read: `56a005855ea17e0b0958f73ec801ae140b0a1679`
  (2026-10-13).
- Route: the Lean statements and proof plans are read and the proofs
  written onto Quince's hierarchy and the kernel's notions. A file that
  takes only statements from Mathlib and proves them its own way is
  original: MIT, its row in the `Original-` ledger file, its header and
  note naming the Mathlib modules it follows.

| Mathlib module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
