# Review checklist

Before a commit to `main`:

- `make verify` exits 0 (toolchain pins, full build, standards script).
- Each new or changed `.v` file's header names its source and layer, and
  matches its ledger row.
- No `Admitted` without the `TODO: stuck` marker, and every marked stub
  has a backlog entry.
- No new `Axiom` outside the allow-list; if the allow-list changed, the
  counts in `docs/standards/proofs.md` changed with it.
- `Print Assumptions <main theorem>.` lists only axioms declared in the
  allow-listed files, or `Funext`, `Univalence`, or `ExcludedMiddle`
  taken as section hypotheses.
- No new file defines a structure `theories/` already has, every new
  structure is an `IsX` class over an explicit carrier
  (`docs/standards/hierarchy.md`), and no import names a declaration
  above the kernel line (`docs/standards/kernel.md`).
- The concept map node the change fills has its state updated.
- The commit touches the `.v` file, its ledger row, and the concept map
  together.
- A `Review:` commit ([reviewing.md](reviewing.md)) changes no `.v`
  file, and each finding in its message has an entry under "Known
  defects" in the concept map.
- A commit that fixes a finding removes or closes its "Known defects"
  entry and names in its message the statements that changed.

If a reviewer cannot run the build, the reviewer asks for the
`make verify` output in the handoff rather than relying on a summary.
