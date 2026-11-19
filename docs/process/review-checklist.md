# Review checklist

Before a commit to `main`:

- `make verify` exits 0 (toolchain pins, full build, standards script),
  run through `python3 scripts/verify.py`.
- Each new or changed `.v` file's header names its source and layer, and
  matches its ledger row. It states facts about its own file only: no
  file that imports it, no other place its content lives, no count a
  script could compute; a changed file loses any such reference it had.
- Every numbered result a header, docstring or ledger row cites (a
  theorem, lemma, proposition, equation or page) is stated as the source
  states it, or the citation names each difference: a hypothesis added or
  a proof step assumed, a weaker conclusion, a special case, or one step
  of the cited proof. Check it in the source, read for this commit, not
  recalled; "following Theorem X" for a file that proves part of Theorem
  X is an overstatement.
- No `Admitted` without the `TODO: stuck` marker, and every marked stub
  has a backlog entry.
- No new `Axiom` outside the allow-list; if the allow-list changed, the
  counts in `docs/standards/proofs.md` changed with it.
- The main theorem is a `Theorem`, so `make verify`'s assumption audit
  checks that it rests only on the axioms `audit/allowed-axioms.txt`
  lists; a change to that list is a change to the trust base and the
  commit says why.
- No new file defines a structure `theories/` already has, every new
  structure is an `IsX` class over an explicit carrier
  (`docs/standards/hierarchy.md`), and no import names a declaration
  above the kernel line (`docs/standards/kernel.md`).
- Each new or changed `.v` file imports exactly what it uses
  (`docs/standards/imports-and-layers.md`).
- The concept map node the change fills has its state updated.
- The commit touches the `.v` file, its ledger row, and the concept map
  together.
- A `Review:` commit ([reviewing.md](reviewing.md)) changes no `.v`
  file except to delete a stale derivable reference from a comment
  (owner, 2026-11-19), and each finding in its message has an entry
  under "Known defects" in the concept map.
- A commit that fixes a finding removes its "Known defects" entry and
  names in its message the statements that changed.

If a reviewer cannot run the build, the reviewer asks for the
`make verify` output in the handoff rather than relying on a summary.
