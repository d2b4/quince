# Review checklist

Before a commit to `main`:

- `make verify` exits 0 (toolchain pins, full build, standards script).
- Each new or changed `.v` file's header names its source and layer, and
  matches its ledger row.
- No `Admitted` without the `TODO: stuck` marker, and every marked stub
  has a backlog entry.
- No new `Axiom` outside the allow-list; if the allow-list changed, the
  counts in `docs/standards/proofs.md` changed with it.
- `Print Assumptions <main theorem>.` lists only axioms from
  `Quince.Reals.Axioms` and `Quince.Reals.Ring`, or `Funext`/`Univalence`
  taken as section hypotheses.
- The commit touches the `.v` file, its `_CoqProject` line, and its
  ledger row together.

A reviewer who cannot run the build asks for the `make verify` output
in the handoff rather than taking the summary's word for it.
