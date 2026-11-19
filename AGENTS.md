# AGENTS.md

Guidance for coding agents working in Quince. `CLAUDE.md` is a symlink to
this file.

## What this is

A library of mathematics in homotopy type theory in Rocq, written by
coding-agent sessions from the mathematical literature. The library is
`theories/` (namespace `Quince`). The rules it must satisfy are in
`docs/standards/`; the way work is chosen and recorded is in
`docs/process/`; the work each file follows is recorded in
`docs/sources/`.

## Start here

- To know what the library is for and what to build next: `docs/vision.md`,
  then `docs/concept-map.md`. Choose work by finding a gap in the map,
  not by picking a source to translate. The field's literature, with
  what each part means for Quince, is `docs/literature.md`.
- To build or check: `make`, then `python3 scripts/verify.py`, which runs
  `make verify` in the foreground and prints only what failed; do not run
  it in the background and poll. If `make` fails with a missing `rocq`,
  run `make setup` first (it creates `./_opam`).
- To learn a module's API or a lemma's statement, or to find a lemma by
  its type: the `rocq-search` skill (`.claude/skills/rocq-search/SKILL.md`)
  runs Rocq's `Search` and `About` over every built module. Use it before
  reading `theories/` with grep, sed or cat.
- Once the batch's kind of work is chosen (by item in
  `docs/process/selecting-sources.md`), read its entry document under
  `docs/process/entry/` and the documents it lists, not every process
  document: `porting.md` (a map node or foundation gap), `review.md`
  (a review, or the audit when due), `citation-sweep.md`, or
  `defect-fix.md`. `docs/process/entry/README.md` has the steps every
  batch shares.
- When a step fails, search the pitfalls by the error text
  (`grep -rn '<words>' docs/process/pitfalls/`) rather than reading
  them at the start; `docs/process/pitfalls.md` indexes them by tool.
- To find where a theorem came from: `docs/sources/ledger.md`.
- To build one file: `opam exec --switch=. -- dune build theories/<path>.vo`.
  Never run `rocq compile` on a file inside `theories/`: dune refuses to
  build while a `.vo` sits next to a source. Compile scratch or truncated
  copies in a temporary directory outside the repository, with the flags
  in `_CoqProject`.

## Rules that apply everywhere

- Never import from Rocq's `Stdlib` (`docs/standards/imports-and-layers.md`).
  The library is built with `-noinit`; Stdlib's `Init` is not loaded. For
  ring and field identities use `cring_paths` and `cfield_paths`.
- Never commit `Admitted` to `main` without the `TODO: stuck` marker, and
  never add an `Axiom` outside the files listed in
  `scripts/check_standards.py`.
- Every new `.v` file needs a `(** ... *)` header with the source,
  layer, and a `License:` line, and a row in its
  source's file under `docs/sources/ledger/` (the index
  `docs/sources/ledger.md` says which). dune finds every file under `theories/`;
  `_CoqProject` lists no files. A new source passes the license gate in
  `docs/standards/licensing.md` before its first file is written.
- Run `make verify` before handoff. It runs the toolchain pin check, the
  full build, the tests in `scripts/test_check_standards.py`,
  `scripts/test_verify.py` and the `rocq-search` skill's,
  `scripts/check_standards.py`, and the assumption audit
  `scripts/check_assumptions.py` (with its tests), which fails when a
  `Theorem` rests on an axiom `audit/allowed-axioms.txt` does not list,
  or takes `ExcludedMiddle` without using it and is not listed in
  `audit/lem-exceptions.txt`.
- Do not edit `_opam/`, `_build/`, or the lock file by hand. Change
  `quince.opam`, then run `make setup` and `make lock`.

## Interactive proving

Prefer stepping through proofs with coq-lsp (installed in `./_opam`) over
blind compile-edit cycles. The editor or MCP client must pick up
`_CoqProject` from the repository root so `-noinit -indices-matter` apply;
it maps `Quince` to `_build/default/theories`, so run `make` first.
