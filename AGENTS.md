# AGENTS.md

Guidance for coding agents working in Quince. `CLAUDE.md` is a symlink to
this file.

## What this is

A library of proofs ported to homotopy type theory in Rocq. The library
is `theories/` (namespace `Quince`). The rules it must satisfy are in
`docs/standards/`; the way work is chosen and recorded is in
`docs/process/`; the origin of every ported proof is in `docs/sources/`.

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
- To add or change a proof: read `docs/standards/README.md` (the rules)
  and `docs/process/porting-workflow.md` (the steps), then the file
  headers in the directory you are changing.
- To find where a theorem came from: `docs/sources/ledger.md`.
- To build one file: `opam exec --switch=. -- dune build theories/<path>.vo`.
  Never run `rocq compile` on a file inside `theories/`: dune refuses to
  build while a `.vo` sits next to a source. Compile scratch or truncated
  copies in a temporary directory outside the repository, with the flags
  in `_CoqProject`.

## Rules that apply everywhere

- Never import from `Stdlib` except the ring/field tactic modules listed
  in `docs/standards/imports-and-layers.md`. The library is built with
  `-noinit`; Stdlib's `Init` is not loaded.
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
  `Theorem` rests on an axiom `audit/allowed-axioms.txt` does not list.
- Do not edit `_opam/`, `_build/`, or the lock file by hand. Change
  `quince.opam`, then run `make setup` and `make lock`.

## Interactive proving

Prefer stepping through proofs with coq-lsp (installed in `./_opam`) over
blind compile-edit cycles. The editor or MCP client must pick up
`_CoqProject` from the repository root so `-noinit -indices-matter` apply;
it maps `Quince` to `_build/default/theories`, so run `make` first.
