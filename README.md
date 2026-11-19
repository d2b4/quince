# Quince

Quince is a Rocq library of mathematics in homotopy type theory, built on
the [Coq-HoTT](https://github.com/HoTT/Coq-HoTT) library. Its subjects
include order theory, algebra, analysis, topology, measure theory,
probability and statistics, category theory and Markov decision
processes. [`docs/concept-map.md`](docs/concept-map.md) lists each
subject the library covers or plans to cover, and its state.

Some files are translated from Coq-HoTT, UniMath, FormalML or the Book of
Statistical Proofs, and the others were written for Quince. Each file's
header says which, and names the work it follows. The source ledger
lists every file with its source, and the upstream commit each library
was read at; [`docs/sources/ledger.md`](docs/sources/ledger.md) is its
index. [`docs/vision.md`](docs/vision.md) explains what the project is
for and why Quince proves its results again instead of importing them.

## Build

```bash
make setup     # once: create ./_opam and build the pinned toolchain
make           # compile theories/ with dune
make verify    # check the toolchain pins, build, and run the standards checks
```

`make setup` needs `opam`, `git` and `make`. The first run takes tens of
minutes, because it builds OCaml, Rocq and Coq-HoTT from source. The
versions are pinned in `quince.opam` and `quince.opam.locked`.
`make verify` also needs `python3`.

## Rules

The rules every file follows are in [`docs/standards/`](docs/standards/),
and `make verify` checks them. Among them:

- Files compile with `-noinit -indices-matter` and import from `HoTT`,
  never from the Rocq standard library.
- Each structure, such as a lattice, a ring or a DCPO, is defined once and
  extends the structures it refines (`docs/standards/hierarchy.md`).
- A theorem that needs univalence, function extensionality or excluded
  middle takes it as a hypothesis. No file declares an axiom: the real
  numbers are the Dedekind cuts (`theories/Reals/Dedekind.v`). Today
  their inverse, order decision and completeness take excluded middle
  and univalence, so most theorems over the reals take both; work to
  take them only where used is under way.

## How the library is developed

Most commits are made by unattended coding-agent sessions. Each session
reads [`GOAL.md`](GOAL.md), plans a batch of work, builds it, and commits
it once `make verify` passes. [`docs/process/`](docs/process/) describes
how a session chooses, ports, reviews and records its work.

## License

Each file states its license in its header. Files written for Quince are
under the MIT license in [`LICENSE`](LICENSE). A translated file keeps
its source's license: the UniMath license, BSD 2-clause for Coq-HoTT,
Apache-2.0 for FormalML, or CC BY-SA 4.0 for the Book of Statistical
Proofs. [`NOTICE`](NOTICE) lists the sources, and their license texts
are in `docs/sources/licenses/`. The licensing rules are in
`docs/standards/licensing.md`.
