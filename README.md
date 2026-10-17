# Quince

Quince is a library of formal proofs ported from several sources into one
foundation: homotopy type theory, as implemented by
[Coq-HoTT](https://github.com/HoTT/Coq-HoTT) on the
[Rocq](https://rocq-prover.org/) prover. Every file compiles with
`-noinit -indices-matter` and imports from `HoTT`, never from the Rocq
standard library except for the ring and field tactic support modules.

The vision, and what distinguishes Quince from the libraries it draws
on, is in [`docs/vision.md`](docs/vision.md); what it intends to cover
is in [`docs/concept-map.md`](docs/concept-map.md); the literature the
library draws on is reviewed in [`docs/literature.md`](docs/literature.md).

## Build

```bash
make setup     # one-time: create ./_opam and install the pinned toolchain
make           # compile theories/ (parallel: make -j)
make verify    # toolchain pins + full build + standards checks
```

`make setup` needs `opam`, `git`, and `make` on the PATH and takes tens of
minutes the first time because it builds OCaml, Rocq, and Coq-HoTT from
source. The exact versions live in `quince.opam` and `quince.opam.locked`.

## Layout

| Path | What it holds |
| --- | --- |
| `theories/` | The library, namespace `Quince`, one subject per directory |
| `docs/standards/` | Coding standards the library must satisfy |
| `docs/process/` | How proofs are selected, ported, reviewed, and recorded |
| `docs/sources/` | Where each ported proof came from and under what license |
| `scripts/` | Setup, toolchain verification, and standards checks |
| `AGENTS.md` | Routing for coding agents |

## Contents

| Directory | Subject | Source |
| --- | --- | --- |
| `theories/Hierarchy/` | Operation classes (`Le`, `Meet`, `Plus`, ...), their notations, and the lattice tower from semilattices through Boolean and Heyting algebras | Coq-HoTT `Classes` (re-proved), UniMath |
| `theories/Reals/` | Axiomatic Archimedean ordered field, ring/field tactic bridge, order lemmas, partial constructive rationals | Original, following Rocq Stdlib's axiomatization |
| `theories/Analysis/` | Exponential and logarithm as axiomatic stubs (six axioms), real powers and square roots defined from them | Original, statement list from Rocq Stdlib |
| `theories/StatsBook/` | 27 elementary probability and statistics theorems | StatProofBook |
| `theories/Combinatorics/` | Graph paths, equivalence-relation closure, bounded search | UniMath |
| `theories/OrderTheory/` | Preorders, directed sets, DCPOs and the way-below relation | UniMath |
| `theories/Experiments/` | Theorem transport between equivalent specifications | Original |

See `docs/sources/ledger.md` for exact upstream commits and licenses.

## License

MIT, see `LICENSE`, with one exception: `theories/StatsBook/` is
CC BY-SA 4.0 because its proofs adapt StatProofBook, and carries its own
`LICENSE`. Every file states its license in its header; upstream
notices are kept verbatim in `docs/sources/licenses/` and listed in
`NOTICE`. The rules are in `docs/standards/licensing.md`.
