# Quince

Quince is a library of formal proofs ported from several sources into one
foundation: homotopy type theory, as implemented by
[Coq-HoTT](https://github.com/HoTT/Coq-HoTT) on the
[Rocq](https://rocq-prover.org/) prover. Every file compiles with
`-noinit -indices-matter` and imports from `HoTT`, never from the Rocq
standard library except for the ring and field tactic support modules.

[`docs/vision.md`](docs/vision.md) explains why Quince re-proves its
sources instead of importing them and what it commits to.
[`docs/concept-map.md`](docs/concept-map.md) lists the subjects it
intends to cover and the state of each.
[`docs/literature.md`](docs/literature.md) reviews the field's
literature and what each part means for the library.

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
| `theories/Hierarchy/` | Operation classes (`Le`, `Meet`, `Plus`, ...) and their notations; order, lattice, algebra, and ordered-algebra predicates; structure records; finite sums, powers, complete lattices | Coq-HoTT `Classes` (re-proved), UniMath, Mathlib names |
| `theories/Numbers/` | Naturals, integers, and rationals with their ring and order; reals constructed as Dedekind cuts | Coq-HoTT `Classes` implementations (re-proved), HoTT Book section 11.2 |
| `theories/Reals/` | Axiomatic Archimedean ordered field, ring/field tactic bridge, order lemmas, absolute value and distance, completeness | Original, following Rocq Stdlib's axiomatization |
| `theories/Analysis/` | Exponential and logarithm as axiomatic stubs; sequences, series, continuity, derivatives, extreme values, the mean value theorem | Original, statement lists from Rocq Stdlib |
| `theories/StatsBook/` | Probability and statistics theorems: expectation, variance, distributions, entropy, ANOVA, model evidence | StatProofBook |
| `theories/Combinatorics/` | Graph paths, equivalence-relation closure, bounded search, permutations, finite sums, binomial theorem, counting | UniMath, original |
| `theories/OrderTheory/` | Preorders, DCPOs, Scott topology, fixpoint theorems, Galois connections, Knaster-Tarski, well-founded relations, ordinals | UniMath, Coq-HoTT `Sets.Ordinals` (re-proved), original |
| `theories/Categories/` | Precategories, functors, natural transformations, univalent categories, Yoneda, adjunctions, limits | UniMath `CategoryTheory` (re-proved) |
| `theories/Experiments/` | Theorem transport between equivalent specifications | Original |

[`docs/concept-map.md`](docs/concept-map.md) has the state of each
subject; `docs/sources/ledger.md` has exact upstream commits and
licenses.

## License

MIT, see `LICENSE`, with one exception: `theories/StatsBook/` is
CC BY-SA 4.0 because its proofs adapt StatProofBook, and carries its own
`LICENSE`. Every file states its license in its header; upstream
notices are kept verbatim in `docs/sources/licenses/` and listed in
`NOTICE`. The rules are in `docs/standards/licensing.md`.
