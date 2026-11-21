# Source ledger

Where every file in `theories/` came from. Each file's header says it
in `Provenance:` lines ([file-layout.md](../standards/file-layout.md),
item 4), and `python3 scripts/ledger.py --write` generates the tables
under `docs/sources/ledger/` from them: one file per source, one row per
file and source, sorted by file (owner, 2026-11-20, evening, so that a
rename or a move costs no ledger edit). `scripts/check_standards.py`
fails when a table is not the one the headers give. The text above each
table is written by hand: the source's URL, licence, route and pinned
commit. The rows' notes were dropped on 2026-11-20; git keeps them.

Upstream line counts are `wc -l` of the upstream module at the line's
commit; rows record no Quince line count (dropped on 2026-10-20, at Dan
Blick's request, since every refactor made it stale). Port kind:
`mechanical` (imports and tactic names changed only), `adapted` (same
proof shape with new helper lemmas), `reproved` (different proof), and
for an original file `Provenance: original.` (no upstream proof). The
port kind describes the proof, not the statement; a statement that
differs from the source's is said in the header
([file-layout.md](../standards/file-layout.md), item 2).

The first 41 files were ported in an earlier, private experiment and
moved here on 2026-10-16 under the `Quince` namespace.

## Files

| File | Rows for |
| --- | --- |
| `ledger/StatProofBook.md` | StatProofBook pages, `theories/StatsBook/`; URL, licence, route, pinned commit |
| `ledger/UniMath.md` | UniMath modules; URL, licence, pinned commit |
| `ledger/Coq-HoTT.md` | Coq-HoTT modules above the kernel line; URL, licence, pinned commit |
| `ledger/FormalML.md` | FormalML modules outside `theories/MDP/`; URL, licence, exclusions, pinned commit |
| `ledger/FormalML-MDP.md` | FormalML modules ported into `theories/MDP/` |
| `ledger/agda-unimath.md` | agda-unimath modules; URL, licence, pinned commit |
| `ledger/Mathlib.md` | Mathlib modules adapted (Apache-2.0 files); URL, licence, pinned commit |
| `ledger/Original.md` | what "original" covers, and the history of the original files; no rows |
| `ledger/Original-Foundations.md` | original files of `Hierarchy/`, `Numbers/`, `Reals/`, `OrderTheory/`, `Combinatorics/`, `NumberTheory/`, `Categories/`, `TypeTheory/`, `SyntheticHomotopy/`, `Experiments/` and `Smoke.v` |
| `ledger/Original-Analysis.md` | original files of `Analysis/`, `Complex/`, `Complexity/`, `Differential/`, `Fourier/`, `Functional/` and `PDE/` |
| `ledger/Original-Measure.md` | original files of `Measure/` |
| `ledger/Original-Probability.md` | original files of `Probability/`, `Statistics/`, `Learning/` and `DeepLearning/` |
| `ledger/Original-Algebra.md` | original files of `Algebra/`, `LinearAlgebra/`, `Tensor/` and `Topology/` |
| `ledger/Original-Optimization.md` | original files of `Optimization/` and `MDP/` |
| `ledger/Original-Logic.md` | original files of `Logic/` |
| `ledger/Original-AnalyticCombinatorics.md` | original files of `AnalyticCombinatorics/` |

## Where a new row goes

A ported file's `Provenance:` line names its source's ledger file as
`<source>` (a FormalML port into `theories/MDP/` names `FormalML-MDP`);
an original file's row goes in the `Original-` file that lists its
top-level directory here, and a new top-level directory is added to one
of them here and in that file's first line. A new source gets its own
file, listed here and opened with the header block the license gate
asks for (URL, licence and where it was read, route, pinned commit) and
the table's header line, `| <source> module | Quince file | Upstream
lines | Port kind |`; `scripts/ledger.py --write` fills the rows.
