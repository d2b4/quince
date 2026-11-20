# Source ledger

Where every file in `theories/` came from. One file per source under
`docs/sources/ledger/`; one row per file. Upstream line counts are `wc -l` of the upstream module at the
row's pinned commit; rows record no Quince line count (dropped on
2026-10-20, at Dan Blick's request, since every refactor made it stale). Port kind:
`mechanical` (imports and tactic names changed only), `adapted` (same
proof shape with new helper lemmas), `reproved` (different proof),
`original` (no upstream proof). The port kind describes the proof, not
the statement. When the statement differs from the source's (a
hypothesis added or dropped, data added, a definition changed), the
note in parentheses begins with `restated:` and says what changed and
why. The marker was introduced on 2026-10-17 and applied to the rows
whose notes already described a change of statement; older rows may
describe one in free text without it.

A row's note says what a reader of the provenance needs: the
`restated:` change, a statement list taken from another source, or a
helper the port added. It does not list the file's declarations; the
file and its header hold them.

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
| `ledger/Original-Analysis.md` | original files of `Analysis/`, `Complex/`, `Complexity/`, `Differential/`, `Fourier/` and `Functional/` |
| `ledger/Original-Measure.md` | original files of `Measure/` |
| `ledger/Original-Probability.md` | original files of `Probability/`, `Statistics/`, `Learning/` and `DeepLearning/` |
| `ledger/Original-Algebra.md` | original files of `Algebra/`, `LinearAlgebra/`, `Tensor/` and `Topology/` |
| `ledger/Original-Optimization.md` | original files of `Optimization/` and `MDP/` |
| `ledger/Original-Logic.md` | original files of `Logic/` |
| `ledger/Original-AnalyticCombinatorics.md` | original files of `AnalyticCombinatorics/` |

## Where a new row goes

A ported file's row goes in its source's file (a FormalML port into
`theories/MDP/` in `FormalML-MDP.md`); an original file's row goes in
the `Original-` file that lists its top-level directory, and a new
top-level directory is added to one of them here and in that file's
first line. A new source gets its own file, opened with the header
block the license gate asks for: URL, licence and where it was read,
route, pinned commit. A file nearing 300 lines is split by top-level
directory, with a line here.

A cell stays under about 120 characters: a longer one keeps its head
and a note number `[n]`, and the rest goes in note `n.` of the
numbered list under the table, so a row stays one readable line.
Notes are numbered from 1 in each file. Sessions read one file and
append to it.
