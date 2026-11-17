# Original: analytic combinatorics

Rows for the original files (no upstream proof) under `theories/AnalyticCombinatorics/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/AnalyticCombinatorics/FormalPowerSeries.v` | original over `Hierarchy/RangeSum` (S1, S2: the series, sum and convolution product; constants, `z`, tail, shift; the step lemmas) [1] |
| `theories/AnalyticCombinatorics/FpsRing.v` | original over `AnalyticCombinatorics/FormalPowerSeries`, after `Algebra/PolyRing` (S2: the commutative ring; constants a ring map; `z·f` the shift) [1] |

Notes:

1. (Formal power series (f1), lemmas 1–6 of docs/hints/30-analytic-combinatorics.md, Formal power series, written there, following P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (Cambridge University Press, 2009; the book-site PDF with headers dated 2008/10/3), appendix A.5, (11), p. 730, and the first display of p. 731 (rendered 2026-11-17), and (9), p. 19. The book takes a ring `K` of coefficients and calls `K[[z]]` a ring without proof; Quince takes a commutative ring and proves the laws. A series is a one-field record over `nat -> R`, so that no instance on functions applies to it; the laws are proved on coefficients without `Funext`, and the ring instance takes `Funext`. No `ExcludedMiddle`.)
