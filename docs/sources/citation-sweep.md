# Citation sweep

The owner's decision of 2026-11-07 (`docs/process/selecting-sources.md`,
item 0): check that every formal statement matches the numbered result its
header, docstring or ledger row cites, or that the citation names each
difference. The check is the one in `docs/process/review-checklist.md`.
Each file gets one row, with one verdict:

- **matches**: stated as the source states it;
- **differs, says so**: the citation names each added hypothesis, weaker
  conclusion, special case or proof step;
- **overstated, reworded**: the citation claimed more than the file
  proves, and this sweep reworded the header, docstring, ledger row and
  map row to say what it proves;
- **wrong result or page**: the citation names the wrong result,
  edition or page, corrected here;
- **source unread**: the work could not be read; a backlog line asks for
  it.

A row names the source's version and the locator read, and the date.

## Order

1. The files behind present map rows that were split (a row marked
   "split" whose state is present).
2. The files whose ledger row mentions a hypothesis.
3. The rest, by map section.

## Counts

| Verdict | Files |
| --- | --- |
| matches | 1 |
| differs, says so | 4 |
| overstated, reworded | 5 |
| wrong result or page | 0 |
| source unread | 0 |

## Timing

The first sweep batch (2026-11-07), section 23's seven remaining Teschl files behind split
rows, took from 09:24 to 09:30 by the session's clock, reading pp. 36–38 and 42–46 and
rendering four of them, then rewording five files, five ledger rows and two map rows. `make verify` then took seven minutes more. Files
citing one source the session already holds go at about one a minute; a new source adds the
time to get and read it.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Differential/DifferentiableDependence.v` | overstated, reworded | Teschl, author's preliminary version (preface April 2012), Theorem 2.10 and its proof, pp. 46–47, 2026-11-07 | cited Theorem 2.10 for `k = 1`; proves the differentiability step of its proof at one point, with the solutions, a global Lipschitz bound, `A` bounded and continuous, and `uniformly_linearized` assumed. The case that started the sweep |
| `theories/Differential/LinearizeAlong.v` | overstated, reworded | the same, p. 47, (2.52) | `differentiable_dependence_deriv`'s docstring cited Theorem 2.10 for `k = 1`; the header's (2.52) citation matched. `Differential/DependenceSine` (2026-11-07) meets every hypothesis for `x' = sin x` at `0` |
| `theories/Differential/DependenceRemainder.v` | differs, says so | the same, pp. 46–47 | cites the case `k = 1` of the proof, with the remainder bound after (2.52) as the hypothesis `linearizes_along` |
| `theories/Differential/PicardMap.v` | matches | Teschl, author's preliminary version (preface April 2012), section 2.2, (2.11) and (2.13), p. 36, 2026-11-07 | the map `K` of (2.13) on `C([a, b], Rⁿ)` with `t₀ = a`, for a field the header calls jointly continuous on `R × Rⁿ` |
| `theories/Differential/PicardBounds.v` | differs, says so | the same, (2.14)–(2.20), p. 37, rendered 2026-11-07 | the header names the factor `n`; `picard_bound`'s docstring citing (2.15) did not, and now does |
| `theories/Differential/PicardLindelof.v` | overstated, reworded | the same, Theorem 2.2 and its proof, p. 38, rendered 2026-11-07 | the header and ledger named the smaller `T₀` (`n L T₀ < 1`); `picard_lindelof`'s docstring said "Theorem 2.2, existence", and nothing named `f` continuous on all of `R × Rⁿ` (his `U` open) or the missing backward interval. All three now say so |
| `theories/Differential/PicardUnique.v` | overstated, reworded | the same, Theorem 2.2, p. 38, rendered 2026-11-07 | `picard_lindelof_unique` proves uniqueness only among solutions that stay in the ball, which the theorem does not assume; its docstring said "Theorem 2.2, uniqueness". Header, docstring, ledger and map row now name the ball, `T₀` and `U = Rⁿ⁺¹` |
| `theories/Differential/PicardDependence.v` | differs, says so | the same, Theorem 2.8 and (2.43), pp. 43–44, rendered 2026-11-07 | the header names `n L` and `f` Lipschitz on all of `[a, b] × Rⁿ`, Teschl's set `V` taken as `[a, b] × Rⁿ`; the docstring and ledger row now name `V` too |
| `theories/Differential/VariationalEquation.v` | overstated, reworded | the same, (2.49)–(2.50), p. 46, rendered 2026-11-07 | the solutions `Ψ v` are hypotheses, not constructed, and they are vectors where (2.50) solves for the matrix from `I`; nothing said so. Header, ledger and map row now do |
| `theories/Analysis/Gronwall.v` | differs, says so | the same, Lemma 2.7, p. 42, and (2.37)–(2.38) with `γ = 0`, p. 43, rendered 2026-11-07 | the header names the constant case and a continuous `φ`; the ledger row now names `φ` continuous on `R` too |
