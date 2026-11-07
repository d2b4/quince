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
| matches | 0 |
| differs, says so | 1 |
| overstated, reworded | 2 |
| wrong result or page | 0 |
| source unread | 0 |

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Differential/DifferentiableDependence.v` | overstated, reworded | Teschl, author's preliminary version (preface April 2012), Theorem 2.10 and its proof, pp. 46–47, 2026-11-07 | cited Theorem 2.10 for `k = 1`; proves the differentiability step of its proof at one point, with the solutions, a global Lipschitz bound, `A` bounded and continuous, and `uniformly_linearized` assumed. The case that started the sweep |
| `theories/Differential/LinearizeAlong.v` | overstated, reworded | the same, p. 47, (2.52) | `differentiable_dependence_deriv`'s docstring cited Theorem 2.10 for `k = 1`; the header's (2.52) citation matched. `Differential/DependenceSine` (2026-11-07) meets every hypothesis for `x' = sin x` at `0` |
| `theories/Differential/DependenceRemainder.v` | differs, says so | the same, pp. 46–47 | cites the case `k = 1` of the proof, with the remainder bound after (2.52) as the hypothesis `linearizes_along` |
