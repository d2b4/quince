# The constructive route for the reals

The plan the owner asked for on 2026-11-18 ([decisions.md](../process/decisions.md),
"the route for the reals", item 3, and its addendum "stable goals before
rewrites"): take excluded middle off the theorems over the reals that
do not need it, piece by piece, each piece with a rough cost, ordered by
how many theorems it frees, measured as the work goes. It is step (20)
of the foundation gap "The Dedekind cuts as the reals"
([concept map](../concept-map.md), "Open foundation gaps").

## The counts, 2026-11-18 (at `87f0a76c`)

Commands, after `make verify` (which writes the audit's output):
`python3 scripts/lem_conclusions.py` for the table below,
`--heads` for the definitions, `--list` for every theorem with its kind.
The script takes each audited `Theorem` that reaches
`ExcludedMiddle.LEM` and reads its type, as `Check` prints it with
implicit arguments; `make verify`'s own summary gives the totals.

Of 4,425 audited theorems, 2,577 take excluded middle and 2,575 use it
(the two others are the exceptions of `audit/lem-exceptions.txt`);
2,821 take univalence. By the kind of conclusion, with how many of each
have a statement that itself uses excluded middle (a classical
definition applied in it) and how many use it in the proof alone:

| Conclusion | Theorems | Statement uses it | Proof only |
| --- | --- | --- | --- |
| `=` in `R` | 493 | 473 | 20 |
| `≤` in `R` | 429 | 411 | 18 |
| `=` between functions into `R` | 19 | 19 | 0 |
| a negation | 8 | 8 | 0 |
| **stable, together** | **949** | **911** | **38** |
| an existence (sigma or truncation) | 372 | 323 | 49 |
| `=` in another type | 319 | 309 | 10 |
| `≤` in another type (mostly `ennreal`) | 28 | 28 | 0 |
| `<` in `R` | 19 | 17 | 2 |
| a disjunction | 4 | 1 | 3 |
| another head (`ae` 95, `Un_cv` 77, `derivable_pt_lim` 45, ... 207 heads) | 884 | 789 | 95 |

The definitions statements apply to their excluded-middle binder,
directly, by the number of theorems naming each (the first ten of
1,059 distinct ones): `Rinv` 415, `Rabs` 406, `Borel.measurable_R` 394,
`IsProbabilityMeasure` 306, `IsMeasure` 290, `Un_cv` 196,
`LebesgueExpectation.pmeasure` 175, `IsIntegrable` 159, `integral` 146,
`LpSpace.Lp` 131. Of the 2,378 statements that use it, 23 name `Rabs`
and nothing else classical, 19 only `Rinv`, 48 only those two, and 94
only `Rinv` and the `Rabs` family (`Rabs`, `Rdist`, `Rmax`, `Rmin`,
`Un_cv`, `continuity_pt`, `derivable_pt_lim`).

## What the counts say

- **Statements, not proofs, carry excluded middle.** 2,378 of 2,575
  theorems use it in their statement, through a classical definition;
  a constructive proof cannot remove it from them. Stable goals help
  only the 197 whose proof alone uses it, 38 of them with a stable
  conclusion.
- **A theorem is freed only when every definition its statement names
  is.** Most statements name several of the 1,059; one piece
  alone frees few theorems directly (at most 94 for `Rabs` and `Rinv`
  together). The pieces below free definitions first; the theorems
  follow when the chains under them are free.
- **Some definitions take it only through a proof of a constructive
  fact.** `MDP/Pmf.pmf_ret` takes it through `Reals/Inequalities.Rlt_0_1`,
  proved by trichotomy, though `0 < 1` holds in the cuts' constructive
  strictly ordered ring (step (18)). Such uses are the cheapest to
  remove; how many there are is not yet measured.
- **`Rabs` is the root of most of the analysis.** `Rdist` is
  `Rabs (x - y)` (`Reals/Dist`), the reals' topology `open_R` is
  `open_metric Rdist` (`Topology/RealMetric`), and `measurable_R` is its
  Borel algebra, so `measurable_R` (394), `Un_cv`, `continuity_pt` and
  `derivable_pt_lim` all rest on `Rabs`, which is defined by
  `Rle_lt_dec` (`Reals/Abs`).

## The pieces, in order

Each piece ends with the counts again (both commands above) recorded in
the backlog. If a piece costs far more than planned here, the backlog
says so and the owner is asked before the next.

0. **The stable `Rle`, a scratch trial** (backlog, 2026-11-18). Today
   `Rle x y := (x < y) + (x = y)`, under which `0 ≤ |x|` and `x ≤ max x y`
   have no constructive proof, so a constructive `Rabs` needs `Rle`
   stable first: `cut_le` (`Numbers/CutsOrder`) or `~ (y < x)`.
   `R_structure`, `completeness` and `Hierarchy/LtOrEqOrderedRing` are
   stated at "`<` or `=`"; every proof that destructs a hypothesis
   `x ≤ y` breaks. The trial records what breaks and how much; if more
   than a mechanical rewrite fixes, `Rle` stays and the owner is asked
   (addendum, item 3). Cost: unknown until the trial; the rebuild alone
   is the whole library (about 3,000 files, three `dune build -j4` calls
   of up to 580 s).
1. **Classical proofs of constructive facts in `Reals/`**: `Rlt_0_1` and
   the like, reproved from the constructive instances of step (18).
   First measure them: the lemmas of `Reals/` that reach
   `ExcludedMiddle.LEM` but whose statement names no classical
   definition. Cost: small per lemma; one rebuild of the library per
   batch.
2. **`Rabs`, `Rmax`, `Rmin`** as the cuts' maximum (`Numbers/CutsMinMax`:
   `|x| = max x (-x)`), after piece 0; their lemmas reproved under the
   stable `Rle`. Then `Rdist`, `open_R`, `measurable_R`, `Un_cv`,
   `continuity_pt` and `derivable_pt_lim` lose the binder where nothing
   else in them is classical. Cost: `Reals/Abs`, `MinMax`,
   `AbsTriangle` and `Dist` rewritten; the callers that destruct
   `Rabs` by its cases.
3. **Division by an apart element** (`Numbers/CutsInv`), the total
   `Rinv` kept in the classical layer: first measure how many of the
   415 statements divide by a numeral or a successor (`x / 2`,
   `/ INR (S n)`), which an apart inverse covers with a proof the
   statement need not mention. Cost: each such statement restated, or a
   constant per denominator.
4. **`linarith` without trichotomy on a stable goal**, for the 197
   theorems whose proof alone uses excluded middle (38 with a stable
   conclusion): a lemma `stable_trichotomy` and the tactic around it
   (addendum, item 1). Cost: one tactic file; the gain is bounded by
   197.
5. **Not planned yet: the measures.** `IsMeasure` (290),
   `IsProbabilityMeasure` (306), `integral` and the extended reals
   (`ennreal`, `Measure/ExtendedReal`: a non-negative real or infinity,
   whose operations decide which). Their excluded middle is in their
   definitions; they wait for pieces 0–3 and a measurement of what they
   still use.

## Weaker principles (not asked now)

The positive conclusions that will keep excluded middle (existences 372,
`<` 19, disjunctions 4) and the limits whose definitions decide the
order are candidates for LPO or WLPO instead of excluded middle
(addendum, item 4): `Rle_lt_dec` and trichotomy are LPO for the cuts,
and what the extended reals' operations decide is to be read when
piece 5 is planned. Noted for the owner; no work planned.
