# Citation sweep, section 5: Analysis

The sweep's verdicts for the files of section 5 of the concept map
([../../concept-map/05-analysis.md](../../concept-map/05-analysis.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), Artin, *The Gamma Function* (transl. Butler, 1964), van Handel's APC 550 notes (2016), Avigad, Hölzl and Serafin, arXiv 1405.7012v3, and Ross, arXiv 1109.1880v1 (batch 39):

- Flajolet and Sedgewick, p. 4: `log n! ∼ n log (n / e)`; section 5, The
  Gamma function (e1). Sort: dropped, a weaker form of Stirling's formula,
  `Stirling`'s `stirling_formula`.
- Flajolet and Sedgewick, p. 744: `Γ (−1/2) = −2√π`; section 5, The Gamma
  function (b3). Sort: in row (The Gamma function (c3)).
- Flajolet and Sedgewick, p. 744: `Γ` continued to the plane, with residue
  `(−1)ᵐ / m!` at `−m`; section 5, The Gamma function (b4). Sort: row (The
  Gamma function (b4b)) added.
- Flajolet and Sedgewick, p. 747, Note B.9: the duplication formula
  `2^(2s−1) Γ s Γ (s + 1/2) = √π Γ (2s)`; section 5, The Gamma function (c2).
  Sort: row (The Gamma function (c2b)) added.
- Flajolet and Sedgewick, p. 747: `Γ (s + 1) = sˢ e⁻ˢ √(2πs) e^(θ/(12s))`,
  `0 < θ < 1`, for `s ≥ 1`; section 5, The Gamma function (e2). Sort: row (The
  Gamma function (e2b)) added.
- Flajolet and Sedgewick, p. 747, Note B.10: `B (p, q) = ∫₀^∞ y^(p−1) /
  (1 + y)^(p+q) dy` and the trigonometric form; section 5, The Gamma
  function (d2). Sort: row (The Gamma function (d2b)) added.
- Artin, Theorem 1.6, p. 7: products and positive limits of log-convex
  functions are log-convex; section 5, The Gamma function (c1). Sort: row (The
  Gamma function (c1b)) added.
- Artin, Theorems 1.9 and 1.10, p. 10: `∫ φ t^(x−1) dt` log-convex for
  positive continuous `φ`; `f (x + c)` and `f (c x)` log-convex with `f`;
  section 5, The Gamma function (c1). Sort: row (The Gamma function (c1b))
  added.
- Artin, p. 19: `g = g 1 · Γ` for any `g` with (1) and (2) of Theorem
  2.1; section 5, The Gamma function (c2). Sort: dropped, `BohrMollerup`'s
  `bohr_mollerup` applied to `g / g 1`; a trivial restatement.
- Artin, (2.14), p. 19: `Γ (1/2) = √π` from `B (1/2, 1/2)` by `t = sin² φ`;
  section 5, The Gamma function (d2). Sort: present, Analysis/BetaGamma
  (`beta_half_half`), with Analysis/GammaHalf (`gamma_half`).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Analysis/TrigSeries.v` | matches | none | cites no numbered result; the series, `cos_0`, `sin_0` as the header says |
| `theories/Analysis/TrigDerivative.v` | matches | none | cites no numbered result; the derivatives under `ExcludedMiddle`, continuity without, as the header says |
| `theories/Analysis/TrigIdentities.v` | matches | none | cites no numbered result; `sin2_cos2`, parity and the addition formulas, as map row (a) says |
| `theories/Analysis/TrigBounds.v` | matches | none | cites no numbered result; the bounds by `1` and 1-Lipschitz |
| `theories/Analysis/CosineSum.v` | matches | none | cites no numbered result; closure under sums and products |
| `theories/Analysis/Reciprocal.v` | matches | none | cites Stdlib `Ranalysis1` for names only |
| `theories/Analysis/CosZero.v` | matches | none | cites no numbered result; the first zero of `cos` in `(0, 2)` |
| `theories/Analysis/Tan.v` | matches | none | cites no numbered result; `π / 2` the least positive zero, as map row (b) says |
| `theories/Analysis/Arctan.v` | matches | none | cites no numbered result; `arctan` as the integral of `1 / (1 + x²)` |
| `theories/Analysis/LnBounds.v` | matches | none | cites no numbered result; ledger note 60's p. 4 is StirlingSequence's |
| `theories/Analysis/StirlingSequence.v` | differs, says so | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), p. 4, rendered 2026-11-07 | p. 4 states `n! ∼ nⁿ e⁻ⁿ √(2πn)`; the header names the step proved, that the limit exists, with its value in `Stirling`. Map row (e1) and ledger note 60 now say so too |
| `theories/Analysis/GammaNat.v` | overstated, reworded | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), appendix B.3, p. 744, (10), (11) and the remark after them, rendered 2026-11-07 | said "the statements are (10) and (11)"; it proves the remark `Γ (n + 1) = n!`, (11) only at `s = n + 1`. Header and ledger note 52 reworded |
| `theories/Analysis/ImproperShift.v` | matches | none | cites no numbered result |
| `theories/Analysis/GammaReal.v` | overstated, reworded | the same, (10), rendered 2026-11-07; Artin, *The Gamma Function* (transl. Butler, 1964), (2.1), pp. 11–12 | their `s` is complex with positive real part, here real; nothing said so. Header, ledger note 54 and map row (b1) now do; Artin's real statement is the file's |
| `theories/Analysis/GammaRecurrence.v` | overstated, reworded | the same, (11), rendered 2026-11-07; Artin, *The Gamma Function* (transl. Butler, 1964), (2.2), p. 12 | complex `s` there, real `s > 0` here, unnamed; header, ledger note 55 and map row (b2) now name it |
| `theories/Analysis/GammaHalf.v` | matches | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), (12), p. 744, rendered 2026-11-07 | `Γ (1/2) = √π` by `t = x²`, as stated |
| `theories/Analysis/GammaConvex.v` | matches | Artin, *The Gamma Function* (transl. Butler, 1964), pp. 7, 10, 13, rendered 2026-11-07 | log-convexity of `Γ` (p. 13) by Theorem 1.9 (p. 10); Artin's "log convex" includes positivity (p. 7). Map row (c1) said "from memory"; it now cites the pages |
| `theories/Analysis/LogConvexUnique.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), Theorem 2.1 and its proof, pp. 14–15, rendered 2026-11-07; Gubner (2021), section 2, text | the upper bound is Artin's; the lower uses the chord on `[N + x, N + x + 1]`, not his at `n - 1`, and Gauss's formula (2.7) is not proved. Named in the header and ledger note 58 by this sweep |
| `theories/Analysis/BohrMollerup.v` | overstated, reworded | Artin, *The Gamma Function* (transl. Butler, 1964), Theorem 2.1, p. 14, preface p. vi, rendered 2026-11-07; Gubner (2021), sections 1.2 and 2, text | Artin's `f` is `Γ` on its whole domain, negative non-integers included; here on `(0, ∞)` only, Gubner's form. Header, ledger note 59 and map row (c2) now say so; (c2)'s "from memory" removed |
| `theories/Analysis/BetaReal.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), (2.12), p. 18, rendered 2026-11-07 | Artin splits at `1/2` and sketches existence; the header names the two heads. Map row (d1) now cites pp. 18–19 |
| `theories/Analysis/BetaRecurrence.v` | wrong result or page | Artin, *The Gamma Function* (transl. Butler, 1964), pp. 18–19, rendered 2026-11-07 | cited p. 18 for both; `B (1, y) = 1 / y` is on p. 19. Header and ledger note 75 corrected |
| `theories/Analysis/ImproperPower.v` | matches | none | cites no numbered result |
| `theories/Analysis/BetaGamma.v` | matches | Artin, *The Gamma Function* (transl. Butler, 1964), (2.13), pp. 18–19, rendered 2026-11-07; Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), Note B.10, p. 747, rendered 2026-11-07 | Artin's formula and proof; the header now says Flajolet and Sedgewick take complex `p, q` |
| `theories/Analysis/Ln.v` | matches | none | cites no numbered result, only Stdlib `Rpower.v` for names; dependency of Recurrences (c1) |
| `theories/Analysis/Rpower.v` | matches | none | cites no numbered result, only Stdlib `Rpower.v` for names; dependency of Recurrences (c4b1) |
| `theories/Analysis/MonotoneConvergence.v` | matches | Rocq Stdlib 9.1.0, `Rseries.v` and `SeqProp.v`, the names checked, 2026-11-08 | cites Stdlib for names, no numbered result; `ExcludedMiddle` a section hypothesis and said so |
