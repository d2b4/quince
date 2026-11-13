# Citation sweep, section 27: Functional analysis and operator theory

The sweep's verdicts for the files of section 27 of the concept map
([../../concept-map/27-functional-analysis.md](../../concept-map/27-functional-analysis.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, pp. 163–169 (batch 35):

- Axler, p. 163, Example 6.34: `‖·‖₁` and `‖·‖∞` on `Fⁿ`, `‖·‖₁` on
  `ℓ¹`, the sup norm on the bounded functions `b(X)` and `∫|f|` on
  `C([0, 1])` are norms; section 27, normed spaces (a1). Sort: row (Normed
  spaces (a1b)) added.
- the same, p. 165, Examples 6.38–6.39: `ℓ¹` with `‖·‖₁` is a Banach
  space; `C([0, 1])` with `∫|f|`, and `ℓ¹` with the sup norm, are not;
  section 27, normed spaces (a1). Sort: row (Normed spaces (a1b)) added.
- the same, p. 166, 6.40–6.41: a normed space is a Banach space exactly
  when every series with `Σ ‖gₖ‖ < ∞` converges; section 27, normed
  spaces (a1). Sort: row (Normed spaces (a1c)) added.
- the same, p. 167, Example 6.44: `(T f) (x) = x² f (x)` on `C([0, 3])`
  is bounded with `‖T‖ = 9`; section 27, normed spaces (a2). Sort: dropped, a
  worked example, one operator norm computed.
- the same, p. 168, Example 6.45: `(a₁, 2a₂, 3a₃, …)` on the finitely
  supported sequences with the sup norm is linear and not bounded;
  section 27, normed spaces (a2). Sort: row (Normed spaces (a2b)) added.

C.-L. Wang, *Banach Calculus* (lecture notes dated 2012-04-26), author's PDF, p. 2, rendered (batch 173, 2026-11-13):

- Wang, p. 2, Exercise 2: the unit sphere of a normed space is compact
  exactly when the space is finite-dimensional; section 27, Normed spaces
  (b).
- the same, p. 2: `\|g f\| ≤ \|g\| \|f\|` for bounded linear maps, so `End(E)` is
  a Banach algebra for `E` Banach; section 27, Banach algebras.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Functional/Normed.v` | matches | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 6.33, 6.36 and 6.37, pp. 163–165, rendered, 2026-11-07 | the definitions and the metric as Axler's, over any ring with an absolute value where his are over `R` or `C`, as the header says |
| `theories/Functional/NormedInstances.v` | matches | the same, 6.33 and 6.37, pp. 163 and 165, rendered | instances of the definitions: `R`, the real inner product spaces and `C` |
| `theories/Functional/BoundedLinear.v` | differs, says so | the same, 6.42, 6.43 and 6.48, pp. 167 and 169, rendered | 6.48 over `R` and `C`, the converse under `IsAbsSurjective`, as the header said; boundedness is a bound `c`, where 6.43 asks a finite unit-ball supremum. The header, a docstring, the ledger and map row (a2) now name both |
| `theories/Functional/OperatorNorm.v` | differs, says so | the same, 6.43, p. 167, rendered; Mathlib's `opNorm` at `56a0058` | the supremum of ratios, Axler's unit-ball supremum under `IsAbsSurjective`, as the header says; `op_norm_lub`'s docstring and the ledger row now name the hypothesis |
| `theories/Functional/BoundedLinearSpace.v` | matches | the same, 6.46, p. 168, rendered | Axler's statement, over a commutative ring with an absolute value |
| `theories/Functional/BoundedLinearComplete.v` | matches | the same, 6.47 and its proof, pp. 168–169, rendered | Axler's statement and route; the bound on the limit differs, as the header says |
| `theories/Functional/ContinuousNormed.v` | wrong result or page | Lebl, *Basic Analysis II*, version 6.3, Exercise 11.2.3, p. 151, rendered, and its mention on p. 148, rendered, 2026-11-13 | cited p. 148 for the exercise, which is on p. 151 and takes `C(X, C)` to be a vector space; the closure lemmas prove that, for any metric `X` and normed module |
| `theories/Functional/ContinuousMaps.v` | wrong result or page | the same; Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 6.38, p. 165, rendered | cited Exercise 11.2.3 on p. 148 and Corollary 11.2.9, completeness, which is `ContinuousMapsComplete`'s; the exercise (p. 151) matches, for a normed module; of 6.38 the file proves the norm |
| `theories/Functional/ContinuousMapsComplete.v` | overstated, reworded | Lebl, the same, Corollaries 11.2.8 and 11.2.9, p. 148, rendered; Axler, the same | `continuous_cmap_lim` was called 11.2.8, any uniform limit of continuous maps between metric spaces; it is the limit of a sup-norm Cauchy sequence on a compact `X`. 11.2.9 matches for a Banach module. Remainder: section 12's absent row Uniform limits into a metric space, which now cites 11.2.8 |
