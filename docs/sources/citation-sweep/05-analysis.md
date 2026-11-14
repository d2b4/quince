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

Lebl, *Basic Analysis I*, version 6.3 (rendered pages 75–81, 280–285), Artin, *The Gamma Function* (transl. Butler, 1964) (pp. 6–10), and Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF (pp. 2–11, 47–48, 101–112) (batch 130):

- Lebl, p. 75, Theorem 2.3.4: a bounded sequence has a subsequence
  converging to its lim sup, and one to its lim inf; section 5,
  Bolzano–Weierstrass. Sort: row (Bolzano–Weierstrass (b)) added.
- Lebl, p. 81, Exercises 2.3.6–2.3.8: lim sup and lim inf monotone;
  `liminf x + liminf y ≤ liminf (x + y)` and `limsup (x + y) ≤ limsup x +
  limsup y`, each strict for some bounded sequences; section 5,
  Bolzano–Weierstrass. Sort: row (Bolzano–Weierstrass (b)) added.
- Lebl, p. 81, Exercise 2.3.9: a bounded infinite subset of `R` has a
  cluster point; section 5, Bolzano–Weierstrass. Sort: row
  (Bolzano–Weierstrass (c)) added.
- Lebl, p. 285, Example 7.4.15 and Exercise 7.4.3: an infinite set with
  the discrete metric is complete and every subset closed and bounded,
  but it is compact only when finite; section 5, Heine–Borel in `R`ⁿ.
  Sort: row (Heine–Borel (b)) added.
- Artin, p. 6, Theorem 1.5: a function is convex exactly when it is
  continuous and midpoint convex; section 5, The Gamma function (c1b).
  Sort: row (The Gamma function (c1d)) added.
- Artin, p. 7, Theorem 1.7: a twice differentiable `f > 0` with
  `f f'' − f'² ≥ 0` is log-convex; section 5, The Gamma function (c1b).
  Sort: row (The Gamma function (c1d)) added.
- Artin, p. 8, Theorem 1.8: the sum of two log-convex functions on an
  interval is log-convex; section 5, The Gamma function (c1b). Sort: row
  (The Gamma function (c1d)) added.
- Beck, p. 11, Corollary 1.3.5 (b): `|z₁ ± z₂| ≥ ||z₁| − |z₂||`;
  section 5, Complex numbers (a). Sort: present, `Analysis/ComplexModulus`'s
  `Cmod_triang_inv` (`Cmod z ≤ Cmod (z − l) + Cmod l`), at `l = ∓z₂` and with
  the roles swapped.
- Beck, p. 48, Proposition 3.4.2: `exp z₁ exp z₂ = exp (z₁ + z₂)`,
  `1 / exp z = exp (−z)`, `exp z ≠ 0`, `exp (z + 2πi) = exp z`,
  `|exp z| = exp (Re z)`; section 5, Complex numbers (b). Sort: row (Complex
  numbers (b4)) added; the sum and `exp z exp (−z) = 1` are present,
  `Complex/CExpAdd`'s `Cexp_add` and `Cexp_mult_neg`.
- Beck, p. 103, Proposition 7.1.10: `p(n) / cⁿ → 0` for a polynomial `p`
  and `|c| > 1`, and `cⁿ / n! → 0`; section 5, Complex numbers (a). Sort: row
  (Complex numbers (a2)) added.
- Beck, p. 112, Corollary 7.4.6: the root test, `R = 1 / lim |c_k|^(1/k)`
  when the limit exists; section 5, Complex numbers (b). Sort: row (Complex
  numbers (b5)) added.

Lebl, *Basic Analysis II*, version 6.3, p. 148, rendered (batch 176, 2026-11-13):

- Lebl, p. 148, Proposition 11.2.11: a uniform limit of Riemann integrable
  `fₙ : [a, b] → C` is Riemann integrable, and its integral is the limit of
  theirs; section 5, Integration (c). Sort: row (Integration (c2)) added;
  `Analysis/IntegralUniform`'s `RiemannInt_cvu` has the limit of the
  integrals, real-valued, with the limit's integrability assumed.

Flajolet and Sedgewick, p. 747, and Artin, pp. 5 and 7, rendered (batch 191):

- Flajolet and Sedgewick, p. 747, Note B.9: the expansion of `Γ (s + 1/2)` at `s = 0` to order `s²`, with `γ` and `log 2`; section 5, The Gamma function (c2b). Sort: row (The Gamma function (c2d)) added.
- Artin, p. 5, (1.8): a weakly convex `f` has `f ((x₁ + ⋯ + xₙ) / n) ≤ (f x₁ + ⋯ + f xₙ) / n`; section 5, The Gamma function (c1c). Sort: row (The Gamma function (c1e)) added.
- Artin, p. 7: the arithmetic-geometric mean inequality from (1.8) at `−log`; section 5, The Gamma function (c1c). Sort: row (The Gamma function (c1e)) added.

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
| `theories/Analysis/BolzanoWeierstrass.v` | matches | Lebl, *Basic Analysis I*, version 6.3, Theorem 2.3.8, p. 78; Theorem 2.3.4, p. 75; Exercise 2.3.10, p. 81, rendered 2026-11-12 | Theorem 2.3.8 as stated, by the route of Exercise 2.3.10 (b), not Lebl's lim sup proof, as the header says; the coordinatewise `R`ⁿ form is original (Lebl only remarks on p. 78 that it holds in `R`ⁿ) |
| `theories/Analysis/MonotoneSubsequence.v` | matches | the same, Exercise 2.3.10 (a), p. 81, rendered 2026-11-12 | every real sequence has a monotone subsequence, by Lebl's hint on peaks; the case split under `ExcludedMiddle`, said |
| `theories/Topology/CompactBox.v` | overstated, reworded | the same, Theorem 7.4.14 and its proof, pp. 284–285; Exercise 7.4.5, p. 285; Proposition 7.4.9, p. 280, rendered 2026-11-12 | 7.4.14 is only "closed and bounded gives compact"; the header cited it for the equivalence. The converse is Proposition 7.4.9, now cited, and the header says Lebl writes out `n ≤ 2` (`n` is Exercise 7.4.5); ledger note 103 too |
| `theories/Topology/EuclideanCompact.v` | overstated, reworded | the same | the same: `heine_borel_euclid` is an equivalence; the header now names 7.4.14 for one direction and Proposition 7.4.9 for the converse |
| `theories/Analysis/GammaComplex.v` | matches | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), appendix B.3, (10), p. 744, rendered 2026-11-12 | `Γ s` for `Re s > 0`; the complex power defined for real `t > 0` only and the integral as head plus tail, both named |
| `theories/Analysis/GammaComplexRecurrence.v` | matches | the same, (11), p. 744, rendered 2026-11-12 | `Γ (s + 1) = s Γ s` for `Re s > 0`; the hypothesis `0 < Re (s + 1)` follows and only forms `Γ (s + 1)`; the fundamental theorem in place of integration by parts, as the header says |
| `theories/Analysis/Stirling.v` | matches | the same, p. 4, rendered 2026-11-12 | `n! ∼ nⁿ e⁻ⁿ √(2πn)` as `stirling_formula_ratio`, indexed from `n + 1` |
| `theories/Analysis/LogConvex.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), pp. 6–10, the definition and Theorem 1.6, p. 7, Theorem 1.10, p. 10, rendered 2026-11-12 | the product and positive-limit parts of 1.6 and all of 1.10, on any convex set and without `c ≠ 0`, as the header says; the weakly log-convex half of 1.6 and its variant with convergent logarithms are not proved, also named. Remainder: row (c1c) |
| `theories/Analysis/LogConvexIntegral.v` | overstated, reworded | the same, Theorem 1.9, p. 10, the argument on p. 9, rendered 2026-11-12 | Artin asks `φ` positive only in the interior; here `φ` is also positive at the finite endpoints other than `0`, so the integral is improper only at `0` and at infinity. Unnamed before; header and ledger note 124 now say it. Remainder: row (c1c) |
| `theories/Analysis/Complex.v` | differs, says so | Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, Definition 1.1.1 and Proposition 1.1.2, pp. 2–3; the formula for `z⁻¹` after Proposition 1.3.3, p. 10, rendered 2026-11-12 | the book's field has an inverse only for `z ≠ 0`; the header says this one is a decidable field with `/ 0 = 0`. `Ci_sq` and `C_parts` are (1.15) and `x + iy`, p. 3 |
| `theories/Analysis/ComplexModulus.v` | wrong result or page | the same, Definition 1.2.2, p. 5, Definition 1.3.1, p. 9, Propositions 1.3.3, p. 10, and 1.3.4, p. 11, rendered 2026-11-12 | Definition 1.3.1 is on p. 9, not p. 10, and Proposition 1.3.3 (i), `conj (exp (iφ)) = exp (−iφ)`, is not proved; header and ledger note 66 now say both. Remainder: row (b3) |
| `theories/Analysis/ComplexCauchy.v` | matches | the same, Definition 7.1.1, p. 101, rendered 2026-11-12 | `C_cv` is Definition 7.1.1 with the truncated existential; the Cauchy criterion and completeness are not cited to Beck |
| `theories/Analysis/ComplexSeries.v` | matches | the same, Definition 7.2.1, p. 103, and Theorem 7.2.16, p. 106, rendered 2026-11-12 | partial sums from `k = 0`, as 7.2.1 allows; `C_sum_cv_abs` is Theorem 7.2.16 |
| `theories/Analysis/ComplexPowerSeries.v` | overstated, reworded | the same, Definition 7.4.1 and Theorem 7.4.3, p. 111, Proposition 7.4.5, pp. 111–112, rendered 2026-11-12 | centre `0` only and a radius given as a real least upper bound: 7.4.3 (c), and (a) under `ExcludedMiddle`; not (b), uniform convergence, nor `R = ∞`. Header, ledger note 69 and map row (b) now say so. Remainder: row (b2) |
| `theories/Analysis/ComplexExp.v` | differs, says so | the same, Definition 3.4.1, p. 47, rendered 2026-11-12 | the series is the definition, and the book's formula `exp (x + iy) = eˣ (cos y + i sin y)` is proved on the two axes only, as the header says. Remainder: row (b3) |
| `theories/Analysis/AbsoluteSeries.v` | matches | Rocq Stdlib 9.1.0, `Rseries.v` and `PartSum.v`, the names checked, 2026-11-12 | cites no numbered result; the comparison test and absolute convergence, Stdlib names as a statement list |
| `theories/Analysis/CauchyComplete.v` | matches | Rocq Stdlib 9.1.0, `Rseries.v` and `Rcomplete.v`, the names checked, 2026-11-12 | cites no numbered result; `Cauchy_crit`, `R_complete` constructively, as the header says |
| `theories/Analysis/CauchyProduct.v` | matches | Rocq Stdlib 9.1.0, `Cauchy_prod.v` and `PartSum.v`, the names checked, 2026-11-12 | cites no numbered result; Mertens' theorem, as map row Power series (a) says |
| `theories/Analysis/ChainRule.v` | matches | Rocq Stdlib 9.1.0, `Ranalysis1.v` and `Ranalysis2.v`, the names checked, 2026-11-12 | cites no numbered result; the Caratheodory proof named as not Stdlib's |
| `theories/Analysis/Continuity.v` | matches | Rocq Stdlib 9.1.0, `Ranalysis1.v` and `Rlimit.v`, the names checked, 2026-11-12 | cites no numbered result; `continuity_pt` as the limit at the value, as in Stdlib |
| `theories/Analysis/DarbouxAlgebra.v` | matches | none | cites no numbered result |
| `theories/Analysis/DarbouxPlus.v` | matches | none | cites no numbered result |
| `theories/Analysis/DarbouxSums.v` | matches | none | cites no numbered result; the textbook Darboux sums in an inductive form |
| `theories/Analysis/Derivatives.v` | matches | Rocq Stdlib 9.1.0, `Ranalysis1.v` and `Rderiv.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/Exp.v` | matches | Rocq Stdlib 9.1.0, `Exp_prop.v` and `Rpower.v`, the names checked, 2026-11-12 | cites no numbered result; names where Stdlib has one, as the header says |
| `theories/Analysis/ExpBinomial.v` | matches | none | cites no numbered result |
| `theories/Analysis/ExpDerivative.v` | matches | Rocq Stdlib 9.1.0, `Exp_prop.v`, the names checked, 2026-11-12 | cites no numbered result; `derivable_pt_lim_exp`, `derivable_pt_lim_exp_0` are Stdlib's names, the other two named as following the pattern |
| `theories/Analysis/ExpModel.v` | matches | Rocq Stdlib 9.1.0, `Exp_prop.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/ExpSeries.v` | matches | Rocq Stdlib 9.1.0, `Exp_prop.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/ExtremeValue.v` | matches | Rocq Stdlib 9.1.0, `Rtopology.v` and `Ranalysis1.v`, the names checked, 2026-11-12 | cites no numbered result; `continuity_ab_maj`, `continuity_ab_min` under `ExcludedMiddle` |
| `theories/Analysis/FTC.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; Stdlib's `FTC_Riemann` takes a `C1_fun`, as the header says, and no continuity is assumed here |
| `theories/Analysis/FunctionLimits.v` | matches | Rocq Stdlib 9.1.0, `Rlimit.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/GammaHalfInt.v` | matches | none | cites no numbered result; `Γ (n + 1/2)` by the recurrence, ledger note 61 |
| `theories/Analysis/GeometricSeries.v` | matches | Rocq Stdlib 9.1.0, `Rfunctions.v`, `PartSum.v` and `Rseries.v`, the names checked, 2026-11-12 | cites no numbered result; `GP_finite`, `tech3`, `GP_infinite` where the header says |
| `theories/Analysis/Improper.v` | matches | none | cites no numbered result; Stdlib has no improper integral, as the header says |
| `theories/Analysis/ImproperAbsolute.v` | matches | none | cites no numbered result |
| `theories/Analysis/ImproperComparison.v` | matches | none | cites no numbered result |
| `theories/Analysis/ImproperExp.v` | matches | none | cites no numbered result |
| `theories/Analysis/ImproperLeft.v` | matches | none | cites no numbered result |
| `theories/Analysis/ImproperLine.v` | matches | none | cites no numbered result |
| `theories/Analysis/IncrementBound.v` | matches | none | cites no numbered result; the continuous induction of `Differential/MeanValueCurve` on the line |
| `theories/Analysis/IntegralAdditive.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; `RiemannInt_P22`, `P23`, `P24`, `P26` as statement shapes |
| `theories/Analysis/IntegralContinuous.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; `continuity_implies_RiemannInt` under `ExcludedMiddle` |
| `theories/Analysis/IntegralDerivative.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; the local content of `RiemannInt_P28` |
| `theories/Analysis/IntegralLinear.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; `RiemannInt_P10`, `P13`, `P19`, `Riemann_integrable_scal` |
| `theories/Analysis/IntegrationRules.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v` and `NewtonInt.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/IntermediateValue.v` | matches | Rocq Stdlib 9.1.0, `Rsqrt_def.v`, the names checked, 2026-11-12 | cites no numbered result; `IVT`, `IVT_cor` as a statement list |
| `theories/Analysis/IntervalCover.v` | matches | none | cites no numbered result |
| `theories/Analysis/JointContinuity.v` | matches | none | cites no numbered result |
| `theories/Analysis/LimitAlgebra.v` | matches | Rocq Stdlib 9.1.0, `SeqProp.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/LimitOrder.v` | matches | Rocq Stdlib 9.1.0, `SeqProp.v` and `Rlimit.v`, the names checked, 2026-11-12 | cites no numbered result; shapes only |
| `theories/Analysis/LipschitzIntegrable.v` | matches | none | cites no numbered result |
| `theories/Analysis/LnDerivative.v` | matches | Rocq Stdlib 9.1.0, `Rpower.v`, the names checked, 2026-11-12 | cites no numbered result; `continuity_ln` restates Stdlib's `ln_continue`, as the header says |
| `theories/Analysis/LnModel.v` | matches | Rocq Stdlib 9.1.0, `Rpower.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/MeanValue.v` | matches | Rocq Stdlib 9.1.0, `MVT.v`, the names checked, 2026-11-12 | cites no numbered result; `MVT_cor1`, `derive_increasing_interv`, `null_derivative_loc` |
| `theories/Analysis/MonotoneInverse.v` | matches | Rocq Stdlib 9.1.0, `Ranalysis5.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/ParamContinuity.v` | matches | none | cites no numbered result |
| `theories/Analysis/ParamCover.v` | matches | none | cites no numbered result |
| `theories/Analysis/ParamDerivative.v` | matches | none | cites no numbered result |
| `theories/Analysis/Pi.v` | matches | none | cites no numbered result |
| `theories/Analysis/PowLimit.v` | matches | Rocq Stdlib 9.1.0, `Rfunctions.v`, the names checked, 2026-11-12 | cites no numbered result; `pow_lt_1_zero` with the conclusion as `Un_cv` |
| `theories/Analysis/PowerSeriesTerms.v` | matches | Rocq Stdlib 9.1.0, `PSeries_reg.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/Primitive.v` | matches | Rocq Stdlib 9.1.0, `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; `primitive`, `RiemannInt_P9`, `P28`, continuity on all of `R` in place of an interval, as the header says |
| `theories/Analysis/Radius.v` | matches | Rocq Stdlib 9.1.0, `PSeries_reg.v` and `Alembert.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/RatioTest.v` | matches | Rocq Stdlib 9.1.0, `Alembert.v`, the names checked, 2026-11-12 | cites no numbered result; `Alembert_C3` |
| `theories/Analysis/Sequences.v` | matches | Rocq Stdlib 9.1.0, `Rseries.v` and `SeqProp.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/Series.v` | matches | Rocq Stdlib 9.1.0, `Rfunctions.v` and `PartSum.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Analysis/Sqrt.v` | matches | Rocq Stdlib 9.1.0, `R_sqrt.v`, the names checked, 2026-11-12 | cites no numbered result; names only, the definition by `exp` and `ln`, as the header says |
| `theories/Analysis/UniformContinuity.v` | matches | Rocq Stdlib 9.1.0, `Rtopology.v` and `RiemannInt.v`, the names checked, 2026-11-12 | cites no numbered result; `uniform_continuity`, `Heine_cor2` |
| `theories/Reals/Abs.v` | matches | Rocq Stdlib 9.1.0, `Rbasic_fun.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Reals/AbsTriangle.v` | matches | Rocq Stdlib 9.1.0, `Rbasic_fun.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Reals/Archimedean.v` | matches | Rocq Stdlib 9.1.0, `RIneq.v` and `Rlimit.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Reals/Dist.v` | matches | Rocq Stdlib 9.1.0, `Rfunctions.v`, the names checked, 2026-11-12 | cites no numbered result; `Rdist` as in Stdlib |
| `theories/Reals/MinMax.v` | matches | Rocq Stdlib 9.1.0, `Rbasic_fun.v`, the names checked, 2026-11-12 | cites no numbered result |
| `theories/Topology/CompactProduct.v` | matches | none | cites no numbered result; the textbook tube lemma for the max metric |
| `theories/Analysis/Integral.v` | wrong result or page | Rocq Stdlib 9.1.0, the names checked, 2026-11-12 | Stdlib has no `RiemannInt_P_indep`; the header named it as Stdlib's. It is Stdlib's `RiemannInt_P5`; header corrected |
| `theories/Analysis/PowerSeries.v` | wrong result or page | Rocq Stdlib 9.1.0, the names checked, 2026-11-12 | named `Dpower_series`, absent from Stdlib, and put `derivable_pt_lim_fs` in `PSeries_reg.v`, where it is in `Ranalysis4.v`; header and map row corrected |
| `theories/Analysis/UniformConvergence.v` | wrong result or page | Rocq Stdlib 9.1.0, the names checked, 2026-11-12 | named `Weierstrass_M`, absent from Stdlib; its M-test is `PSeries_reg.v`'s `CVN_CVU`; header corrected |
| `theories/Analysis/UniformDerivative.v` | wrong result or page | Rocq Stdlib 9.1.0, the names checked, 2026-11-12 | put `derivable_pt_lim_CVU` in `PSeries_reg.v`, where it is in `Ranalysis5.v`, which also asks the limit `g` to be continuous (`Original.md` had said "continuous derivatives"); header, `Original.md` and map row corrected |
| `theories/Analysis/Rolle.v` | wrong result or page | Rocq Stdlib 9.1.0, the names checked, 2026-11-12 | cited Stdlib's `Rolle.v`, which does not exist: `Rolle` is in `MVT.v`, `deriv_maximum` and `deriv_minimum` in `Ranalysis1.v`; header, `Original.md` and map row corrected |
| `theories/Analysis/VectorBounds.v` | wrong result or page | Mathlib at `56a0058`, `Mathlib/Analysis/Matrix/Normed.lean`, 2026-11-12 | cited `Matrix.frobenius_norm_mulVec`, absent at the pin; the nearest is `Matrix.frobenius_norm_mul`, for a product of two matrices. Header and ledger note 23 corrected |
| `theories/Analysis/GaussianDerivative.v` | matches | K. Conrad, "The Gaussian integral" (the author's note, PDF of 2024-11-23), section 3, "Third proof", p. 2, rendered 2026-11-12 | `A (t) + B (t)` constant, with `B t = ∫₀¹ e^(-t²(1+x²)) / (1 + x²)`, is the proof followed; the header, ledger row and map row now give the section and page |
| `theories/Analysis/Gaussian.v` | matches | K. Conrad, "The Gaussian integral" (the author's note, PDF of 2024-11-23), section 3, "Third proof", p. 2, rendered 2026-11-12 | `J = √π / 2` from `A + B = π / 4`, doubled to the line; the header, ledger row and map row now give the section and page |
| `theories/Analysis/FrechetDerivative.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2 (theorem 2-3), no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/DirectionalDerivative.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, theorem 2-7, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/VecChainRule.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, theorem 2-2, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/Gradient.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, theorems 2-2 and 2-7, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/PartialIncrement.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, the proof of theorem 2-8, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/ContinuousPartials.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, theorem 2-8, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/SecondDifference.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, problem 2-24, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/SecondPartials.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, problem 2-24 and theorem 3-13, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/LineDerivative.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/Taylor2.v` | source unread | none | cites Spivak, *Calculus on Manifolds*, chapter 2, and Apostol, *Mathematical Analysis*, theorem 12.14, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/SecondOrder.v` | source unread | none | cites Apostol, *Mathematical Analysis*, theorems 13.1 and 13.10, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/Taylor.v` | source unread | none | cites Spivak, *Calculus*, the chapter on Taylor polynomials, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/TaylorPoly.v` | source unread | none | cites Spivak, *Calculus*, the chapter on Taylor polynomials, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Reals/Parts.v` | source unread | none | cites Folland, *Real Analysis*, section 2.1, no edition or page; the book is closed and not in the library. A backlog line of 2026-11-12 asks for it |
| `theories/Analysis/BetaHalfLine.v` | differs, says so | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), Note B.10, p. 747, rendered 2026-11-13 | the second integral for real `p, q > 0`, where the note has complex `p, q` with positive real parts, as named; the integral is stated as its two pieces; remainder in row The Gamma function (d3) |
| `theories/Analysis/BetaWallis.v` | differs, says so | the same | the Wallis integral for real `p, q > 0`, as named, stated as its two pieces at `π/4`; remainder in row (d3) |
| `theories/Analysis/GammaDuplication.v` | differs, says so | the same, Note B.9, p. 747 | the formula for real `s > 0`, where the note gives no domain beside the complex `Γ`, as named; remainder row The Gamma function (c2c) |
| `theories/Analysis/LnRatioBounds.v` | matches | the same, p. 747 | cites no numbered result; p. 747 states the Stirling bound with `0 < θ < 1` the step serves, as the header says |
| `theories/Analysis/LogConvexWeak.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), library scan, pp. 5 and 7, rendered 2026-11-13 | weak convexity is (1.7), p. 5; Theorem 1.6 and the remark after it, p. 7, for weakly log-convex functions, on any convex set where Artin has an interval, as named |
| `theories/Analysis/RisingProduct.v` | matches | the same, (2.3) and (2.4), p. 12, rendered 2026-11-13 | the product of (2.3) and (2.4); `recurrence_rising` is (2.3) for any `f` with the recurrence |
| `theories/Complex/CExpAdd.v` | differs, says so | Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, Definition 3.4.1, p. 47, Proposition 3.4.2, p. 48, Proposition 1.3.3, p. 10, text, 2026-11-13 | Definition 3.4.1 a theorem about the series, (b) as `exp z exp (-z) = 1`, and 1.3.3 (i), as named; Proposition 3.4.2's (c)-(f) are not cited and are candidates already |
| `theories/Complex/CPowerSeriesCentre.v` | differs, says so | the same, Definition 7.4.1 and Theorem 7.4.3, p. 111, rendered 2026-11-13 | (a)-(c) at any centre and `R = ∞`, with the radius under excluded middle and a bounded radius without it, as named; no remainder |
| `theories/Analysis/ExpBounds.v` | matches | none | original; cites no work |
| `theories/Analysis/ProductRange.v` | matches | none | original; cites no work |
| `theories/Analysis/IntegralReflect.v` | matches | none | original; cites no work |
| `theories/Analysis/PSeries.v` | matches | none | original; cites no work |
| `theories/Analysis/ImproperLimit.v` | matches | none | original; cites no work |
| `theories/Analysis/ImproperRight.v` | matches | none | original; cites no work |
| `theories/Analysis/SubstitutionOn.v` | matches | none | original; cites no work |
| `theories/Analysis/GammaChordBounds.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), library scan, (2.3), p. 12, and the proof of Theorem 2.1, p. 14, rendered 2026-11-13 | the proof's bounds on `Γ (x + n)`, taken about `N + 1` where Artin takes them about `n`, as named |
| `theories/Analysis/GammaNegative.v` | matches | the same, (2.4), p. 12, and Theorem 2.1, p. 14, rendered 2026-11-13 | (2.4) as `gamma_all_eq`; Theorem 2.1 on all of `Γ`'s domain, conditions (1)-(3) as Artin's |
| `theories/Analysis/GaussFormula.v` | differs, says so | the same, (2.7) and its proof, pp. 14-15, rendered 2026-11-13 | (2.7) on `(0, ∞)`, the rest in `GaussFormulaAll`; the quotients about `n + 1`, as named |
| `theories/Analysis/GaussFormulaAll.v` | matches | the same, p. 15 | (2.7) wherever `Γ` is defined, by Artin's argument on that page |
| `theories/Analysis/LogConvexImproper.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), library scan, Theorem 1.9, p. 10, rendered 2026-11-13 | the integral's positivity a hypothesis and continuity replaced by the integrals' existence, as named, like `LogConvexIntegral`; the rest of Theorem 1.9 is row The Gamma function (c1c) |
| `theories/Analysis/StirlingError.v` | matches | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), p. 747, rendered 2026-11-13 | the quotation is the page's; proved for every `s > 0`, which contains the cited `s ≥ 1` |
