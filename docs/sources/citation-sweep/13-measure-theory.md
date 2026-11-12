# Citation sweep, section 13: Measure theory

The sweep's verdicts for the files of section 13 of the concept map
([../../concept-map/13-measure-theory.md](../../concept-map/13-measure-theory.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- Tao (2011), Exercise 1.3.13, p. 66: `∫ f` the measure of the region
  under the graph of `f ≥ 0`; section 13, Integration on `R`ⁿ (a1). Sort: row
  (Integration on `R`ⁿ (a1b)) added.
- Tao (2011), Exercise 1.2.23, p. 42: Lebesgue measure the only
  translation-invariant measure on `Rᵈ` giving `[0, 1]ᵈ` measure 1;
  section 13, Integration on `R`ⁿ (a3). Sort: row (Integration on `R`ⁿ (a3b))
  added.
- Tao (2011), Exercise 1.1.15, p. 12: a translation-invariant finitely
  additive measure on Jordan sets is `c m`; section 13, Integration on
  `R`ⁿ (a3). Sort: proposed.
- Tao (2011), Exercise 1.7.21, p. 199: associativity of product
  σ-algebras and product measures; section 13, Integration on `R`ⁿ (a1). Sort:
  row (Integration on `R`ⁿ (a1c)) added.
- Tao (2011), Exercise 1.7.4 (ii), p. 185: for a finitely additive `μ₀`,
  countable subadditivity suffices for a pre-measure; section 13, the
  Carathéodory extension theorem (a). Sort: in row (The Carathéodory extension
  theorem (c3)).
- Tao (2011), Exercise 1.7.8, p. 188: σ-finiteness cannot be dropped in
  Exercise 1.7.7; section 13, the Carathéodory extension theorem (b). Sort:
  row (The Carathéodory extension theorem (b2)) added.
- Durrett, 5th ed., Lemma 1.1.7, p. 4: the finite disjoint unions of a
  semialgebra's members form an algebra; section 13, the Carathéodory
  extension theorem (c1). Sort: in row (The Carathéodory extension theorem
  (c3)).
- Axler (2020), 9.33, p. 270: `h dμ ≪ μ`; section 13, the Radon–Nikodym
  theorem (b1). Sort: dropped, `∫_E h dμ = 0` when `μ(E) = 0`, by
  `AlmostEverywhere`'s `lintegral_ae_zero`; a trivial restatement.
- Axler (2020), Exercise 7A.23(b), p. 201: dilation `f(tx)` continuous
  in `Lᵖ` at `t = 1`; section 13, Density in `Lᵖ` (d). Sort: row (Density in
  `Lᵖ` (d2)) added.
- Axler (2020), Exercise 7A.16, p. 200: on a finite measure space
  `‖f‖ₚ → ‖f‖∞` as `p → ∞`; section 13, `Lᵖ` spaces. Sort: row (`Lᵖ` spaces of
  random variables (a3b)) added.
- Axler (2020), the remark after 3.46, p. 97: `‖g‖₁ = Σ |aₖ| |Iₖ|` for a
  step function on disjoint intervals; section 13, Density in `Lᵖ` (b2). Sort:
  dropped, a remark; linearity of the integral and the measure of an interval.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Measure/VecOpenSigma.v` | overstated, reworded | Tao, *An Introduction to Measure Theory* (2011), Exercise 1.7.19 (iv), p. 195 of the author's preliminary version (<https://terrytao.files.wordpress.com/2012/12/gsm-126-tao5-measure-book.pdf>, PDF page = printed page + 16), rendered 2026-11-07 | cited the exercise for the statement, unnamed that Tao's is two Borel factors `Rᵈ`, `Rᵈ'` and this `n` factors `R` through cylinders, with no page. Header and ledger row now say so. `VecGrid` and `VecBoxUnique` cite the same exercise and are unswept. Back-fill (2026-11-11): remainder is map row section 13's Integration on `R`ⁿ (a2a) |
| `theories/Measure/IntegralDilate.v` | differs, says so | Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020; author's PDF dated 12 June 2026), Exercise 3A.15, printed p. 86, rendered 2026-11-07 (batch 26) | 3A.15(b) for real measurable `g` and for `[0, ∞]`-valued `g`, where Axler's `f` is `[-∞, ∞]`-valued with an integral, named; no row, as the library has no integral of `[-∞, ∞]`-valued functions |
| `theories/Measure/SimpleDense.v` | overstated, reworded | Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, 3.44 p. 96 and Exercise 7A.17 p. 200, rendered, 2026-11-07 | 7A.17 allows complex `f` (chapter 7 works over `F`) and `p = ∞`; only `p = ∞` was named; header, docstring, ledger note 76 and map row now say real `f`; new absent row Density in `Lᵖ` (e) |
| `theories/Measure/IntervalApprox.v` | differs, says so | the same, proof of 3.47, pp. 97–98, rendered | one step of the proof, for Borel `A`, the cover replacing Axler's open superset, all named |
| `theories/Measure/StepFunction.v` | differs, says so | the same, Definition 3.46, p. 97, rendered | open intervals only, named |
| `theories/Measure/LpIndicatorBound.v` | matches | no text cited, 2026-11-07 | says original, no numbered result |
| `theories/Measure/SimpleStep.v` | differs, says so | the same, proof of 3.47, pp. 97–98, rendered | one step of the proof, a pointwise bound where Axler bounds the `L¹` norm, named |
| `theories/Measure/StepDense.v` | differs, says so | the same, 3.47 p. 97 and Exercise 7A.18 p. 201, rendered | open intervals and the `2ᵖ` bound named; Axler's step functions are real |
| `theories/Measure/IndicatorReal.v` | source unread | Folland, *Real Analysis*, sections 2.1–2.2, closed, 2026-11-07 | cites the sections for elementary facts about indicators, no numbered result; joins the backlog line asking for Folland |
| `theories/Measure/Tent.v` | differs, says so | the same, proof of 3.48 and its figure, p. 98, rendered | one step of the proof, a tent inside `(a, b)` for Axler's trapezoid, named in ledger note 81 |
| `theories/Measure/ContinuousDense.v` | overstated, reworded | the same, 3.48 p. 98 and Exercise 7A.19 p. 201, rendered | 7A.19's `g : R → F` may be complex, unnamed, and the interval form read as Axler's; header, docstring, ledger note 82 and map row reworded; new absent row Density in `Lᵖ` (e) |
| `theories/Measure/LpTranslate.v` | differs, says so | the same, Exercise 7A.23(a), p. 201, rendered | the bound half of (a), as the header lists |
| `theories/Measure/TranslateContinuous.v` | matches | the same, Exercise 7A.23(a), p. 201, rendered | bounded by `2‖f‖ₚ` and uniformly continuous, `1 ≤ p < ∞` |
| `theories/Measure/IntegralTranslate.v` | overstated, reworded | the same, 2.7 p. 16, Exercises 2A.2 p. 23 and 2B.7 p. 38 (text), 3A.15(a) p. 86, rendered | 3A.15(a) is for `[-∞, ∞]`-valued `f` with an integral, possibly infinite; here `g` real; header, ledger note 74 and map row Lebesgue measure on `R` (c1) now say so |
| `theories/Measure/MeasurePlus.v` | matches | Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, proof of 9.36, p. 272, rendered, 2026-11-07 | `ν + μ` and the splitting of its integrals, as cited |
| `theories/Measure/VonNeumann.v` | matches | the same, 9.37–9.39, p. 272, rendered | 9.39 by Riesz; Cauchy–Schwarz for Hölder, named |
| `theories/Measure/VonNeumannNull.v` | overstated, reworded | the same, proof of 9.36, pp. 272–273, rendered | Axler's second null set is `μ{g < 0} = 0`; the file proves `ν{g < 0} = 0`, unnamed; header and ledger note 108 now say so |
| `theories/Measure/VonNeumannDensity.v` | differs, says so | the same, proof of 9.36 and 9.40, p. 273, rendered | 9.40 on subsets of `{0 ≤ g < 1}`, without modifying `g`, named |
| `theories/Measure/LebesgueDecompositionFinite.v` | overstated, reworded | the same, 9.35 p. 271 and proof of 9.36 pp. 272–273, rendered; Rudin unread | cited 9.35 for the statements; existence only, uniqueness elsewhere; header reworded. Rudin's Theorem 6.10, cited from memory, gets a backlog line |
| `theories/Measure/SigmaFiniteWeight.v` | matches | the same, the σ-finite step of the proof of 9.36, p. 273, rendered | cited for the gluing it replaces; the bound `∫ w dμ ≤ 1` is proved inside `sf_weight_finite` but exported only as finite, which ledger note 109 and map row (b1) now say |
| `theories/Measure/RadonNikodym.v` | overstated, reworded | the same, 9.28 p. 268, 9.32 p. 270, 9.35 p. 271, 9.36 pp. 272–273, rendered | `lebesgue_decomposition`, cited as 9.35, adds σ-finite `μ` and lacks uniqueness, and the absolutely continuous part is proved in `RadonNikodymUnique`; map row (b1)'s range 9.28–9.36 took in 9.29–9.31 and 9.33–9.34; header and map row reworded; new absent row (b3) |
| `theories/Measure/RadonNikodymUnique.v` | overstated, reworded | the same, 9.34 p. 270, 9.35 p. 271, the remark after 9.36 p. 274, rendered | cited 9.34, not proved; 9.35's uniqueness only among parts with a density; Axler does state the density's uniqueness, on p. 274, which the header denied; header, ledger note 111 and map row reworded; new absent row (b3) |
| `theories/Measure/SetAlgebra.v` | matches | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Definition 1.7.7 and Exercise 1.7.4 (i), p. 185, text, 2026-11-07 | `μ₀ ⊥ = 0` for finite additivity and meets under `ExcludedMiddle`, named |
| `theories/Measure/HahnKolmogorov.v` | matches | the same, Theorem 1.7.8 and its proof, pp. 185–187, text | Tao's statement and proof |
| `theories/Measure/HahnKolmogorovUnique.v` | overstated, reworded | the same, Exercise 1.7.7, p. 187, rendered | σ-finiteness asked as an increasing exhaustion where Tao asks a cover; header, ledger note 87 and map row now say so; new absent row Carathéodory (c3). Re-check (2026-11-11): countable choice, inherited from `HahnKolmogorov`, is now named in the header |
| `theories/Measure/SetSemiring.v` | overstated, reworded | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), section 1.1 p. 3 and Theorem 1.1.9 p. 5, rendered; Mathlib at `56a00585`, `MeasureTheory/SetSemiring.lean`, `Measure/AddContent.lean` | cited Durrett's semialgebra without naming that it asks complements, not differences, to split; header and ledger note 88 reworded; new absent row (c3) |
| `theories/Measure/SemiringExtension.v` | overstated, reworded | the same, Theorem 1.1.9 p. 5 and appendix A.1 p. 456, rendered; Mathlib `OuterMeasure/OfAddContent.lean` | Durrett's is for a semialgebra and a finitely additive `μ`, with uniqueness; Mathlib's for a content; here a countably additive `μ₀`, existence only; header, ledger note 89 and map row reworded; new absent row (c3) |
| `theories/Measure/SemiringSubadditive.v` | overstated, reworded | the same, Lemma 1.1.10 p. 5, appendix A.1 pp. 455–456, rendered | cited Lemma 1.1.10, whose (b) is finite and under finite additivity; here countable, under countable additivity; header, ledger note 90 and map row reworded |
| `theories/Hierarchy/DiagonalSum.v` | matches | Mathlib at `56a00585`, `Algebra/BigOperators/Group/Finset/Basic.lean`, `prod_range_add`, 2026-11-07 | no numbered result cited |
| `theories/Measure/VecSigma.v` | wrong result or page | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercise 1.2.22 p. 41, Example 1.7.13 p. 199, section 1.7.4 and Exercise 1.7.18 pp. 194–195, rendered, 2026-11-07 | cited 1.2.22 and 1.7.13, about Lebesgue sets and product measure; the setting is section 1.7.4 and Exercise 1.7.18 (i), (ii); header, ledger note 91 and map row corrected |
| `theories/Measure/LebesgueVec.v` | overstated, reworded | the same, Exercise 1.2.22 (ii) p. 41, Example 1.7.13 p. 199, rendered | cited for the statement that Lebesgue measure is the product; here the product at `d' = 1` on Borel sets is the definition, and the box formula is proved; header and ledger note 92 reworded |
| `theories/Measure/IteratedVec.v` | wrong result or page | the same, Example 1.7.13 p. 199, Theorems 1.7.15 p. 200 and 1.7.21 p. 204, rendered | cited Example 1.7.13; the theorems are Tonelli 1.7.15 (ii) and Fubini 1.7.21, at Borel factors, real `f`, one order; header, ledger note 93 and map row corrected; new absent row Integration on `R`ⁿ (a5) |
| `theories/Measure/VecGrid.v` | overstated, reworded | the same, Exercise 1.7.19 (iv), p. 195, rendered | cited for the statement, an equality for two factors; proves one inclusion for `n` factors; header, ledger note 94 and map row reworded |
| `theories/Measure/BoxContinuous.v` | wrong result or page | Lebl, *Basic Analysis II*, version 6.3, Theorems 10.2.2 p. 104 and 10.2.3 with its corollary p. 106, rendered | cited 10.2.3 (version B, first factor inside); the file integrates the last side inside, 10.2.2 at `m = 1`; `f` continuous on all of `R`ⁿ⁺¹, unnamed; header, docstring, ledger note 95 and map row corrected |
| `theories/Measure/SigmaFiniteUnique.v` | wrong result or page | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), Theorem A.1.5, p. 457, rendered; Tao, Example 1.7.13, p. 199 | cited Example 1.7.13, which states no uniqueness; `measure_unique_sf` is Durrett's Theorem A.1.5; header, ledger note 96 and map row corrected |
| `theories/Measure/VecBoxUnique.v` | wrong result or page | the same, p. 38 and Theorem A.1.5 p. 457, rendered; Tao, Proposition 1.7.11 p. 197, Exercise 1.2.22 p. 41, Example 1.7.13 p. 199 | cited 1.7.13 and 1.2.22, neither a uniqueness; Durrett's paragraph after Theorem 1.7.1, from closed boxes here; it does not cite Exercise 1.7.19 (iv), as the `VecOpenSigma` row supposed; header, ledger note 97 and map row corrected |
| `theories/Measure/LebesgueVecInvariant.v` | wrong result or page | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercises 1.2.20, 1.2.21 p. 41 and 1.3.15, 1.3.16 p. 66, rendered | translations are Exercises 1.2.20 and 1.3.15, not linear; Borel sets and preimages unnamed; header, ledger note 98 and map row corrected |
| `theories/LinearAlgebra/ElementaryFactor.v` | matches | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercise 1.1.11 (3), p. 12, rendered, 2026-11-07 | cited for the route, Tao's elimination hint |
| `theories/LinearAlgebra/ElementaryDet.v` | matches | no text cited, 2026-11-07 | no numbered result; map row (a4a) now says a switch of two distinct rows |
| `theories/Measure/LinearChange.v` | differs, says so | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercises 1.2.21 p. 41 and 1.3.16 p. 66, rendered | cited for the statements its lemmas build toward; the header now gives pages and names `HasTrChoice 0 nat` |
| `theories/Measure/MeasureScale.v` | matches | no text cited, 2026-11-07 | a general lemma, no numbered result |
| `theories/Measure/LinearUpper.v` | overstated, reworded | the same, Exercise 1.2.21 p. 41 and Exercise 1.1.11 p. 12, rendered | cited 1.2.21 for the statement: proves upper triangular `U`, Borel `E`, preimage form; its route is not 1.1.11's; header, ledger note 101 and map row reworded; new absent row Integration on `R`ⁿ (a4d) |
| `theories/Measure/LinearElementary.v` | overstated, reworded | the same, Exercise 1.2.21, p. 41, rendered | invertible `A` and Borel `E` only, where Tao's `T` is any linear map and `E` Lebesgue measurable; header, ledger note 102 and map row reworded; new absent row (a4d) |
| `theories/Measure/LinearIntegral.v` | overstated, reworded | the same, Exercise 1.3.16, p. 66, rendered | `f` Borel where Tao's is Lebesgue measurable, unnamed; header, ledger note 104 and map row reworded; new absent row (a4d) |
