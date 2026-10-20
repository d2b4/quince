# Original: probability and statistics

Rows for the original files (no upstream proof) under `theories/Probability/`, `theories/Statistics/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Lines | Note |
| --- | --- | --- |
| `theories/Probability/FiniteSpace.v` | 146 | original (finite probability spaces, events and their laws, the uniform space) |
| `theories/Probability/Conditional.v` | 107 | original (conditional probability, total probability, Bayes, independence) |
| `theories/Probability/Expectation.v` | 99 | original (random variables and expectation; spaces from mass functions) |
| `theories/Probability/Markov.v` | 89 | original (variance, Markov and Chebyshev) |
| `theories/Probability/BinomialMoments.v` | 184 | original (the binomial distribution, its total mass, mean and variance by recursion) |
| `theories/Probability/WeakLaw.v` | 76 | original (the weak law of large numbers for Bernoulli trials) |
| `theories/Probability/Density.v` | 112 | original (densities, distribution functions, expectation and variance as relations with uniqueness) |
| `theories/Probability/UniformDensity.v` | 205 | original (the uniform density, its distribution function, mean and variance) |
| `theories/Probability/ExponentialDensity.v` | 183 | original (the exponential density, its distribution function, mean and variance) |
| `theories/Probability/DiffEntropy.v` | 118 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only |
| `theories/Probability/NormalDensity.v` | 178 | original (the normal density, total mass from `gaussian_integral`, mean and variance) |
| `theories/Probability/NormalEntropy.v` | 71 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statement only [1] |
| `theories/Probability/DensityKL.v` | 125 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only |
| `theories/Probability/ProbabilityMeasure.v` | 172 | original over `Measure/FiniteMeasure` and `MeasureMonotone` [2] |
| `theories/Probability/RandomVariable.v` | 89 | original over `Measure/Borel` and `Pushforward` [3] |
| `theories/Probability/DistributionFunction.v` | 124 | original over `Measure/MeasureContinuity` [4] |
| `theories/Probability/FiniteSelection.v` | 184 | original over `Hierarchy/HPropLattice` and `Subsets` [5] |
| `theories/Probability/Independence.v` | 162 | original over `Probability/FiniteSelection` and `RandomVariable` [6] |
| `theories/Probability/IndependentComplements.v` | 207 | original over `Probability/Independence` [7] |
| `theories/Probability/UnionBound.v` | 114 | original over `Measure/MeasureContinuity` [8] |
| `theories/Probability/BorelCantelli.v` | 196 | original over `Probability/UnionBound` and `IndependentComplements` [9] |
| `theories/Probability/LebesgueExpectation.v` | 185 | original over `Measure/ChangeOfVariables`, `IntegralLinear` and `IndicatorReal` [10] |
| `theories/Probability/FiniteLebesgue.v` | 234 | original over `Probability/LebesgueExpectation`, `Expectation` and `Combinatorics/FiniteSum` [11] |
| `theories/Probability/DensityMeasure.v` | 187 | original over `Measure/WithDensity`, `LebesgueRiemann`, `DominatedConvergence` and `Probability/Density` [12] |
| `theories/Probability/MarkovIntegral.v` | 142 | original over `Probability/LebesgueExpectation` and `Measure/IntegralLinear` [13] |
| `theories/Probability/IndependentSimple.v` | 210 | original over `Probability/Independence`, `LebesgueExpectation` and `Measure/ExtendedToReal` [14] |
| `theories/Probability/IndependentNonneg.v` | 200 | original over `Probability/IndependentSimple` and `Measure/SimpleApproximation`, `DominatedConvergence` [15] |
| `theories/Probability/IndependentProduct.v` | 161 | original over `Probability/IndependentNonneg` [16] |
| `theories/Probability/VarianceSum.v` | 210 | original over `Probability/IndependentProduct` and `MarkovIntegral` [17] |
| `theories/Probability/StrongLawBounds.v` | 219 | original over `Probability/VarianceSum`, `MarkovIntegral` and `Analysis/SquareSums` [18] |
| `theories/Probability/StrongLaw.v` | 204 | original over `Probability/StrongLawBounds`, `BorelCantelli` and `Analysis/InverseSquares` [19] |
| `theories/Probability/StrongLawIID.v` | 124 | original over `Probability/StrongLaw` and `LebesgueExpectation` [20] |
| `theories/Probability/NullEvents.v` | 95 | original over `Probability/BorelCantelli` and `Analysis/MonotoneConvergence` [21] |
| `theories/Probability/Truncation.v` | 246 | original over `Probability/MarkovIntegral`, `Measure/DominatedConvergence` and `Analysis/GeometricIndices` [22] |
| `theories/Probability/EtemadiBounds.v` | 245 | original over `Probability/Truncation`, `VarianceSum`, `MarkovIntegral` and `Analysis/GeometricIndices` [23] |
| `theories/Probability/EtemadiNonneg.v` | 222 | original over `Probability/EtemadiBounds`, `NullEvents`, `Analysis/Cesaro` and `GeometricInterpolation` [24] |
| `theories/Probability/Etemadi.v` | 163 | original over `Probability/EtemadiNonneg` [25] |
| `theories/Statistics/LinearRegression.v` | 203 | original over section 11's `LinearMap`, `LeastSquares` and `Symmetric` [26] |
| `theories/Probability/SquareMartingale.v` | 167 | original over `Probability/MartingaleConvergence` [27] |
| `theories/Probability/CondExpIndependent.v` | 174 | original over `Measure/CondExpTower`, `CondExpSets` and `Probability/Independence` [28] |
| `theories/Probability/SubGaussian.v` | 192 | original over `Analysis/HoeffdingBound` and `Probability/MarkovIntegral` [29] |
| `theories/Probability/IndependentBlock.v` | 191 | original over `Measure/MeasureUnique`, `Probability/Independence` and `IndependentProduct` [30] |
| `theories/Probability/Hoeffding.v` | 181 | original over `Probability/IndependentBlock`, `SubGaussian` and `UnionBound` [31] |
| `theories/Probability/MartingaleDifference.v` | 139 | original over `Measure/CondExpRealFactor` and `Analysis/HoeffdingBound` [32] |
| `theories/Probability/Azuma.v` | 232 | original over `Probability/MartingaleDifference`, `Martingale` and `SubGaussian` [33] |
| `theories/Probability/Bernstein.v` | 181 | original over `Probability/BinomialMoments`, `Analysis/PolyFun` and `UniformContinuity` [34] |
| `theories/Probability/Weierstrass.v` | 116 | original over `Probability/Bernstein` [35] |
| `theories/Probability/ClosureLattice.v` | 133 | original over `Probability/Weierstrass`, `Topology/RealContinuous` and `FunctionAlgebra` [36] |
| `theories/Probability/StoneWeierstrass.v` | 196 | original over `Probability/ClosureLattice` and `Topology/Compact` [37] |
| `theories/Probability/RobbinsSiegmund.v` | 194 | original over `Probability/MartingaleConvergence` and `Analysis/RobbinsSiegmundPath` [38] |
| `theories/Probability/FiniteUnion.v` | 117 | original over `Probability/ProbabilityMeasure` and `Combinatorics/FiniteSum` [39] |

Notes:

1. (`normal_entropy_integrand`, `normal_entropy_value`, `normal_entropy`)
2. (`IsProbabilityMeasure` refining `IsFiniteMeasure`, the record `ProbabilitySpace`; bound by one, complement, union bound under Univalence and `ExcludedMiddle`; normalisation of a finite measure; the Dirac measure under Funext and `ExcludedMiddle`; Folland, sections 1.3 and 10.1)
3. (`IsRandomVariable` as a measurable map into the Borel reals, the events `f ≤ t` measurable under `ExcludedMiddle`, the law a probability measure, constants and Borel functions of random variables; Folland, sections 2.1 and 10.1)
4. (the distribution function of a Borel probability measure on `R`: in `[0, 1]`, monotone, right-continuous along `t + 1 / (n + 1)`, limits `0` and `1` along `-n` and `n`, under Univalence and `ExcludedMiddle`; Folland, sections 1.5 and 10.1)
5. (finite selections of a sequence of events by a Boolean mask below `N`: their meet and the product of their weights, dropping one index, empty selections, measurability under `ExcludedMiddle`)
6. (independent events, mutual independence of a sequence as every finite selection multiplying, independent random variables and sequences of them; symmetry, the complement of one of two independent events, mutual gives pairwise, rays of independent random variables, under Univalence and `ExcludedMiddle`; Durrett, *Probability: Theory and Examples*, section 2.1)
7. (mutual independence survives shifting the sequence and replacing any one event, so all events, by its complement; the meet of a block of complements has probability `∏ (1 - P Uₖ)`, under Univalence and `ExcludedMiddle`; Durrett, section 2.1)
8. (tails of finite sums; finite unions `U 0 ⊔ ... ⊔ U n` bounded by the partial sums; countable subadditivity `P (⋃ Uₙ) ≤ Σ P Uₙ` for a convergent series, by continuity from below, under Univalence and `ExcludedMiddle`; Durrett, section 1.1)
9. (the event `limsup Uₙ`; the first Borel-Cantelli lemma, `Σ P Uₙ` convergent gives `P (limsup Uₙ) = 0`; the second, mutually independent with unbounded partial sums gives `P (limsup Uₙ) = 1`, through `∏ (1 - pₖ) (1 + Σ pₖ) ≤ 1` in place of the exponential bound; under Univalence and `ExcludedMiddle`; Durrett, section 2.3)
10. (`pmeasure P`, a probability measure read in `[0, ∞]`; `expectation` its integral; linear, monotone, `|E f| ≤ E |f|`; constants and indicators; bounded measurable functions integrable; the law of `f` the image of `pmeasure P`, so `E (g ∘ f)` is the expectation of `g` under the law; under `ExcludedMiddle`; Folland, section 10.1, Durrett, section 1.6)
11. (finite measures and integrable functions closed under sums over a finite type, the integral of the sum the sum of the integrals, and a finite sum of measurable functions measurable; `fin_prob`, the mass-weighted sum of Dirac measures on the discrete σ-algebra, a probability measure agreeing with `prob` on events; `expectation fin_prob f = expect S f`; under `ExcludedMiddle`; Durrett, section 1.6)
12. (a Borel measurable density as Lebesgue measure with that density, of total mass `1` by monotone convergence over `[-n, n)`; `dprob` its reading, a probability measure; the expectation of an integrable `g` the density expectation, by dominated convergence; under `ExcludedMiddle` and `HasTrChoice 0 nat`; Folland, sections 2.4 and 10.1)
13. (a bounded measurable function integrable on a probability space; Markov's inequality `t P(E) ≤ E f`; the variance, `E f² - (E f)²` when `f²` is integrable; Chebyshev's inequality; under `ExcludedMiddle`; Durrett, *Probability: Theory and Examples*, sections 1.6 and 2.2)
14. (independence preserved by measurable maps; for independent `f`, `g` and simple functions `s`, `t`, `E (s∘f · t∘g) = E (s∘f) E (t∘g)`; under `ExcludedMiddle`; Durrett, section 2.1)
15. (the product of independent non-negative integrable random variables integrable, with expectation the product, by monotone convergence of the simple approximants; under `ExcludedMiddle`; Durrett, section 2.1)
16. (the product of independent integrable random variables integrable, `E (f g) = E f E g`, by positive and negative parts; under `ExcludedMiddle`; Durrett, section 2.1, Theorem 2.1.12)
17. (the expectation of a finite sum; products of square-integrable functions integrable; the variance of a sum of square-integrable pairwise independent random variables the sum of their variances; under `ExcludedMiddle`; Durrett, section 2.2, Theorem 2.2.1)
18. (Chebyshev's bound `B / (ε² K²)` for the centred sum at a square, Markov's bound `9 B / (ε² K²)` for the gap sum to the next square, and the pathwise bound on averages between squares; under `ExcludedMiddle`; Chung, Theorem 5.1.2, for the method)
19. (the strong law for pairwise independent square-integrable random variables with bounded variances, by Rajchman's argument through the squares, the exceptional set a countable union of Borel-Cantelli null sets; under `ExcludedMiddle`; Chung, Theorem 5.1.2, for the statement)
20. (the strong law for pairwise independent identically distributed random variables, equal laws, with a finite fourth moment; under `ExcludedMiddle`; Durrett, section 2.3, Theorem 2.3.5, for the statement)
21. (unions of null events; events with bounded partial sums of probabilities happen finitely often almost surely; off `limsup Uₖ` the events stop)
22. (truncation at `t`; `Σ P(h ≥ k + 1) ≤ E h`, `Σ E (truncate (m + 1) h)² / (m + 1)² ≤ 2 E h`, `E (truncate (n + 1) h) → E h` for integrable `h ≥ 0`; Durrett, Lemmas 2.4.3 and 2.4.4, for the statements)
23. (the truncated variables; Chebyshev along `index j`, summed and exchanged, bounded by `2 C E f₀ / ε²`; the deviations happen finitely often; Durrett, section 2.4, and Etemadi 1981, for the argument)
24. (Etemadi's strong law for non-negative pairwise independent identically distributed integrable random variables; Durrett, section 2.4, and Etemadi 1981, for the argument)
25. (Etemadi's strong law: pairwise independent identically distributed integrable random variables, through positive and negative parts; Etemadi 1981 and Durrett, Theorem 2.4.1, for the statement)
26. (the OLS estimate and hat matrix for a given inverse of the Gram matrix, over any commutative ring; textbook statements, shapes from Mathlib `Matrix.transpose_mul_mulVec_eq_iff`, `Matrix.transpose_nonsing_inv`); the definitions compute, checked over the two-element field
27. (square-integrable differences orthogonal to the past with bounded `Σ E Zₙ²` have almost surely convergent series: the partial sums a martingale with orthogonal increments, bounded in `L¹` through `|s| ≤ 1 + s²`; statement after Ash, *Probability and Measure Theory*, Theorem 6.2.1, as FormalML QLearn/slln `Ash_6_2_1_filter` states it; for Dvoretzky's theorem in the almost-sure form)
28. (the conditional expectation of an indicator independent of a sub-σ-algebra the constant `P(B)`; a bounded measurable factor taken out; finite sums over `Fin m` of classes in `L²`; Williams, *Probability with Martingales*, section 9.7, for the statements)
29. (sub-Gaussian random variables with variance proxy `σ²`; Chernoff's bound; the tails `P (f ≥ t) ≤ e^{-t²/(2σ²)}` and twice that for `|f|`; bounded functions integrable; Hoeffding's lemma, proxy `(b - a)²/4` for a centred variable in `[a, b]`; under `ExcludedMiddle`; Boucheron, Lugosi and Massart, section 2.3, and Vershynin, *High-Dimensional Probability*, section 2.5, for the statements)
30. (the intersections `f 0⁻¹(A 0) ∩ ... ∩ f (n-1)⁻¹(A (n-1))` a π-system; the σ-algebra they generate independent of `f n` by uniqueness of finite measures on it; products of functions of `f 0, ..., f (n-1)` measurable for it; `E Π h k ∘ f k = Π E (h k ∘ f k)` for integrable factors; under `ExcludedMiddle` and `HasTrChoice 0 nat`, the latter for Dynkin's theorem at every universe; Durrett, *Probability: Theory and Examples*, Theorems 2.1.7, 2.1.9 and 2.1.12, for the statements)
31. (sums of independent sub-Gaussian variables sub-Gaussian with the summed proxies; Hoeffding's inequality `P (Σ (f k - E f k) ≥ t) ≤ e^{-2t²/Σ (b_k - a_k)²}`, two-sided with a factor `2`, and for `m + 1` sequences at once by the union bound; under `ExcludedMiddle` and `HasTrChoice 0 nat`; Boucheron, Lugosi and Massart, Theorem 2.8, and Vershynin, Theorem 2.2.6, for the statements)
32. (a square-integrable variable with zero integral over every set of a sub-σ-algebra `G` is orthogonal to every bounded `G`-measurable function; the conditional form of Hoeffding's lemma, `E (W e^{λ D}) ≤ e^{λ²(b - a)²/8} E W` for `D` in `[a, b]` and bounded non-negative `G`-measurable `W`; under `ExcludedMiddle` and `HasTrChoice 0 nat`; Williams, *Probability with Martingales*, section 9.7, and Boucheron, Lugosi and Massart, Lemma 2.2, for the statements)
33. (the increments of a martingale have zero integral over the sets of the past; with increments in `[a_k, b_k]`, `Y n - Y 0` is sub-Gaussian with proxy `Σ (b_k - a_k)²/4`; the Azuma-Hoeffding inequality `P (Y n - Y 0 ≥ t) ≤ e^{-2t²/Σ (b_k - a_k)²}`, two-sided with a factor `2`; Azuma's inequality `e^{-t²/(2 Σ c_k²)}` for `|Y (k+1) - Y k| ≤ c_k`; under `ExcludedMiddle` and `HasTrChoice 0 nat`; Williams, exercise E14.2, for the statements)
34. (Bernstein polynomials as binomial expectations of `f (k / n)`, polynomial functions; `|B_n f x - f x| ≤ eps + 2 M / (d² n)` on `[0, 1]` from the binomial variance; Bernstein (1912) as in Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, section VII.2, for the statements)
35. (a continuous function on `[0, 1]`, and by an affine change of variable on any `[a, b]`, is a uniform limit of polynomial functions; under `ExcludedMiddle`; Feller, vol. II, section VII.2, and Rudin, *Principles of Mathematical Analysis*, 7.26, for the statement)
36. (the absolute value a uniform limit of polynomial functions on `[-M, M]`; the uniform closure of a function algebra of continuous functions on a compact metric space closed under absolute values, maxima and minima; under `ExcludedMiddle`; Rudin, 7.32)
37. (finite maxima and minima of families of functions; the lower envelope at a point by a finite subcover; the Stone-Weierstrass theorem: a point-separating function algebra of continuous functions on a compact metric space has every continuous function in its uniform closure; under `ExcludedMiddle`; Rudin, 7.32, and Bourbaki, *General Topology*, X.4.2)
38. (the Robbins-Siegmund lemma with deterministic perturbations in integral form: non-negative adapted `V`, `Z` with `∫_A V (t+1) ≤ ∫_A (V t - Z t + c t)` on the sets of `F t` and `Σ c` bounded give `V t` convergent and `Σ Z t` finite almost surely, through the submartingale `Σ_{k<t} c k - V t - Σ_{k<t} Z k`, bounded in `L¹`; with `Z t ≥ a t V t` and `Σ a` divergent, `V t → 0`; Robbins and Siegmund (1971) for the statement)
39. (the union bound `P (sup U) ≤ Σ_i P (U i)` over a finite index type, by induction over `Fin n` and an enumeration; 2026-10-20; nothing copied)
