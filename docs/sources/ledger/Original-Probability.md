# Original: probability and statistics

Rows for the original files (no upstream proof) under `theories/Probability/`, `theories/Statistics/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Probability/FiniteSpace.v` | original (finite probability spaces, events and their laws, the uniform space) |
| `theories/Probability/Conditional.v` | original (conditional probability, total probability, Bayes, independence) |
| `theories/Probability/Expectation.v` | original (random variables and expectation; spaces from mass functions) |
| `theories/Probability/Markov.v` | original (variance, Markov and Chebyshev) |
| `theories/Probability/BinomialMoments.v` | original (the binomial distribution, its total mass, mean and variance by recursion) |
| `theories/Probability/WeakLaw.v` | original (the weak law of large numbers for Bernoulli trials) |
| `theories/Probability/Density.v` | original (densities, distribution functions, expectation and variance as relations with uniqueness) |
| `theories/Probability/UniformDensity.v` | original (the uniform density, its distribution function, mean and variance) |
| `theories/Probability/ExponentialDensity.v` | original (the exponential density, its distribution function, mean and variance) |
| `theories/Probability/DiffEntropy.v` | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only |
| `theories/Probability/NormalDensity.v` | original (the normal density, total mass from `gaussian_integral`, mean and variance) |
| `theories/Probability/NormalEntropy.v` | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statement only [1] |
| `theories/Probability/DensityKL.v` | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only |
| `theories/Probability/ProbabilityMeasure.v` | original over `Measure/FiniteMeasure` and `MeasureMonotone` [2] |
| `theories/Probability/RandomVariable.v` | original over `Measure/Borel` and `Pushforward` [3] |
| `theories/Probability/DistributionFunction.v` | original over `Measure/MeasureContinuity` [4] |
| `theories/Probability/FiniteSelection.v` | original over `Hierarchy/HPropLattice` and `Subsets` [5] |
| `theories/Probability/Independence.v` | original over `Probability/FiniteSelection` and `RandomVariable` [6] |
| `theories/Probability/IndependentComplements.v` | original over `Probability/Independence` [7] |
| `theories/Probability/UnionBound.v` | original over `Measure/MeasureContinuity` [8] |
| `theories/Probability/BorelCantelli.v` | original over `Probability/UnionBound` and `IndependentComplements` [9] |
| `theories/Probability/LebesgueExpectation.v` | original over `Measure/ChangeOfVariables`, `IntegralLinear` and `IndicatorReal` [10] |
| `theories/Probability/FiniteLebesgue.v` | original over `Probability/LebesgueExpectation`, `Expectation` and `Combinatorics/FiniteSum` [11] |
| `theories/Probability/DensityMeasure.v` | original over `Measure/WithDensity`, `LebesgueRiemann`, `DominatedConvergence` and `Probability/Density` [12] |
| `theories/Probability/MarkovIntegral.v` | original over `Probability/LebesgueExpectation` and `Measure/IntegralLinear` [13] |
| `theories/Probability/IndependentSimple.v` | original over `Probability/Independence`, `LebesgueExpectation` and `Measure/ExtendedToReal` [14] |
| `theories/Probability/IndependentNonneg.v` | original over `Probability/IndependentSimple` and `Measure/SimpleApproximation`, `DominatedConvergence` [15] |
| `theories/Probability/IndependentProduct.v` | original over `Probability/IndependentNonneg` [16] |
| `theories/Probability/VarianceSum.v` | original over `Probability/IndependentProduct` and `MarkovIntegral` [17] |
| `theories/Probability/StrongLawBounds.v` | original over `Probability/VarianceSum`, `MarkovIntegral` and `Analysis/SquareSums` [18] |
| `theories/Probability/StrongLaw.v` | original over `Probability/StrongLawBounds`, `BorelCantelli` and `Analysis/InverseSquares` [19] |
| `theories/Probability/StrongLawIID.v` | original over `Probability/StrongLaw` and `LebesgueExpectation` [20] |
| `theories/Probability/NullEvents.v` | original over `Probability/BorelCantelli` and `Analysis/MonotoneConvergence` [21] |
| `theories/Probability/Truncation.v` | original over `Probability/MarkovIntegral`, `Measure/DominatedConvergence` and `Analysis/GeometricIndices` [22] |
| `theories/Probability/EtemadiBounds.v` | original over `Probability/Truncation`, `VarianceSum`, `MarkovIntegral` and `Analysis/GeometricIndices` [23] |
| `theories/Probability/EtemadiNonneg.v` | original over `Probability/EtemadiBounds`, `NullEvents`, `Analysis/Cesaro` and `GeometricInterpolation` [24] |
| `theories/Probability/Etemadi.v` | original over `Probability/EtemadiNonneg` [25] |
| `theories/Statistics/LinearRegression.v` | original over section 11's `LinearMap`, `LeastSquares` and `Symmetric` [26] |
| `theories/Probability/SquareMartingale.v` | original over `Probability/MartingaleConvergence` [27] |
| `theories/Probability/CondExpIndependent.v` | original over `Measure/CondExpTower`, `CondExpSets` and `Probability/Independence` [28] |
| `theories/Probability/SubGaussian.v` | original over `Analysis/HoeffdingBound` and `Probability/MarkovIntegral` [29] |
| `theories/Probability/IndependentBlock.v` | original over `Probability/IndependentSeqNonneg` and `IndependentProduct` [30] |
| `theories/Probability/Hoeffding.v` | original over `Probability/IndependentBlock`, `SubGaussian` and `UnionBound` [31] |
| `theories/Probability/MartingaleDifference.v` | original over `Measure/CondExpRealFactor` and `Analysis/HoeffdingBound` [32] |
| `theories/Probability/Azuma.v` | original over `Probability/MartingaleDifference`, `Martingale` and `SubGaussian` [33] |
| `theories/Probability/Bernstein.v` | original over `Probability/BinomialMoments`, `Analysis/PolyFun` and `UniformContinuity` [34] |
| `theories/Probability/Weierstrass.v` | original over `Probability/Bernstein` [35] |
| `theories/Probability/ClosureLattice.v` | original over `Probability/Weierstrass`, `Topology/RealContinuous` and `FunctionAlgebra` [36] |
| `theories/Probability/StoneWeierstrass.v` | original over `Probability/ClosureLattice` and `Topology/Compact` [37] |
| `theories/Probability/RobbinsSiegmund.v` | original over `Probability/MartingaleConvergence` and `Analysis/RobbinsSiegmundPath` [38] |
| `theories/Probability/FiniteUnion.v` | original over `Probability/ProbabilityMeasure` and `Combinatorics/FiniteSum` [39] |
| `theories/Probability/Ramp.v` | original over `Measure/IndicatorReal` and `Analysis/Continuity` [40] |
| `theories/Probability/WeakConvergence.v` | original over `Probability/LebesgueExpectation` and `Measure/DominatedConvergence` [41] |
| `theories/Probability/WeakDistribution.v` | original over `Probability/WeakConvergence`, `Ramp` and `DistributionFunction` [41] |
| `theories/Probability/StepApprox.v` | original over `Probability/LebesgueExpectation` and `DistributionFunction` [42] |
| `theories/Probability/WeakConverse.v` | original over `Probability/StepApprox`, `WeakDistribution` and `Analysis/MonotoneContinuity` [42] |
| `theories/Probability/ConvergenceInProbability.v` | original over `Probability/WeakConverse` and `Analysis/MonotoneContinuity` [43] |
| `theories/Probability/Slutsky.v` | original over `Probability/ConvergenceInProbability` and `WeakConvergence` [43] |
| `theories/Probability/SteinBound.v` | original over `Probability/NormalDensity`, `Analysis/ImproperLine`, `GaussianDerivative` and `LimitAtInfinity` [44] |
| `theories/Probability/IndependentLeaveOut.v` | original over `Probability/IndependentProduct` and `Measure/MeasureUnique` [45] |
| `theories/Probability/CentralLimit.v` | original over `Probability/SteinBound`, `IndependentLeaveOut` and `Analysis/DerivativeBound` [46] |
| `theories/Probability/LindebergBound.v` | original over `Probability/CentralLimit`, `SteinBound`, `IndependentLeaveOut` and `Measure/IntegrableSets` [47] |
| `theories/Probability/Lindeberg.v` | original over `Probability/LindebergBound` [48] |
| `theories/Probability/IndependentSeqSimple.v` | original over `Probability/IndependentSimple`, `Independence` and `Analysis/InfiniteProduct` [49] |
| `theories/Probability/IndependentSeqNonneg.v` | original over `Probability/IndependentSeqSimple` and `IndependentNonneg` [50] |
| `theories/Probability/IndependentBlockSigma.v` | original over `Measure/MeasureUnique` and `Probability/Independence` [51] |

Notes:

1. (`normal_entropy_integrand`, `normal_entropy_value`, `normal_entropy`)
2. (`IsProbabilityMeasure` refining `IsFiniteMeasure`, the record `ProbabilitySpace`; bound by one, complement, union bound under Univalence and `ExcludedMiddle`; normalisation of a finite measure; the Dirac measure under Funext and `ExcludedMiddle`; Folland, sections 1.3 and 10.1)
3. (the law of a measurable map into the Borel reals a probability measure; Folland, section 10.1. Until 2026-10-20 the file also had a class `IsRandomVariable` restating `IsMeasurableMap`, with its events `f ≤ t`, constants and Borel composites, which `Measure/MeasurableReal` and `MeasurableMap` prove; fixing S6-12 deleted them)
4. (the distribution function of a Borel probability measure on `R`: in `[0, 1]`, monotone, right-continuous along `t + 1 / (n + 1)`, limits `0` and `1` along `-n` and `n`, under Univalence and `ExcludedMiddle`; Folland, sections 1.5 and 10.1)
5. (finite selections of a sequence of events by a Boolean mask below `N`: their meet and the product of their weights, dropping one index, empty selections, measurability under `ExcludedMiddle`; the meet of two selections over the same mask, moved here from `IndependentBlock` on 2026-10-21)
6. (independent events, mutual independence of a sequence as every finite selection multiplying, independent random variables and sequences of them; symmetry, the complement of one of two independent events, mutual gives pairwise, rays of independent random variables, functions of an independent sequence (moved from `Hoeffding` on 2026-10-21), under Univalence and `ExcludedMiddle`; Durrett, *Probability: Theory and Examples*, section 2.1)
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
30. (`E Π_{k<N} h k ∘ g k = Π_{k<N} E (h k ∘ g k)` for an independent sequence `g` and integrable factors, by induction on the factors past which all are non-negative, each split into its positive and negative parts; under `ExcludedMiddle`, no countable choice; until 2026-10-21 by the π-λ route under `HasTrChoice 0 nat`, now `IndependentBlockSigma` [51]; Durrett, *Probability: Theory and Examples*, Theorem 2.1.12, for the statement)
31. (sums of independent sub-Gaussian variables sub-Gaussian with the summed proxies; Hoeffding's inequality `P (Σ (f k - E f k) ≥ t) ≤ e^{-2t²/Σ (b_k - a_k)²}`, two-sided with a factor `2`, and for `m + 1` sequences at once by the union bound; under `ExcludedMiddle` (until 2026-10-21 also `HasTrChoice 0 nat`); Boucheron, Lugosi and Massart, Theorem 2.8, and Vershynin, Theorem 2.2.6, for the statements)
32. (a square-integrable variable with zero integral over every set of a sub-σ-algebra `G` is orthogonal to every bounded `G`-measurable function; the conditional form of Hoeffding's lemma, `E (W e^{λ D}) ≤ e^{λ²(b - a)²/8} E W` for `D` in `[a, b]` and bounded non-negative `G`-measurable `W`; under `ExcludedMiddle` (choice until 2026-10-21); Williams, *Probability with Martingales*, section 9.7, and Boucheron, Lugosi and Massart, Lemma 2.2, for the statements)
33. (the increments of a martingale have zero integral over the sets of the past; with increments in `[a_k, b_k]`, `Y n - Y 0` is sub-Gaussian with proxy `Σ (b_k - a_k)²/4`; the Azuma-Hoeffding inequality `P (Y n - Y 0 ≥ t) ≤ e^{-2t²/Σ (b_k - a_k)²}`, two-sided with a factor `2`; Azuma's inequality `e^{-t²/(2 Σ c_k²)}` for `|Y (k+1) - Y k| ≤ c_k`; under `ExcludedMiddle` (choice until 2026-10-21); Williams, exercise E14.2, for the statements)
34. (Bernstein polynomials as binomial expectations of `f (k / n)`, polynomial functions; `|B_n f x - f x| ≤ eps + 2 M / (d² n)` on `[0, 1]` from the binomial variance; Bernstein (1912) as in Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, section VII.2, for the statements)
35. (a continuous function on `[0, 1]`, and by an affine change of variable on any `[a, b]`, is a uniform limit of polynomial functions; under `ExcludedMiddle`; Feller, vol. II, section VII.2, and Rudin, *Principles of Mathematical Analysis*, 7.26, for the statement)
36. (the absolute value a uniform limit of polynomial functions on `[-M, M]`; the uniform closure of a function algebra of continuous functions on a compact metric space closed under absolute values, maxima and minima; under `ExcludedMiddle`; Rudin, 7.32)
37. (finite maxima and minima of families of functions; the lower envelope at a point by a finite subcover; the Stone-Weierstrass theorem: a point-separating function algebra of continuous functions on a compact metric space has every continuous function in its uniform closure; under `ExcludedMiddle`; Rudin, 7.32, and Bourbaki, *General Topology*, X.4.2)
38. (the Robbins-Siegmund lemma with deterministic perturbations in integral form: non-negative adapted `V`, `Z` with `∫_A V (t+1) ≤ ∫_A (V t - Z t + c t)` on the sets of `F t` and `Σ c` bounded give `V t` convergent and `Σ Z t` finite almost surely, through the submartingale `Σ_{k<t} c k - V t - Σ_{k<t} Z k`, bounded in `L¹`; with `Z t ≥ a t V t` and `Σ a` divergent, `V t → 0`; Robbins and Siegmund (1971) for the statement)
39. (the union bound `P (sup U) ≤ Σ_i P (U i)` over a finite index type, by induction over `Fin n` and an enumeration; 2026-10-20; nothing copied)
40. (`clamp` 1-Lipschitz, so continuous; the continuous ramp from `1` up to `a` to `0` from `b` on, between the indicators of `(-∞, a]` and `(-∞, b]`; 2026-10-21)
41. (weak convergence of laws on `R` by bounded continuous test functions, convergence in distribution as weak convergence of laws, the continuous mapping theorem, pointwise convergence giving convergence in distribution by dominated convergence, and distribution functions converging at continuity points of the limit through ramps; Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, p. 25 (the Portmanteau theorem, condition 3 to condition 1), for the statements; 2026-10-21)
42. (step functions on a grid of continuity points of the limit approximating a bounded continuous function, uniformly continuous between two small tails; distribution functions converging at continuity points give weak convergence, so the two definitions of convergence in distribution agree; Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, pp. 25 and 26 (the Portmanteau theorem, condition 1 to condition 3), for the statement; 2026-10-21)
43. (closeness and convergence in probability by `P (η < |f n - h n|) → 0`; a sequence close in probability to one converging in distribution has the same limit, by squeezing distribution functions between continuity points; convergence in probability gives convergence in distribution; tightness; Slutsky's theorem for `f n + g n` and `f n g n` with `g n → c` in probability; Mathlib `MeasureTheory/Function/ConvergenceInDistribution` at 56a0058 (`tendstoInDistribution_of_tendstoInMeasure_sub`, `TendstoInDistribution.prodMk_of_tendstoInMeasure_const`) for the statements, nothing copied; 2026-10-21)
44. (the standard normal density and `φ' = - w φ`; a primitive `Φ` of `k φ` with equal limits at both ends stays within `2 M φ (w) / (1 + |w|)` of them, by the Mills-type function `φ (t) / (1 + t)`; every bounded solution of `g' = w g + k` has `|g| (1 + |w|) ≤ 2 M` and `|g'| ≤ 3 M`; the normal expectation of a bounded continuous `h` exists, and the bounded solution of `f' - w f = h - c` has two bounded derivatives when `h'` is bounded; under `ExcludedMiddle`; Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), arXiv 1109.1880v1, Lemma 2.5 (p. 9), for the solution and the shape of its bounds, the constants cruder and the second-derivative bound argued afresh; 2026-10-21)
45. (the events of the terms of an independent sequence other than the `i`-th, below `n`, form a π-system whose generated σ-algebra is independent of the `i`-th term; a function of the sum of those terms and a function of the `i`-th are independent, and the expectation of their product factors; `E [u (S) X] = E u (S) E X` and `E [u (S) X²] = E u (S) E X²` for a bounded continuous `u`; under Univalence, `ExcludedMiddle` and `HasTrChoice 0 nat`; Durrett, *Probability: Theory and Examples*, Theorem 2.1.7, for the statement; 2026-10-21)
46. (the central limit theorem with rate by Stein's method: for independent `X k` with `E X k = 0`, `E X k² = 1`, `E |X k|³ ≤ β` and `W = Σ X k / √n`, `|E h (W) - c| ≤ 3 (2 (H + |c|) + H₁) (1 + β / 2) / √n` for `h` bounded by `H` with derivative bounded by `H₁` and normal expectation `c`, so `E h (W) → c`; under Univalence, `ExcludedMiddle` and `HasTrChoice 0 nat`; Ross, arXiv 1109.1880v1, Theorem 3.2 with Lemmas 3.3 and 3.4 (pp. 10 and 11), in the third-moment form the remark after Theorem 3.2 (p. 10) mentions; 2026-10-21)
47. (Stein's bound for one row of independent variables with mean `0` and variances summing to `1`: `|E h (W) - c| ≤ B₂ (3 ε / 2 + L (ε) / ε) + 2 B₁ L (ε)` with `L (ε) = Σ E [Xᵢ² 1[|Xᵢ| > ε]]`, `B₁ = 3 (H + |c|)`, `B₂ = 3 (2 (H + |c|) + H₁)`; the Taylor remainder split at `ε`, and `E |Xᵢ| ≤ ε + E [Xᵢ² 1[|Xᵢ| > ε]] / ε` in place of a third moment; under Univalence, `ExcludedMiddle` and `HasTrChoice 0 nat`; the condition is (3.34) of Ross, "Fundamentals of Stein's method", Probability Surveys 8 (2011), arXiv 1109.1880v1, section 3.5.2, p. 30, whose zero-bias proof is not followed; 2026-10-21)
48. (the central limit theorem under Lindeberg's condition for a triangular array with independent rows, means `0` and row variances summing to `1`: `L (ε) → 0` for every `ε > 0` gives `E h (Wₘ) → c` for bounded `h` with bounded derivative; second moments only; Ross, arXiv 1109.1880v1, (3.34), p. 30, for the statement; 2026-10-21)
49. (products of simple functions of an independent sequence: `E Π_{k<N} φ k ∘ g k = Π_{k<N} E (φ k ∘ g k)` for simple `φ k` given by representations, from mutual independence for indicators and by induction on the factors past which all are indicators; under Univalence and `ExcludedMiddle`, no countable choice; Durrett, *Probability: Theory and Examples*, Theorem 2.1.12, for the statement; 2026-10-21)
50. (`Π_{k<N} g k` integrable with `E Π_{k<N} g k = Π_{k<N} E (g k)` for an independent sequence of integrable variables non-negative below `N`, by monotone convergence of the products of simple approximants; under Univalence and `ExcludedMiddle`, no countable choice; Durrett, *Probability: Theory and Examples*, Theorem 2.1.12, for the statement; 2026-10-21)
51. (the π-λ part of the former `IndependentBlock`, kept for the σ-algebra a block generates: the block events a π-system, the generated σ-algebra independent of the next term, the block's terms measurable for it; under `ExcludedMiddle` and `HasTrChoice 0 nat`, the latter for Dynkin's theorem at every universe; Durrett, *Probability: Theory and Examples*, Theorems 2.1.7 and 2.1.12, for the statements; 2026-10-21)
