# Original: analysis and complexity

Rows for the original files (no upstream proof) under `theories/Analysis/`
and `theories/Complexity/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Analysis/Exp.v` | original (`exp` the series of `ExpSeries`, its three laws from `ExpModel`, axioms until 2026-10-21; the rest derived) |
| `theories/Analysis/Ln.v` | original (`ln` the inverse of `LnModel`, its law from there, axioms until 2026-10-21; the rest derived) |
| `theories/Analysis/Rpower.v` | original (defined as exp (y * ln x); `Rpower_mult_base` added 2026-10-23) |
| `theories/Analysis/Sqrt.v` | original (defined by cases on trichotomy; `sqrt_exp_ln`, `ln_sqrt`, `sqrt_mult` added 2026-10-18; `sqrt_unique`, `sqrt_square`, `sqrt_mult_nonneg` added and `sqrt_le_mono`, `abs_le_sqrt` moved in from `SeriesThresholds` and `MDP/SoftmaxStep` 2026-10-21) |
| `theories/Analysis/Sequences.v` | original (`Un_cv` with the truncated existential, a proposition under Funext; Stdlib `Rseries`, `SeqProp` names) |
| `theories/Analysis/LimitAlgebra.v` | original (the algebra of limits; Stdlib `SeqProp` names) |
| `theories/Analysis/LimitOrder.v` | original (limits and order, the squeeze, squares bounded by a null sequence (2026-10-20); Stdlib `SeqProp`, `Rlimit` shapes) |
| `theories/Analysis/Series.v` | original (`infinite_sum` as `Un_cv` of `sum_f_R0`; Stdlib `Rfunctions`, `PartSum` names) |
| `theories/Analysis/PowLimit.v` | original (`pow_lt_1_zero` through Bernoulli's inequality and a squeeze; Stdlib `Rfunctions` name) |
| `theories/Analysis/GeometricSeries.v` | original (the finite and infinite geometric series; Stdlib `Rfunctions`, `PartSum` (`tech3`), `Rseries` names) |
| `theories/Analysis/FunctionLimits.v` | original (the punctured neighbourhood with a truncated existential; `limit_pt` for Stdlib's `limit1_in` off the point) |
| `theories/Analysis/Continuity.v` | original [1] |
| `theories/Analysis/Derivatives.v` | original [2] |
| `theories/Analysis/ChainRule.v` | original (the chain rule through the Caratheodory slope, by `R_decidable_paths`; affine substitutions, with translates and the reflection as cases) |
| `theories/Analysis/CauchyComplete.v` | original [3] |
| `theories/Analysis/MonotoneConvergence.v` | original (`growing_cv` under `ExcludedMiddle` as a section hypothesis, the statement implying LPO; sequences growing or shrinking from an index on, 2026-10-20) |
| `theories/Analysis/IntervalCover.v` | original [4] |
| `theories/Analysis/ExtremeValue.v` | original (bounds and extreme values on [a, b] under `ExcludedMiddle`) |
| `theories/Analysis/Rolle.v` | original (`Rolle` under `ExcludedMiddle` through the extreme value theorem) |
| `theories/Analysis/MeanValue.v` | original (under `ExcludedMiddle`: `MVT` through Rolle and the chord); the zero-derivative, comparison, strict-monotonicity and bounded-increment laws moved in from `TrigIdentities`, `LnBounds`, `CosZero` and `DerivativeBound` on 2026-10-22 (S5-9) |
| `theories/Analysis/ExpDerivative.v` | original [5] |
| `theories/Analysis/LnDerivative.v` | original [6] |
| `theories/Analysis/UniformContinuity.v` | original [7] |
| `theories/Analysis/DarbouxSums.v` | original [8] |
| `theories/Analysis/Integral.v` | original [9] |
| `theories/Analysis/IntegralContinuous.v` | original [10] |
| `theories/Analysis/DarbouxAlgebra.v` | original (monotonicity, scaling and splitting of Darboux sums) |
| `theories/Analysis/DarbouxPlus.v` | original [11] |
| `theories/Analysis/IntegralLinear.v` | original (integrability by squeezing; Stdlib `RiemannInt_P10`, `P13`, `P19` statements, proof different; `RiemannInt_ext` moved here from `GaussianDerivative` on 2026-10-21) |
| `theories/Analysis/IntegralAdditive.v` | original (Chasles' relation; Stdlib `RiemannInt_P22`, `P23`, `P24`, `P26` statements, proof different) |
| `theories/Analysis/IntegralDerivative.v` | original (the derivative of an integral from bounds on its increments) |
| `theories/Analysis/Primitive.v` | original [12] |
| `theories/Analysis/FTC.v` | original [13] |
| `theories/Analysis/Improper.v` | original (improper integrals over a half-line and their algebra) |
| `theories/Analysis/ImproperComparison.v` | original (under `ExcludedMiddle`, the comparison test as the least upper bound of the integrals over [a, b]; from a merely bound, `improper_from_bounded`, 2026-10-21) |
| `theories/Analysis/ImproperLine.v` | original [14] |
| `theories/Analysis/ImproperExp.v` | original (under `ExcludedMiddle`, the improper integral of the exponential decay by `FTC_Riemann`) |
| `theories/Analysis/IntermediateValue.v` | original (the intermediate value theorem by the least upper bound of the points where `f ≤ 0`; no `ExcludedMiddle`) |
| `theories/Analysis/MonotoneInverse.v` | original (the inverse through the intermediate value theorem after clamping, continuous at interior points by a bracket) |
| `theories/Analysis/IntegrationRules.v` | original [15] |
| `theories/Analysis/TaylorPoly.v` | original [16] |
| `theories/Analysis/Taylor.v` | original (under `ExcludedMiddle`: the Lagrange remainder by Rolle on an auxiliary function, for `a < x`) |
| `theories/Analysis/AbsoluteSeries.v` | original [17] |
| `theories/Analysis/RatioTest.v` | original (the ratio test, with the limit form at `k = (L + 1) / 2`) |
| `theories/Analysis/Radius.v` | original (Abel's lemma; the radius by completeness, its inside under `ExcludedMiddle`) |
| `theories/Analysis/CauchyProduct.v` | original (Mertens' theorem by a split at an index) |
| `theories/Analysis/UniformConvergence.v` | original (uniform convergence on `[lo, hi]`, continuity of the limit at interior points, the Weierstrass M-test) |
| `theories/Analysis/UniformDerivative.v` | original [18] |
| `theories/Analysis/PowerSeriesTerms.v` | original (partial sums of a power series and their derivatives, bounded by the ratio test) |
| `theories/Analysis/PowerSeries.v` | original (continuity by the M-test and Abel's lemma; the derivative under `ExcludedMiddle`) |
| `theories/Analysis/ExpSeries.v` | original (the exponential series converges at every radius by the ratio test) |
| `theories/Analysis/ExpBinomial.v` | original [19] |
| `theories/Analysis/ExpModel.v` | original [20] |
| `theories/Analysis/LnModel.v` | original [21] |
| `theories/Analysis/ParamCover.v` | original (the tube lemma on [a, b] by the supremum argument of `IntervalCover`) |
| `theories/Analysis/ParamContinuity.v` | original (joint continuity on a rectangle gives uniform continuity there and a continuous parametric integral) |
| `theories/Analysis/ParamDerivative.v` | original (`slice_quotient`, `integral_quotient`, `param_derivative`: Leibniz's rule) |
| `theories/Analysis/LipschitzIntegrable.v` | original (uniformly continuous and Lipschitz functions are integrable) |
| `theories/Analysis/Pi.v` | original (`pi` as twice the integral of `1 / (1 + x^2)` over [0, 1], with bounds) |
| `theories/Analysis/JointContinuity.v` | original (joint continuity at a point and its algebra) |
| `theories/Analysis/GaussianDerivative.v` | original; outline from K. Conrad, "The Gaussian integral" (the parametric integral and its derivative) |
| `theories/Analysis/Gaussian.v` | original; outline from K. Conrad, "The Gaussian integral" (the bounds and limit giving `gaussian_integral`) |
| `theories/Analysis/IntegralPiecewise.v` | original (functions agreeing on an open interval have the same integral over its closure) |
| `theories/Analysis/ExpPolyDecay.v` | original (polynomials times exponential decay vanish at infinity) |
| `theories/Analysis/ImproperPiecewise.v` | original (improper integrals of functions that vanish, are shifted, agree, or have a primitive) |
| `theories/Analysis/ImproperAlgebra.v` | original (the whole-line counterparts of `Analysis/Improper`'s lemmas) |
| `theories/Analysis/ImproperSubstitution.v` | original [22] |
| `theories/Analysis/GaussianTail.v` | original (bounds and vanishing of the Gaussian and its first moment) |
| `theories/Analysis/VectorBounds.v` | original over section 11's `DotProduct` and `EuclideanNorm` [23] |
| `theories/Analysis/FrechetDerivative.v` | original over `Analysis/VectorBounds` [24] |
| `theories/Analysis/OpenVec.v` | original (`IsOpenVec`, a squared ball `dot k k < r` inside the set around each of its points, with `isopenvec_at` and `isopenvec_full`; added to `FrechetDerivative` with section 16's (b′) [136 of `Original-Algebra.md`], moved here on 2026-10-28) |
| `theories/Analysis/DirectionalDerivative.v` | original over `Analysis/FrechetDerivative` and section 5's `Derivatives` [25] |
| `theories/Analysis/VecChainRule.v` | original over `Analysis/FrechetDerivative` [26] |
| `theories/Analysis/Gradient.v` | original over `Analysis/FrechetDerivative`, `DirectionalDerivative` and `VecChainRule` [27] |
| `theories/Analysis/PartialIncrement.v` | original over `Analysis/MeanValue` and `Gradient`, under `ExcludedMiddle` [28] |
| `theories/Analysis/ContinuousPartials.v` | original over `Analysis/PartialIncrement`, under `ExcludedMiddle` [29] |
| `theories/Analysis/SecondDifference.v` | original over `Analysis/PartialIncrement`, under `ExcludedMiddle` [30] |
| `theories/Analysis/SecondPartials.v` | original over `Analysis/SecondDifference` and `ContinuousPartials`, under `ExcludedMiddle` [31] |
| `theories/Analysis/LineDerivative.v` | original over `Analysis/Gradient` and `DirectionalDerivative` [32] |
| `theories/Analysis/Taylor2.v` | original over `Analysis/LineDerivative`, `PartialIncrement` and `ContinuousPartials`, under `ExcludedMiddle` [33] |
| `theories/Analysis/SecondOrder.v` | original over `Analysis/Taylor2`, `SecondPartials` and section 5's `Rolle`, under `ExcludedMiddle` [34] |
| `theories/Analysis/InverseSquares.v` | original over `Analysis/Series` and `AbsoluteSeries` [35] |
| `theories/Analysis/SquareSums.v` | original over `Hierarchy/RangeSum` [36] |
| `theories/Analysis/Cesaro.v` | original over `Analysis/Sequences` and `SquareSums` [37] |
| `theories/Analysis/GeometricIndices.v` | original over `Analysis/SquareSums` [38] |
| `theories/Analysis/GeometricInterpolation.v` | original over `Analysis/GeometricIndices` [39] |
| `theories/Analysis/FiniteMax.v` | original over `Combinatorics/FiniteSum` [40] |
| `theories/Analysis/FiniteArgmax.v` | original over the kernel's `Finite` and `merely_rec_hset` [41] |
| `theories/Analysis/AbelSummation.v` | original [42] |
| `theories/Analysis/HoeffdingBound.v` | original [43] |
| `theories/Analysis/PolyFun.v` | original [44] |
| `theories/Analysis/RobbinsSiegmundPath.v` | original over `Analysis/MonotoneConvergence` and `LimitOrder` [45] |
| `theories/Analysis/LimitFiniteSum.v` | original over `Analysis/FunctionLimits`, `Derivatives` and `LimitAlgebra` [46] |
| `theories/Analysis/GradientProduct.v` | original over `Analysis/Gradient` and section 5's `Derivatives` [47] |
| `theories/Analysis/MonotoneSubsequence.v` | original over `Analysis/MonotoneConvergence` and `Combinatorics/BoundedSearch`, under `ExcludedMiddle` [48] |
| `theories/Analysis/BolzanoWeierstrass.v` | original over `Analysis/MonotoneSubsequence`, `MonotoneConvergence` and `LimitAlgebra`, under `ExcludedMiddle` [49] |
| `theories/Analysis/TrigSeries.v` | original over `Analysis/ExpSeries` and `Radius` [50] |
| `theories/Analysis/TrigDerivative.v` | original over `Analysis/TrigSeries` and `PowerSeries`, the derivatives under `ExcludedMiddle` [50] |
| `theories/Analysis/TrigIdentities.v` | original over `Analysis/TrigDerivative` and `MeanValue`, under `ExcludedMiddle` [50] |
| `theories/Analysis/Reciprocal.v` | original over `Analysis/FunctionLimits` and `Derivatives` [51] |
| `theories/Analysis/CosZero.v` | original over `Analysis/TrigIdentities`, `MeanValue` and `IntermediateValue`, under `ExcludedMiddle` [51] |
| `theories/Analysis/Tan.v` | original over `Analysis/CosZero`, `Reciprocal`, `IntegrationRules` and `Pi`, under `ExcludedMiddle` [51]; `cos_pi`, `sin_pi` added 2026-10-21 |
| `theories/Analysis/Arctan.v` | original over `Analysis/Tan`, under `ExcludedMiddle` [51] |
| `theories/Analysis/GammaNat.v` | original over `Analysis/ImproperExp`, `ExpPolyDecay` and `IntegrationRules`, under `ExcludedMiddle` [52] |
| `theories/Analysis/ImproperLeft.v` | original over `Analysis/Improper` and `ImproperComparison`, the comparison under `ExcludedMiddle` [53] |
| `theories/Analysis/ImproperPower.v` | original over `Analysis/ImproperLeft`, `Rpower` and `FTC`, the integrals under `ExcludedMiddle` [53] |
| `theories/Analysis/ImproperShift.v` | original over `Analysis/Improper`, `ImproperLeft` and `IntegralAdditive` [54] |
| `theories/Analysis/GammaReal.v` | original over `Analysis/GammaNat`, `ImproperPower`, `ImproperShift` and `ImproperComparison`, under `ExcludedMiddle` [54] |
| `theories/Analysis/GammaRecurrence.v` | original over `Analysis/GammaReal`, `IntegrationRules` and `ExpPolyDecay`, under `ExcludedMiddle` [55] |
| `theories/Analysis/GammaHalf.v` | original over `Analysis/GammaReal`, `Gaussian` and `IntegrationRules`, under `ExcludedMiddle` [56] |
| `theories/Analysis/GammaConvex.v` | original over `Analysis/GammaReal`, `Young` and `ImproperLeft`, under `ExcludedMiddle` [57]; `exp_affine_convex`, the pointwise bound for any exponent affine in `x`, added 2026-10-23 |
| `theories/Analysis/LogConvexUnique.v` | original over `Analysis/Ln` [58] |
| `theories/Analysis/BohrMollerup.v` | original over `Analysis/GammaConvex`, `GammaRecurrence` and `LogConvexUnique`, under `ExcludedMiddle` [59] |
| `theories/Analysis/LnBounds.v` | original over `Analysis/LnDerivative` and `MeanValue`, the bounds under `ExcludedMiddle` [60] |
| `theories/Analysis/StirlingSequence.v` | original over `Analysis/LnBounds`, `MonotoneConvergence` and `TaylorPoly`, under `ExcludedMiddle` [60] |
| `theories/Analysis/GammaHalfInt.v` | original over `Analysis/GammaConvex`, `GammaRecurrence` and `GammaHalf`, under `ExcludedMiddle` [61] |
| `theories/Analysis/Stirling.v` | original over `Analysis/StirlingSequence` and `GammaHalfInt`, under `ExcludedMiddle` [61] |
| `theories/Analysis/BetaReal.v` | original over `Analysis/ImproperPower` and `ImproperLeft`, under `ExcludedMiddle` [74] |
| `theories/Analysis/BetaRecurrence.v` | original over `Analysis/BetaReal`, `ImproperPower` and `ImproperShift`, under `ExcludedMiddle` [75] |
| `theories/Analysis/BetaGamma.v` | original over `Analysis/BetaRecurrence`, `GammaConvex`, `BohrMollerup` and `GammaHalf`, under `ExcludedMiddle` [76] |
| `theories/Analysis/ConvexSet.v` | original over section 2's axiomatic reals and `Reals/Sum` [62] |
| `theories/Analysis/ConvexFunction.v` | original over `Analysis/ConvexSet` [63] |
| `theories/Analysis/ConvexTangent.v` | original over `Analysis/ConvexFunction` and `Derivatives`, `ChainRule` [64] |
| `theories/Analysis/Complex.v` | original over section 2's axiomatic reals [65] |
| `theories/Analysis/ComplexModulus.v` | original over `Analysis/Complex` and `Sqrt` [66] |
| `theories/Analysis/ComplexCauchy.v` | original over `Analysis/ComplexModulus`, `Sequences` and `CauchyComplete` [67] |
| `theories/Analysis/ComplexSeries.v` | original over `Analysis/ComplexCauchy`, `Series` and `AbsoluteSeries` [68] |
| `theories/Analysis/ComplexPowerSeries.v` | original over `Analysis/ComplexSeries` and `Radius`, the inside of the radius under `ExcludedMiddle` [69] |
| `theories/Analysis/ComplexExp.v` | original over `Analysis/ComplexPowerSeries`, `ExpSeries`, `TrigSeries` and `Tan`, `exp (i π) = -1` under `ExcludedMiddle` [70] |
| `theories/Analysis/MonotoneContinuity.v` | original over `Analysis/MonotoneConvergence`, `PowLimit` and `Reals/Completeness` [71] |
| `theories/Analysis/DerivativeBound.v` | original over `Analysis/MeanValue` and `ChainRule` [72] |
| `theories/Analysis/LimitAtInfinity.v` | original over `Analysis/CauchyComplete` and `ImproperComparison` [73] |
| `theories/Analysis/RealsUncountable.v` | original (Cantor's nested-interval argument, thirds chosen by the trichotomy of `R`, the point found by `completeness`; the uncountability of agda-unimath `set-theory.uncountable-sets` for the definition only; 2026-10-22) |
| `theories/Analysis/ExpBernsteinBound.v` | original over `Analysis/ExpSeries`, `GeometricSeries`, `AbsoluteSeries` and `TaylorPoly` [77] |
| `theories/Analysis/BoundedOscillation.v` | original (a real function bounded above with values within `c` of each other takes them in some `[a, a + c]`, by the least upper bound; moved from `Probability/McDiarmidSharp` on 2026-10-28) |
| `theories/Analysis/BoundedDifferences.v` | original (splices of sequences, and a function of sequences with bounded coordinate differences bounded by telescoping along them; sections 1 and 2 of `Probability/DoobProcess`, moved from it on 2026-10-30) |
| `theories/Analysis/HalfPow.v` | original (the halving sequence `1 / 2^n`, its partial sums and the tolerances `eps / 2^(k+1)`; moved from `Topology/Dyadic` and `Measure/LebesgueOuter` on 2026-10-29, replacing `Measure/SigmaFiniteWeight`'s copy, fixing S12-10) |
| `theories/Complexity/Asymptotic.v` | original; statements after Lehman, Leighton and Meyer (2018) [78] |
| `theories/Complexity/AsymptoticSmall.v` | original; statements after Lehman, Leighton and Meyer (2018) and Balbach [79] |
| `theories/Complexity/GrowthScale.v` | original; statements after Lehman, Leighton and Meyer (2018) [80] |
| `theories/Complexity/PolyBound.v` | original; statements after Balbach [81] |
| `theories/Complexity/DivideConquer.v` | original; statement after Lehman, Leighton and Meyer (2018) [82] |
| `theories/Complexity/MasterTheorem.v` | original; statement after Lehman, Leighton and Meyer (2018) [83] |
| `theories/Complexity/MasterCase1.v` | original; statement after Lehman, Leighton and Meyer (2018) [84] |
| `theories/Complexity/MasterCase2.v` | original; statement after Lehman, Leighton and Meyer (2018) [85] |
| `theories/Complexity/LinearRecurrence.v` | original; statements after Lehman, Leighton and Meyer (2018) [86] |
| `theories/Complexity/AkraBazziExponent.v` | original; statement after Leighton (1996) [87] |
| `theories/Complexity/LeightonLemma.v` | original; statement and proof plan after Leighton (1996) [88] |
| `theories/Complexity/AkraBazzi.v` | original; statement and proof plan after Leighton (1996) [89] |
| `theories/Complexity/AkraBazziPerturbed.v` | original; statement and proof plan after Leighton (1996) [90] |
| `theories/Complexity/AkraBazziCorrection.v` | original; statement after Leighton (1996) [91] |
| `theories/Complexity/AkraBazziTheorem2.v` | original; statement after Leighton (1996) [92] |

Notes:

1. (`continuity_pt` as the limit at the value, as in Stdlib; the full-neighbourhood form by `R_decidable_paths`; Stdlib `Ranalysis1` names)
2. (`derivable_pt_lim` as `limit_pt` of the difference quotient at 0; Stdlib `Ranalysis1` names; `derivable_pt_lim_quadratic`, a derivative from an error bound quadratic in the increment)
3. (`Cauchy_crit`; `R_complete` from the completeness axiom applied to the reals eventually below the sequence, constructively)
4. (under `ExcludedMiddle`: `lub_approx`; `interval_cover`, local bounds of a class closed under maximum give a global bound, by the supremum argument)
5. (`(1 - h) (exp h - 1 - h) ≤ h * h` from the stub axioms, then `derivable_pt_lim_quadratic`; Stdlib `Exp_prop` names, proof different: Stdlib differentiates the power series)
6. (`(1 + t) (t - ln (1 + t)) ≤ t * t` from the stub axioms; Stdlib `Rpower` names, proof different: Stdlib inverts the derivative of `exp`)
7. (`Heine_cor2` under `ExcludedMiddle` by the supremum of the points with a modulus; Stdlib `Rtopology`, `RiemannInt` names, proof different: Stdlib uses compactness)
8. (lower and upper sums inductive over a partition with any bounding constant per piece); since 2026-10-19 a lower sum bounds the function below and an upper sum above
9. (`Riemann_integrable` as the Darboux criterion, `RiemannInt` by `completeness` on the lower sums; Stdlib `RiemannInt` names, proof different: Stdlib uses step functions)
10. (`continuity_implies_RiemannInt` under `ExcludedMiddle` through `Heine_cor2` and `archimedes`; Stdlib `RiemannInt` name, proof different)
11. (`lower_sum_shift`; `lower_sum_plus` over two partitions by splitting one at the points of the other; `upper_sum_plus` by negation)
12. (under `ExcludedMiddle` for `f` continuous everywhere, the oriented `primitive` by `Rle_lt_dec`; Stdlib `primitive`, `RiemannInt_P9`, `P28` statements, proof different)
13. (under `ExcludedMiddle`: `FTC_Riemann` through bounds on increments; Stdlib `FTC_Riemann` statement, proof different)
14. (improper integrals over the line as a joint limit, and from two halves by Chasles); since 2026-10-19 the integrals over `[-n, n]` tend to the improper integral
15. (under `ExcludedMiddle`: integration by parts by the product rule and `FTC_Riemann`; substitution by the chain rule into the oriented `primitive`)
16. (`Rfact` from the kernel's `factorial`; the derivative of the Taylor polynomial in its centre telescopes to `D (S n) t (x - t)^n / n!`)
17. (the comparison test through the Cauchy criterion; the geometric series absolutely; tails of a series from any index, partial sums of non-negative terms at most the sum, moved from `Analysis/ProductBounds` on 2026-10-20)
18. (under `ExcludedMiddle`: differentiation of a uniform limit by the mean value theorem, without continuity of the derivatives)
19. (the Cauchy coefficients of the exponential are the binomial theorem divided by `n!`, without binomial coefficients)
20. (the functional equation by Mertens' theorem; the record `ExpModel` of the four `Analysis/Exp` axioms and `exp_series_model`)
21. (the logarithm by the intermediate value theorem; the record `LnModel` of the two `Analysis/Ln` axioms and `ln_series_model`)
22. (improper integrals along affine substitutions by `RiemannInt_substitution_le`, of derivatives vanishing at infinity)
23. (squared norms in `R`ⁿ: `|u + v|² ≤ 2 |u|² + 2 |v|²`, coordinates below the norm, Cauchy-Schwarz for coordinatewise sums, `|A h|² ≤ K |h|²` with `K` the sum of squared entries, for matrices and through `matrix_of_hom` for linear maps; Mathlib `Matrix.frobenius_norm_mulVec` for the shape)
24. (`HasDerivativeAt`: a linear map with remainder `|r h|² ≤ ε |h|²` near `0`, squared so that no square root is needed; constants, linear maps, sums and scalars; continuity at the point; Spivak, *Calculus on Manifolds*, chapter 2; Mathlib `HasFDerivAt` for the shape)
25. (directional and partial derivatives through `derivable_pt_lim`; a derivative gives them, so it is unique and is the Jacobian of the partials; linear maps have their entries as partials; Spivak, chapter 2, theorem 2-7; Mathlib `HasFDerivAt.hasLineDerivAt`, `HasFDerivAt.unique` for the shapes)
26. (the chain rule: `g ∘ f` has the derivative `M ∘ L`, through the remainder `r_g k + M (r_f h)` and the bound `|f (x + h) - f x|² ≤ C |h|²` near `0`; Spivak, *Calculus on Manifolds*, chapter 2, theorem 2-2; Mathlib `HasFDerivAt.comp` for the shape)
27. (`HasGradientAt`: maps `R`ⁿ `→ R` as maps into `fvec 1` with derivative `v ↦ dot g v`; the gradient is the vector of partials and is unique; constants, `dot a`, `dot y y`, sums and scalars; one-variable derivatives as derivatives on `fvec 1`; the gradient of `φ ∘ f`; Spivak, chapter 2; Mathlib `HasGradientAt` for the shape)
28. (partials of real-valued maps; `|f (x + h) - f x - Σ c_j h_j| ≤ η Σ |h_j|` when the partials on the box of `h` are within `η` of `c`, by induction on `n` and the mean value theorem along the last coordinate; Spivak, chapter 2, the proof of theorem 2-8)
29. (partials that exist near `x` and are continuous at `x` give the gradient, and for maps into `R`ᵐ the derivative as the Jacobian of the partials; `(Σ |h_j|)² ≤ n |h|²` by Cauchy-Schwarz; a common radius for finitely many coordinates; Spivak, chapter 2, theorem 2-8)
30. (points `x + s eᵢ + t eⱼ` of a coordinate plane; partials as one-variable derivatives along its lines; the second difference `Δ`, symmetric in `(i, s)` and `(j, t)`; `|Δ - s t c| ≤ η |s| |t|` when the mixed partial stays within `η` of `c`, by the one-variable increment twice; Spivak, *Calculus on Manifolds*, chapter 2, problem 2-24)
31. (Schwarz's theorem: second partials that exist near `x`, with rows continuous at `x`, form a symmetric matrix at `x`, from the second difference on a square of side `ρ` with `4 ρ² < m`; Spivak, chapter 2, problem 2-24)
32. (the derivative of `t ↦ f (x + t h)` is `∇f · h`; derivatives of sums over `Fin n`; the derivative of `t ↦ D (x + t h) · h` is section 11's `quad_form` of the gradients of the partials; Spivak, chapter 2)
33. (Taylor's theorem to second order: `f (x + h) - f x - D x · h - hᵀ H(x) h / 2` at most `ε |h|²` near `0` when the partials have gradients near `x` with rows continuous at `x`, by the one-variable increment twice along `t ↦ x + t h`; `|hᵀ M h| ≤ e |h|²` when the squared entries of `M` sum to at most `e²`; Apostol, *Mathematical Analysis*, theorem 12.14)
34. (`IsLocalMin`; the gradient vanishes at a local minimum; the Hessian is positive semidefinite there, section 11's `matrix_psd`; a stationary point with `hᵀ H(x) h ≥ c |h|²` has `f (x + h) ≥ f x + c |h|² / 4` near `x`, so is a strict local minimum; Apostol, chapter 13, theorems 13.1 and 13.10; Mathlib `IsLocalMin.hasFDerivAt_eq_zero` for the first shape)
35. (`Σ 1/(k + 1)²` converges, by comparison with twice the telescoping series `Σ (1/(k + 1) - 1/(k + 2))`)
36. (each `n` as `K² + d` with `d ≤ 2K`; splitting and bounds of finite sums; a sum over `m < a` as a sum over a longer range of the terms with `m < a`; the finite Cauchy-Schwarz bound `(Σ_{i < m} aᵢ)² ≤ m Σ aᵢ²`)
37. (Cesàro means: if `uₙ → l` then the averages `(u₀ + ... + uₙ) / (n + 1)` tend to `l`)
38. (the indices `kₙ₊₁ = kₙ + ⌊kₙ / (j + 1)⌋ + 1`, growing by a factor between `1 + 1/(j + 1)` and that factor plus one; the tail bound `Σ_{n : m < kₙ} 1/kₙ² ≤ C / (m + 1)²`; a telescoping bound over an up-closed set)
39. (for non-decreasing non-negative `T` with `T kₙ / kₙ → μ` along every `index j`, `T (m + 1) / (m + 1) → μ`; Durrett, section 2.4, for the argument)
40. (the non-negative reals under `Rmax` a commutative monoid, so `fsum` in it is a maximum over a finite type with no chosen enumeration; `fmax f` bounds `f`, is non-negative and below every non-negative bound)
41. (an argmax along `Fin (S m)` by the decidable order; on a merely inhabited finite type an argmax merely exists and the maximum `amax` is one real, bounded, attained, monotone and 1-Lipschitz in the family)
42. (summation by parts, Abel's inequality, Cauchy sums under non-increasing weights in `[0, 1]`, statements after Knopp, *Theory and Application of Infinite Series*, section 43; for the lemma of Derman and Sacks)
43. (the real inequality of Hoeffding's lemma, `(1 - p) e^{-p h} + p e^{(1 - p) h} ≤ e^{h²/8}` for `p ∈ [0, 1]`, by the sign of the second derivative `(1/2 - q)²` of `h²/8 + p h - ln (1 - p + p e^h)`; the chord bound of `exp (λ x)` on `[a, b]` and its bound by the values at the ends; Boucheron, Lugosi and Massart, *Concentration Inequalities*, Lemma 2.2, for the statement)
44. (polynomial functions `R -> R` as the class generated by the constants and the identity under sums and products; closure under negation, scaling, powers, finite sums and composition; continuity; agreement with `Algebra/PolyEval`'s evaluation of formal polynomials, added 2026-10-21 for S9-2)
45. (an increasing bounded sequence converges; for non-negative `v`, `z`, `c` with `Σ c` bounded, `Σ_{k<t} c k - v t - Σ_{k<t} z k` convergent gives `v` convergent and `Σ z` finite; a non-negative convergent `y` with bounded `Σ a y` for `Σ a` divergent tends to 0; Robbins and Siegmund (1971) for the argument)
46. (limits and derivatives of sums over a list, over `Fin n` and over a finite type, any instance of `(R, +, 0)`; a squeeze to zero; 2026-10-20; the limit of a sum over a list of converging sequences, 2026-10-20; nothing copied)
47. (pointwise equal maps and equal gradients transported; the coordinate map's gradient the basis vector, from `grad_dot`; the square's gradient `2 f(x) ∇f(x)` from `grad_compose` with `derivable_pt_lim_mult`; Leibniz's rule by polarisation, `f g = ((f + g)² - f² - g²) / 2`; the gradient of a finite sum by induction with `grad_plus`; 2026-10-20; Spivak, *Calculus on Manifolds*, chapter 2, for the statements)
48. (strictly increasing indices and their composition; peaks; every real sequence has a monotone subsequence, following Lebl, *Basic Analysis I*, version 6.3, Exercise 2.3.10 (a), page 81; 2026-10-21; nothing copied)
49. (Bolzano–Weierstrass, Lebl, Theorem 2.3.8, page 78, proved through monotone subsequences rather than Lebl's bisection; coordinatewise on `fvec n`, through `Sequences.Un_cv_subseq`, moved there from `ExpModel` the same day; 2026-10-21; nothing copied)
50. (`sin` and `cos` as power series with signs `(c, s)` defined together, `(c_{k+1}, s_{k+1}) = (- s_k, c_k)`; their derivatives termwise; `sin² + cos² = 1`, parity and the addition formulas from one lemma, `f' = h` and `h' = - f` giving `f² + h²` constant; textbook statements; 2026-10-21; nothing copied)
51. (limits and derivatives of `1 / g` and `f / g` up to agreement near the point; `sin x ≤ x`, `1 - x² / 2 ≤ cos x`, `x - x³ / 6 ≤ sin x`, `cos x ≤ 1 - x² / 2 + x⁴ / 24` by comparing derivatives, so `cos 2 < 0` and the first zero of `cos` in `(0, 2)`; `π = 2 z` by substituting `x = tan t` in `Pi`'s `∫₀¹ dx / (1 + x²)`; `arctan` from the zero of `sin t - y cos t` on `[- π / 2, π / 2]`, a primitive of `1 / (1 + x²)` by the same substitution; textbook statements; 2026-10-21; nothing copied)
52. (the integrand `tⁿ e⁻ᵗ`, continuous; `∫₀ᵇ tⁿ⁺¹ e⁻ᵗ = - bⁿ⁺¹ e⁻ᵇ + (n + 1) ∫₀ᵇ tⁿ e⁻ᵗ` by parts; `Γ (n + 2) = (n + 1) Γ (n + 1)` at infinity by `poly_exp_decay`; `∫₀^∞ tⁿ e⁻ᵗ = n!`; Flajolet and Sedgewick, *Analytic Combinatorics* (2009; the book site's PDF dated 2008/10/3), appendix B.3, p. 744, equations (10) and (11), read 2026-10-21; nothing copied)
53. (improper integrals over `(a, b]` as limits of integrals over `[c, b]` as `c → a⁺`, mirroring `Improper` and `ImproperComparison`: uniqueness for `a < b`, sums, multiples, the order of integrands kept (`improper_left_le`, added 2026-10-21 for the Gamma function (c1)), and comparison of non-negative functions by the least upper bound of their integrals; the derivative `s tˢ⁻¹` of `Rpower t s` for `t > 0`, `∫_c^b tˢ⁻¹ = (bˢ - cˢ) / s`, and `∫₀¹ tˢ⁻¹ = 1 / s` for `s > 0`; 2026-10-21; a primitive tending to `L` at the left end gives the improper integral `F b - L`, and `∫₀ᵇ tˢ⁻¹ = bˢ / s`, added 2026-10-23 for the Gamma function (d1); nothing copied)
54. (integrals of functions agreeing on `[a, b]` equal, and so improper integrals over `[a, ∞)` and `(a, b]`; moving the lower end of an improper integral over `[a, ∞)` by Chasles' relation; a bounded integrable function's integral as its improper integral over `(a, b]`; `Γ s` for real `s > 0` as the improper integrals of `tˢ⁻¹ e⁻ᵗ` over `(0, 1]`, by comparison with `tˢ⁻¹`, and over `[1, ∞)`, its integrals merely below `n!` for `s - 1 ≤ n`; `Γ (n + 1) = n!` from `GammaNat`; Flajolet and Sedgewick, *Analytic Combinatorics* (2009; the book site's PDF dated 2008/10/3), appendix B.3, p. 744, equation (10) and the remark after (11), read for the statements; the Gamma function (b1), 2026-10-21)
55. (`∫_c^b tˢ e⁻ᵗ = cˢ e⁻ᶜ - bˢ e⁻ᵇ + s ∫_c^b tˢ⁻¹ e⁻ᵗ` for `0 < c` by parts; the boundary term vanishing at `0` by `Rpower_small` and at infinity below `bⁿ e⁻ᵇ` by `poly_exp_decay`; `Γ (s + 1) = s Γ s` from `gamma_eq`; Flajolet and Sedgewick, *Analytic Combinatorics* (2009; the book site's PDF dated 2008/10/3), appendix B.3, p. 744, equation (11), read for the statement; the Gamma function (b2), 2026-10-21)
56. (`∫_c^b t^(-1/2) e⁻ᵗ = 2 (G √b - G √c)` for `0 < c`, `G` the Gaussian primitive, by substituting `t = x²` through `Rpower t (/ 2)`; the halves `2 G 1` and `2 (√π / 2 - G 1)` by `Rpower_small` with the continuity of `G` and by `gauss_G_limit`; `Γ (1 / 2) = √π` from `gamma_eq`; Flajolet and Sedgewick, *Analytic Combinatorics* (2009; the book site's PDF dated 2008/10/3), appendix B.3, p. 744, equation (12), read for the statement; the Gamma function (b3), 2026-10-21)
57. (`e_s t = exp ((s - 1) ln t - t)`, at least `exp (- |s - 1| - 2)` on `[1, 2]`, so `Γ s > 0`; with `C = Γ x ^ λ Γ y ^ (1 - λ)`, `Young.convex_exp` gives `e_z ≤ C (λ e_x / Γ x + (1 - λ) e_y / Γ y)` for `z = λ x + (1 - λ) y`, and comparing the halves (`improper_left_le`, `improper_from_le`) gives `Γ z ≤ C`, so `ln Γ` is convex; the integral Hölder inequality done by hand; statement from E. Artin, *The Gamma Function* (transl. Butler, 1964), chapter 2, p. 13, by Theorem 1.9 of chapter 1, p. 10, checked against the book (S17-3); the Gamma function (c1), 2026-10-21)
58. (an `H` convex on `(0, ∞)`, `IsConvexOn` since 2026-10-21, with `H (x + 1) = ln x + H x` lies at `N + x`, `0 < x ≤ 1`, between `H N + ln N - (1 - x) ln (N + x)` and `H N + x ln N`, an interval of width at most `1 / N`; two such functions equal at `1` agree on `(0, ∞)`; the Bohr–Mollerup squeeze of E. Artin, *The Gamma Function* (transl. Butler, 1964), Theorem 2.1, p. 14, with J. A. Gubner, "The Gamma Function and Stirling's Formula" (2021), section 2, as a second source; checked against both (S17-3); 2026-10-21)
59. (`gamma_ext`, `Γ` extended by `1` off `(0, ∞)`; the logarithm of a positive log-convex `f` is convex on `(0, ∞)`, as `IsConvexOn` since 2026-10-21; the Bohr–Mollerup theorem, `f x = Γ x` for positive log-convex `f` with `f 1 = 1` and `f (x + 1) = x f x`; statement from E. Artin, *The Gamma Function* (transl. Butler, 1964), Theorem 2.1, p. 14, credited (preface, p. vi) to Bohr and Mollerup, *Laerebog i matematisk Analyse* III (1922), pp. 149–164; Gubner (2021), section 2, a second source; checked (S17-3); 2026-10-21)
60. (`2t / (2 + t) ≤ ln (1 + t) ≤ t - t²/2 + t³/3` for `t ≥ 0` by the sign of the derivative from `0`; the Stirling sequence `a n = ln m! - (m + 1/2) ln m + m` at `m = n + 1`, its step `(m + 1/2) ln (1 + 1/m) - 1` between `0` and `(1/m - 1/(m + 1)) / 2`, the gap `(5m + 2)(m - 1) / (12 m³ (m + 1))`; `a` decreasing and at least `1 / 2`, so `m! / (mᵐ e⁻ᵐ √m)` converges to `exp l ≥ exp (1 / 2)`; the usual elementary proof, written fresh; Flajolet and Sedgewick, *Analytic Combinatorics* (2009; the book site's PDF dated 2008/10/3), p. 4, read for the statement of Stirling's formula; the Gamma function (e1), 2026-10-21)
61. (`Γ (n + 1/2) 4ⁿ n! = (2n)! √π` by the recurrence from `Γ (1/2) = √π`; log-convexity at weight `1/2` squared, `Γ ((x + y)/2)² ≤ Γ x Γ y`, puts `m Γ (m + 1/2)²` between `(m!)² m / (m + 1/2)` and `(m!)²`; the Wallis ratio `W m = m Γ (m + 1/2)² / (m!)²` between `1 - 1/m` and `1`, and `W m s_m⁴ = 2π s_{2m}²` for the Stirling ratio `s`, so `s → √(2π)` and `m! / (mᵐ e⁻ᵐ √(2πm)) → 1`; Wendel's limit at the half-integers, the usual route, written fresh; Flajolet and Sedgewick (2009), p. 4, for the statement; 2026-10-21)
62. (convex subsets of `R`, `Algebra/Convex`'s `IsConvex R` since 2026-10-20; closed intervals and the half-lines `[0, ∞)`, `(0, ∞)`; zero-sum weights and rescaling; finite convex combinations stay inside; Boyd and Vandenberghe, *Convex Optimization*, section 2.1; moved from `Optimization/` on 2026-10-21, fixing S14-3)
63. (`IsConvexOn`; smaller subsets, sums, non-negative multiples; affine maps, the square and the absolute value convex; Boyd and Vandenberghe, sections 3.1 and 3.2; moved from `Optimization/` on 2026-10-21)
64. (`IsSupportedOn`: supporting lines give convexity; a convex function lies above its tangent where derivable, by a one-sided bound on the limit of the difference quotients along the chord; stationary points are minima; supported functions have monotone slopes; no `ExcludedMiddle`; Boyd and Vandenberghe, *Convex Optimization*, sections 3.1.3 and 4.2.3; moved from `Optimization/` on 2026-10-21)
65. (`C` a record of two reals, `Re` and `Im`; a commutative ring and a decidable field with `/ 0 = 0`, each law two `ring_paths` on the parts; decidable paths; `C_of_R` a ring map, `Ci² = -1`; no `ExcludedMiddle`; Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (2025), Definition 1.1.1 and Proposition 1.1.2 (p. 2), for the statements)
66. (`Cconj` an involutive field automorphism, `z Cconj z` real; `Cmod` as `sqrt (Re z² + Im z²)`, multiplicative, `Rabs` on the reals; the triangle inequality by Beck et al.'s proof, the cross term `Re (z Cconj w)` at most `Cmod z Cmod w`; no `ExcludedMiddle`; Beck et al., edition 1.6, Definitions 1.2.2 (p. 5) and 1.3.1, Propositions 1.3.3 (p. 10) and 1.3.4 (p. 11))
67. (`C_cv` and `C_Cauchy_crit` by the modulus, the shapes of `Un_cv` and `Cauchy_crit`; both hold exactly when they hold for the parts; `C_complete` from `R_complete` on the parts, constructively; Beck et al., edition 1.6, Definition 7.1.1 (p. 101), for convergence)
68. (`Csum` as `sum_range` at `C`, its parts the real partial sums; `C_infinite_sum` as `C_cv` of `Csum`, equivalent to the sums of the parts; absolute convergence by `sum_cv_compare` on each part; `Cmod_npow` by `npow_map`; Beck et al., edition 1.6, Definition 7.2.1 (p. 103) and Theorem 7.2.16 (p. 106), for the statements)
69. (`C_ps_term a z k = a k zᵏ`; Abel's lemma and bounded terms through the real series `Σ Cmod (a k) xᵏ` of `Radius`, so its radius is the complex radius; Beck et al., edition 1.6, Definition 7.4.1 and Theorem 7.4.3 (p. 111), for the statements)
70. (`Cexp` the power series with coefficients `1 / k!`, convergent everywhere by `exp_bounded`; `Cexp (C_of_R x) = C_of_R (exps x)`; Euler's formula `Cexp_Ci` termwise, the parts of `Ciᵏ` being `TrigSeries`' `cos_sign` and `sin_sign`, without `ExcludedMiddle`; `Cexp_Ci_pi` from `Tan`'s `cos_pi`, `sin_pi`; Beck et al., edition 1.6, Definition 3.4.1 (p. 47), whose formula is proved here on the imaginary axis)
71. (a nondecreasing function on `R` continuous at some point of every open interval, by nested intervals halving the rise and the least upper bound of their left ends, without `ExcludedMiddle`; Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, p. 26, for the need, met there by counting atoms; 2026-10-21)
72. (a derivative bounded by `B` in absolute value moves a function by at most `B |y - x|`; a second derivative bounded by `B` keeps it within `B t² / 2` of its tangent line, by monotone comparison functions on each side; under `ExcludedMiddle`; textbook statements (the mean value inequality and Taylor's theorem at order one, as bounds); 2026-10-21)
73. (limits of real functions at `+∞` and `-∞`; uniqueness, bounds passing to the limit, and a Cauchy criterion through the completeness of `R` along the naturals; textbook statements; 2026-10-21)
74. (the integrand `tˣ⁻¹ (1 - t)ʸ⁻¹`, its mirror at `1 - t` and its split by `t + (1 - t) = 1`; `(1 - t)ʸ⁻¹` between `2^(-|y - 1|)` and `2^|y - 1|` on `(0, 1/2]`; `B (x, y)` as the sum of the heads of `b (x, y)` and `b (y, x)` over `(0, 1/2]`, since Quince's improper integrals have a singular left end only, so symmetric by definition and positive; Artin, *The Gamma Function* (transl. Butler, 1964), p. 18, eq. (2.12); 2026-10-23)
75. (`tˣ (1 - t)ʸ` a primitive of `x b (x, y + 1) - y b (x + 1, y)` tending to `0` at `0`, so `x h (x, y + 1) - y h (x + 1, y) = 2^(-x) 2^(-y)` for each head `h`, whose boundary terms cancel in `x B (x, y + 1) = y B (x + 1, y)`; with `B (x, y) = B (x + 1, y) + B (x, y + 1)` this gives `B (x + 1, y) = x / (x + y) · B (x, y)`; `B (1, y) = 1 / y` from a primitive continuous at `0`; Artin, *The Gamma Function* (transl. Butler, 1964), p. 18, who integrates by parts once; 2026-10-23)
76. (`B (x, y)` log-convex in `x`, each head's integrand the exponential of an affine function of `x`, by the convexity of `exp` as for `Γ`; `x ↦ B (x, y) Γ (x + y) / Γ y` positive, log-convex, `1` at `1` and `f (x + 1) = x f x`, so `Γ` by Bohr–Mollerup, giving `B (x, y) = Γ x Γ y / Γ (x + y)`, and `B (1/2, 1/2) = π`; Artin, *The Gamma Function* (transl. Butler, 1964), eq. (2.13), p. 19, and Theorem 1.9, p. 10, as read for the hint; 2026-10-23)
77. (`k! ≥ 2 · 3^(k-2)` for `k ≥ 2`; `e^z ≤ 1 + z + (z²/2) / (1 - |z|/3)` for `|z| < 3`, the tail of the series of `exp` from `k = 2` against the geometric series in `|z|/3`; Vershynin, *High-Dimensional Probability*, 1st ed. (2018; the author's PDF of 2024-05-20), the hint to Exercise 2.8.5, p. 38; 2026-10-23)
78. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 14.7, Definitions 14.7.9, 14.7.13 and 14.7.15, read in the rendered page 632 on 2026-10-30; CC BY-SA, statements only, no proof text.) `big_o f g` is eventually `|f n| ≤ c |g n|` over section 12's `eventually`, with absolute values on both sides so that it is a preorder with no sign hypothesis; `big_omega`, `big_theta` and `little_o` follow, with closure under multiples, sums, products, maxima and inner composition.
79. (The same, Definition 14.7.1, p. 630, and Lemmas 14.7.7 and 14.7.8, p. 632, the latter read in the rendered page; Balbach, *The Cook-Levin theorem*, Archive of Formal Proofs, release 2026-02-06, section 2.1.4, BSD, statements only.) `little_o_big_o`, `little_o_not_big_o` (for `g` eventually nonzero), `big_o_nat_iff` (the `nat` form with a `nat` constant, through `archimedes` and `INR_le_inv`) and `little_o_iff_cv` (`o` as `f / g → 0` for `g` never zero). Added on 2026-10-30 with (b): `big_o_little_o_trans`, `little_o_big_o_trans` and `little_o_scal` (Lemma 14.7.2, (14.29), p. 630, read in the rendered page).
80. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 14.7, Lemma 14.7.2 (14.30) and Lemma 14.7.3, p. 630, and Corollary 14.7.4, p. 631, read in the rendered pages on 2026-10-30; CC BY-SA, statements only, no proof text.) `power_little_o` (no `0 ≤ a` needed), `ln_little_o_power` and `log_little_o_power` (any base; MCS's `a > 1` is not used), `pow_little_o_exp` and `power_little_o_exp` (real exponent, Corollary 14.7.4), through `exp_ge_pow`.
81. (Balbach, *The Cook-Levin theorem*, Archive of Formal Proofs, release 2026-02-06, section 2.1.4, `big-oh-poly`, `big-oh-poly-offset` and `big-oh-poly-composition`, read in the generated document on 2026-10-30; BSD, statements only.) `poly_bounded`, `poly_bounded_offset` (through `max_below`) and `poly_bounded_compose`, with no monotonicity hypothesis. Split from `GrowthScale` on 2026-10-30 for length.
82. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 22.4.4, Theorem 22.4.2 (the Master Theorem), p. 1015, read in the rendered page on 2026-10-30, whose first paragraph says floors do not change the asymptotic solution; CC BY-SA, statement only.) The recurrence over `nat` with the floor of `Combinatorics/NatDivMod`: `digits` (by fuel, with `digits_fuel_enough`), `digits_div`, `digits_pow_bounds` (`b^(L-1) ≤ n < b^L`), `master_unfold` (`T n = a^L T 0 + Σ_{j<L} a^j g (n / b^j)`), `crit_exp` and `pow_digits_theta` (`a^L = Θ(n^(log_b a))`, constant `exp |ln a|` both ways). The three cases of the theorem are later rows.
83. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 22.4.4, Theorem 22.4.2 (the Master Theorem), case 3, p. 1015, read in the rendered page on 2026-10-30; CC BY-SA, statement only; the book gives no proof.) Over the recurrence of [82]: `master_nonneg` and `master_ge` (`T ≥ 0`, `g (S n) ≤ T (S n)`), `master_case3_upper` (`T ≤ K g` past a threshold, by strong induction, with the values below it bounded by `fold_range Rmax`), `master_case3_pos` (with `g` eventually positive) and `master_case3` (the book's hypotheses, with `g ≥ 0` and `T 0 ≥ 0` added; `ε` is not required to be positive, since the `Ω` bound serves only to make `g` eventually positive).
84. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 22.4.4, Theorem 22.4.2 (the Master Theorem), case 1, p. 1015, read in the rendered page on 2026-10-30; CC BY-SA, statement only; the book gives no proof.) Over the recurrence of [82]: `master_lower` (`a^L T 0 ≤ T n`), `master_digits_upper` (`g n ≤ C r^L` with `0 < r < a` gives `T ≤ K a^L`, by strong induction on `T n ≤ K a^L - D r^L`), `master_case1_digits` (`g = O(r^L)`) and `master_case1` (the book's hypotheses, with `g ≥ 0` and `T 0 > 0` added; `r = exp (ln a - ε ln b)`).
85. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 22.4.4, Theorem 22.4.2 (the Master Theorem), case 2, p. 1015, read in the rendered page on 2026-10-30; CC BY-SA, statement only; the book gives no proof.) Over the recurrence of [82]: `scale_theta` (`n^e (ln n)^k = Θ(a^L L^k)`), `case2_digits_upper`, `pow_succ_step`, `case2_digits_lower`, `master_case2_digits` and `master_case2` (the book's hypotheses for a natural `k`, the book's `k` being real, with `g ≥ 0` and `T 0 ≥ 0` added). The general lemmas it needs went into their own files: `digits_lt_pow`, `digits_lt`, `digits_pow_lt`, `ln_base_pos`, `ln_digits` and `ln_digits_theta` (`ln n = Θ(digits b n)`) into `Complexity/DivideConquer`, and `big_o_pow` into `Complexity/Asymptotic`.
86. (Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, section 22.3, Theorem 22.3.1, p. 1004, and section 22.3.2, p. 1006, read in the rendered pages on 2026-10-30; CC BY-SA, statement only.) restated: over any commutative ring rather than the reals, and with `f (n + d) = Σ_{i<d} c i f (n + i)` for the book's `f(n) = a_1 f(n-1) + ... + a_d f(n-d)` (`c i` is `a_(d-i)`). `linrec_combination` is Theorem 22.3.1; `linrec_unique`, `linrec_sum`, `linrec_charpoly_root_iff`, `linrec_pow_iff` (both directions) and `linrec_sum_roots` are written here. The general lemma `ringhom_sum_range` went into `Algebra/RingHom`. Repeated roots (`n^j r^n`) are not covered.
87. (Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Theorem 1, p. 2, read in the rendered page on 2026-10-30; statement only. The notes take "the unique real number `p` for which `Σ aᵢ bᵢ^p = 1`" and do not prove it exists.) restated: indices `0, ..., k-1`, and `bᵢ^p` as `Rpower (b i) p` (`ab_sum_power` relates it to `power`). Existence by `ivt_value_rev` between the explicit `ab_lo` and `ab_hi`; uniqueness by strict decrease, stated as `contr_ab_exponent`. The general lemma `ln_lt_0` went into `Analysis/Ln`.
88. (Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Lemma 1, p. 3, and the polynomial-growth definition, p. 2, read in the rendered pages on 2026-10-30; statement and proof plan, the proof written fresh.) restated: the growth condition `poly_growth` for one ratio `b`, Lemma 1 for one ratio with the explicit constants `leighton_c3` and `leighton_c4` (`leighton_lemma1`), and the uniform constants over `i < k` (`leighton_lemma1_uniform`). The integral is the Riemann integral of section 5, and its existence on `[b x, x]` is a hypothesis, as the notes assume it. The notes' `c₃` bound has `c₂` where `c₁` is meant; `leighton_c3` uses `c₁`. `leighton_tight` shows both constants are attained at `g = 1`, `p = -1`.
89. (Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Theorem 1, p. 2, the conditions of Equation 1, p. 2, and the proof of Theorem 1, p. 4, read in the rendered pages on 2026-10-30; statement and proof plan, the proof written fresh.) restated: indices `0, ..., k-1`; the base case "`Θ(1)` for `1 ≤ x ≤ x₀`" as `0 < m₀ ≤ T x ≤ M₀`; `x₀ ≥ 1` added (the notes' `x₀ ≥ 1/bᵢ` gives it when `k ≥ 1`); the integrability of `g(u)/u^(p+1)` on each `[1, x]` a hypothesis and `G` any function equal to that integral; `p` any real with `ab_sum k a b p = 1`. The induction over the notes' intervals `I_j` is an induction on `n` for the `x ≤ x₀ + n` (`lower_all`, `upper_all`); `akra_bazzi_bounds` gives `c₅`, `c₆` for every `x ≥ 1`, and `akra_bazzi_theta` the `Θ` along the naturals in `Complexity/Asymptotic`'s notation.
90. (Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Section 3: Equation 2 and its conditions 1-4, p. 5, Lemma 2 and Theorem 2, p. 6, and the proof of Theorem 2, pp. 6-7, read in the rendered pages on 2026-10-30; statement and proof plan, the proof written fresh.) restated: the notes' `φ = 1 / log^(ε/2) x` and conditions 4(a)-(d) on `x₀` become any `φ` with `0 ≤ φ ≤ 1/2` on `[x₁, ∞)` (4(c), 4(d)) and two hypotheses in the form the induction uses, `bᵢ^p x^p (1 + φ x) ≤ y^p (1 + φ y)` and `y^p (1 - φ y) ≤ bᵢ^p x^p (1 - φ x)` for the argument `y = bᵢ x + hᵢ(x)`, since the notes' bound `(1 - 1/(bᵢ log^(1+ε) x))^p` on `(y / (bᵢ x))^p` holds for `p ≥ 0` only; the induction starts at `x₁ ≥ 1` with `T` between positive constants on `[x₁, x₀]`, since the stronger hypotheses fail near `x = 1`; the bound on `hᵢ` becomes `β x ≤ y ≤ β' x` with `0 < β ≤ β' < 1`, `x₁ ≤ β x₀` and `(1 - β') x₀ ≥ 1`; condition 3 is a hypothesis for `x > x₀` (until 2026-10-30, when (c4b2) landed, it was `poly_growth β`, which implies it); indices `0, ..., k-1`; integrability on each `[1, x]` a hypothesis. `leighton_lemma2` proves Lemma 2 for one window; `akra_bazzi_perturbed_bounds` gives `c₅`, `c₆` for every `x ≥ x₁`, and `akra_bazzi_perturbed_theta` the `Θ` along the naturals.
91. (Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Section 3, condition 2 and conditions 4(a)-(d) with footnote 2, p. 5, read in the rendered page on 2026-10-30; statement only, the proof original, since the notes give none.) restated: `log` as `ln`; the bound `\|hᵢ(x)\| ≤ x / log^(1+ε) x` as `Rabs (h i x) ≤ x * Rpower (ln x) (-(1+ε))` for `x ≥ X₀`; the ratios inside `(β, β')` with `0 < β < β' < 1`; conditions 4(a)-(d) replaced by those of note 90 with `φ = ab_phi ε = ln^(-ε/2)`. `ab_phi_conditions` gives the threshold `X` explicitly, from a constant `c` with `φ ≤ c` once `ln x ≥ c^(-2/ε)` (`ab_phi_le`).
92. (Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Section 3: Equation 2 and conditions 1-3, p. 5, and Theorem 2, p. 6, read in the rendered pages on 2026-10-30; statement only, the proof assembled from notes 90 and 91.) restated: `log` as `ln`; condition 1's well-definedness as every argument `bᵢ x + hᵢ(x)` in `[1, x - 1]` for `x > x₀`; condition 2 as `Rabs (h i x) ≤ x * Rpower (ln x) (-(1+ε))` for `x ≥ x₀`; condition 3 for `x > x₀` only; condition 4 dropped, since `ab_phi_conditions` finds the threshold the notes assume; `Θ(1)` on `[1, x₀]` as `0 < m₀ ≤ T x ≤ M₀`; integrability on each `[1, x]` a hypothesis; indices `0, ..., k-1`. `leighton_theorem2` gives `Θ` along the naturals.
