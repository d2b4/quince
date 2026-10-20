# Original: analysis

Rows for the original files (no upstream proof) under `theories/Analysis/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Lines | Note |
| --- | --- | --- |
| `theories/Analysis/Exp.v` | 132 | original (stub: four axioms; the rest derived) |
| `theories/Analysis/Ln.v` | 121 | original (stub: two axioms; the rest derived) |
| `theories/Analysis/Rpower.v` | 53 | original (defined as exp (y * ln x)) |
| `theories/Analysis/Sqrt.v` | 89 | original (defined by cases on trichotomy; `sqrt_exp_ln`, `ln_sqrt`, `sqrt_mult` added 2026-10-18) |
| `theories/Analysis/Sequences.v` | 128 | original (`Un_cv` with the truncated existential, a proposition under Funext; Stdlib `Rseries`, `SeqProp` names) |
| `theories/Analysis/LimitAlgebra.v` | 121 | original (the algebra of limits; Stdlib `SeqProp` names) |
| `theories/Analysis/LimitOrder.v` | 94 | original (limits and order, the squeeze, squares bounded by a null sequence (2026-10-20); Stdlib `SeqProp`, `Rlimit` shapes) |
| `theories/Analysis/Series.v` | 94 | original (`infinite_sum` as `Un_cv` of `sum_f_R0`; Stdlib `Rfunctions`, `PartSum` names) |
| `theories/Analysis/PowLimit.v` | 89 | original (`pow_lt_1_zero` through Bernoulli's inequality and a squeeze; Stdlib `Rfunctions` name) |
| `theories/Analysis/GeometricSeries.v` | 60 | original (the finite and infinite geometric series; Stdlib `Rfunctions`, `PartSum` (`tech3`), `Rseries` names) |
| `theories/Analysis/FunctionLimits.v` | 175 | original (the punctured neighbourhood with a truncated existential; `limit_pt` for Stdlib's `limit1_in` off the point) |
| `theories/Analysis/Continuity.v` | 105 | original [1] |
| `theories/Analysis/Derivatives.v` | 197 | original [2] |
| `theories/Analysis/ChainRule.v` | 116 | original (the chain rule through the Caratheodory slope, by `R_decidable_paths`) |
| `theories/Analysis/CauchyComplete.v` | 82 | original [3] |
| `theories/Analysis/MonotoneConvergence.v` | 83 | original (`growing_cv` under `ExcludedMiddle` as a section hypothesis, the statement implying LPO; sequences growing or shrinking from an index on, 2026-10-20) |
| `theories/Analysis/IntervalCover.v` | 102 | original [4] |
| `theories/Analysis/ExtremeValue.v` | 100 | original (bounds and extreme values on [a, b] under `ExcludedMiddle`) |
| `theories/Analysis/Rolle.v` | 158 | original (`Rolle` under `ExcludedMiddle` through the extreme value theorem) |
| `theories/Analysis/MeanValue.v` | 115 | original (under `ExcludedMiddle`: `MVT` through Rolle and the chord) |
| `theories/Analysis/ExpDerivative.v` | 111 | original [5] |
| `theories/Analysis/LnDerivative.v` | 127 | original [6] |
| `theories/Analysis/UniformContinuity.v` | 148 | original [7] |
| `theories/Analysis/DarbouxSums.v` | 169 | original [8] |
| `theories/Analysis/Integral.v` | 154 | original [9] |
| `theories/Analysis/IntegralContinuous.v` | 138 | original [10] |
| `theories/Analysis/DarbouxAlgebra.v` | 144 | original (monotonicity, scaling and splitting of Darboux sums) |
| `theories/Analysis/DarbouxPlus.v` | 70 | original [11] |
| `theories/Analysis/IntegralLinear.v` | 197 | original (integrability by squeezing; Stdlib `RiemannInt_P10`, `P13`, `P19` statements, proof different) |
| `theories/Analysis/IntegralAdditive.v` | 111 | original (Chasles' relation; Stdlib `RiemannInt_P22`, `P23`, `P24`, `P26` statements, proof different) |
| `theories/Analysis/IntegralDerivative.v` | 121 | original (the derivative of an integral from bounds on its increments) |
| `theories/Analysis/Primitive.v` | 116 | original [12] |
| `theories/Analysis/FTC.v` | 122 | original [13] |
| `theories/Analysis/Improper.v` | 125 | original (improper integrals over a half-line and their algebra) |
| `theories/Analysis/ImproperComparison.v` | 109 | original (under `ExcludedMiddle`, the comparison test as the least upper bound of the integrals over [a, b]) |
| `theories/Analysis/ImproperLine.v` | 119 | original [14] |
| `theories/Analysis/ImproperExp.v` | 109 | original (under `ExcludedMiddle`, the improper integral of the exponential decay by `FTC_Riemann`) |
| `theories/Analysis/IntermediateValue.v` | 136 | original (the intermediate value theorem by the least upper bound of the points where `f ≤ 0`; no `ExcludedMiddle`) |
| `theories/Analysis/MonotoneInverse.v` | 173 | original (the inverse through the intermediate value theorem after clamping, continuous at interior points by a bracket) |
| `theories/Analysis/IntegrationRules.v` | 123 | original [15] |
| `theories/Analysis/TaylorPoly.v` | 132 | original [16] |
| `theories/Analysis/Taylor.v` | 119 | original (under `ExcludedMiddle`: the Lagrange remainder by Rolle on an auxiliary function, for `a < x`) |
| `theories/Analysis/AbsoluteSeries.v` | 189 | original [17] |
| `theories/Analysis/RatioTest.v` | 141 | original (the ratio test, with the limit form at `k = (L + 1) / 2`) |
| `theories/Analysis/Radius.v` | 118 | original (Abel's lemma; the radius by completeness, its inside under `ExcludedMiddle`) |
| `theories/Analysis/CauchyProduct.v` | 159 | original (Mertens' theorem by a split at an index) |
| `theories/Analysis/UniformConvergence.v` | 114 | original (uniform convergence on `[lo, hi]`, continuity of the limit at interior points, the Weierstrass M-test) |
| `theories/Analysis/UniformDerivative.v` | 157 | original [18] |
| `theories/Analysis/PowerSeriesTerms.v` | 133 | original (partial sums of a power series and their derivatives, bounded by the ratio test) |
| `theories/Analysis/PowerSeries.v` | 122 | original (continuity by the M-test and Abel's lemma; the derivative under `ExcludedMiddle`) |
| `theories/Analysis/ExpSeries.v` | 108 | original (the exponential series converges at every radius by the ratio test) |
| `theories/Analysis/ExpBinomial.v` | 101 | original [19] |
| `theories/Analysis/ExpModel.v` | 127 | original [20] |
| `theories/Analysis/LnModel.v` | 139 | original [21] |
| `theories/Analysis/ParamCover.v` | 93 | original (the tube lemma on [a, b] by the supremum argument of `IntervalCover`) |
| `theories/Analysis/ParamContinuity.v` | 182 | original (joint continuity on a rectangle gives uniform continuity there and a continuous parametric integral) |
| `theories/Analysis/ParamDerivative.v` | 126 | original (`slice_quotient`, `integral_quotient`, `param_derivative`: Leibniz's rule) |
| `theories/Analysis/LipschitzIntegrable.v` | 74 | original (uniformly continuous and Lipschitz functions are integrable) |
| `theories/Analysis/Pi.v` | 161 | original (`pi` as twice the integral of `1 / (1 + x^2)` over [0, 1], with bounds) |
| `theories/Analysis/JointContinuity.v` | 130 | original (joint continuity at a point and its algebra) |
| `theories/Analysis/GaussianDerivative.v` | 188 | original; outline from K. Conrad, "The Gaussian integral" (the parametric integral and its derivative) |
| `theories/Analysis/Gaussian.v` | 205 | original; outline from K. Conrad, "The Gaussian integral" (the bounds and limit giving `gaussian_integral`) |
| `theories/Analysis/IntegralPiecewise.v` | 175 | original (functions agreeing on an open interval have the same integral over its closure) |
| `theories/Analysis/ExpPolyDecay.v` | 113 | original (polynomials times exponential decay vanish at infinity) |
| `theories/Analysis/ImproperPiecewise.v` | 172 | original (improper integrals of functions that vanish, are shifted, agree, or have a primitive) |
| `theories/Analysis/ImproperAlgebra.v` | 106 | original (the whole-line counterparts of `Analysis/Improper`'s lemmas) |
| `theories/Analysis/ImproperSubstitution.v` | 150 | original [22] |
| `theories/Analysis/GaussianTail.v` | 85 | original (bounds and vanishing of the Gaussian and its first moment) |
| `theories/Analysis/VectorBounds.v` | 97 | original over section 11's `DotProduct` and `EuclideanNorm` [23] |
| `theories/Analysis/FrechetDerivative.v` | 233 | original over `Analysis/VectorBounds` [24] |
| `theories/Analysis/DirectionalDerivative.v` | 192 | original over `Analysis/FrechetDerivative` and section 5's `Derivatives` [25] |
| `theories/Analysis/VecChainRule.v` | 165 | original over `Analysis/FrechetDerivative` [26] |
| `theories/Analysis/Gradient.v` | 246 | original over `Analysis/FrechetDerivative`, `DirectionalDerivative` and `VecChainRule` [27] |
| `theories/Analysis/PartialIncrement.v` | 247 | original over `Analysis/MeanValue` and `Gradient`, under `ExcludedMiddle` [28] |
| `theories/Analysis/ContinuousPartials.v` | 237 | original over `Analysis/PartialIncrement`, under `ExcludedMiddle` [29] |
| `theories/Analysis/SecondDifference.v` | 142 | original over `Analysis/PartialIncrement`, under `ExcludedMiddle` [30] |
| `theories/Analysis/SecondPartials.v` | 170 | original over `Analysis/SecondDifference` and `ContinuousPartials`, under `ExcludedMiddle` [31] |
| `theories/Analysis/LineDerivative.v` | 96 | original over `Analysis/Gradient` and `DirectionalDerivative` [32] |
| `theories/Analysis/Taylor2.v` | 193 | original over `Analysis/LineDerivative`, `PartialIncrement` and `ContinuousPartials`, under `ExcludedMiddle` [33] |
| `theories/Analysis/SecondOrder.v` | 229 | original over `Analysis/Taylor2`, `SecondPartials` and section 5's `Rolle`, under `ExcludedMiddle` [34] |
| `theories/Analysis/InverseSquares.v` | 71 | original over `Analysis/Series` and `AbsoluteSeries` [35] |
| `theories/Analysis/SquareSums.v` | 135 | original over `Hierarchy/RangeSum` [36] |
| `theories/Analysis/Cesaro.v` | 100 | original over `Analysis/Sequences` and `SquareSums` [37] |
| `theories/Analysis/GeometricIndices.v` | 221 | original over `Analysis/SquareSums` [38] |
| `theories/Analysis/GeometricInterpolation.v` | 158 | original over `Analysis/GeometricIndices` [39] |
| `theories/Analysis/FiniteMax.v` | 145 | original over `Combinatorics/FiniteSum` [40] |
| `theories/Analysis/FiniteArgmax.v` | 144 | original over the kernel's `Finite` and `merely_rec_hset` [41] |
| `theories/Analysis/AbelSummation.v` | 128 | original [42] |
| `theories/Analysis/HoeffdingBound.v` | 234 | original [43] |
| `theories/Analysis/PolyFun.v` | 101 | original [44] |
| `theories/Analysis/RobbinsSiegmundPath.v` | 120 | original over `Analysis/MonotoneConvergence` and `LimitOrder` [45] |
| `theories/Analysis/LimitFiniteSum.v` | 115 | original over `Analysis/FunctionLimits`, `Derivatives` and `LimitAlgebra` [46] |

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
44. (polynomial functions `R -> R` as the class generated by the constants and the identity under sums and products; closure under negation, scaling, powers, finite sums and composition; continuity)
45. (an increasing bounded sequence converges; for non-negative `v`, `z`, `c` with `Σ c` bounded, `Σ_{k<t} c k - v t - Σ_{k<t} z k` convergent gives `v` convergent and `Σ z` finite; a non-negative convergent `y` with bounded `Σ a y` for `Σ a` divergent tends to 0; Robbins and Siegmund (1971) for the argument)
46. (limits and derivatives of sums over a list, over `Fin n` and over a finite type, any instance of `(R, +, 0)`; a squeeze to zero; 2026-10-20; the limit of a sum over a list of converging sequences, 2026-10-20; nothing copied)
