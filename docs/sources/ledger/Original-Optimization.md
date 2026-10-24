# Original: optimisation and Markov decision processes

Rows for the original files (no upstream proof) under `theories/Optimization/`, `theories/MDP/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Optimization/Jensen.v` | original over `Analysis/ConvexFunction` [3] |
| `theories/Optimization/SecondDerivative.v` | original over section 5's `ConvexTangent` and `MeanValue` [5] |
| `theories/Optimization/ConvexVec.v` | original over `Analysis/ConvexTangent` and `LineDerivative` [6] |
| `theories/Optimization/LeastSquaresConvex.v` | original over section 11's `LeastSquares`, `Optimization/ConvexVec`, `Analysis/Gradient` and `VecChainRule` [7] |
| `theories/Optimization/Smooth.v` | original over `Optimization/ConvexVec` and section 5's `LineDerivative`, `FTC` [8] |
| `theories/Optimization/GradientDescent.v` | original over `Optimization/Smooth` and `ConvexVec` [9] |
| `theories/Optimization/GradientDescentLinear.v` | original over `Optimization/GradientDescent` [10] |
| `theories/Optimization/StochasticStep.v` | original over `Optimization/GradientDescentLinear` [11] |
| `theories/Optimization/StochasticGradient.v` | original over `Optimization/StochasticStep` and `Probability/LebesgueExpectation` [12] |
| `theories/Optimization/StochasticUnbiased.v` | original over `Optimization/StochasticGradient`, `Probability/Filtration` and `Measure/CondExpRealFactor` [13] |
| `theories/Optimization/StochasticSets.v` | original over `Optimization/StochasticUnbiased`, `StochasticStep` and `Probability/FiniteLebesgue` [14] |
| `theories/Optimization/StochasticAlmostSure.v` | original over `Optimization/StochasticSets` and `Probability/RobbinsSiegmund` [15] |
| `theories/MDP/PmfSelect.v` | original over `MDP/PmfExpectation` and `Measure/IndicatorReal` [16] |
| `theories/MDP/TemporalDifference.v` | original over `MDP/QLearnConverge` and `BellmanPolicy` [17] |
| `theories/MDP/StationaryNorm.v` | original over `MDP/PmfVariance` [18] |
| `theories/MDP/ChainMixing.v` | original over `MDP/StationaryNorm` [19] |
| `theories/MDP/LinearTDMean.v` | original over `MDP/StationaryNorm` [20] |
| `theories/MDP/FiniteSelect.v` | original over `MDP/PmfSelect` and `LinearTDMean` [21] |
| `theories/MDP/LinearTDSample.v` | original over `MDP/LinearTDMean` and `FiniteSelect` [22] |
| `theories/MDP/LinearTDIterates.v` | original over `MDP/LinearTDSample` and `Measure/MeasurableSelect` [23] |
| `theories/MDP/LinearTDNoise.v` | original over `MDP/LinearTDIterates` and `Measure/CondExpRealFactor` [24] |
| `theories/MDP/LinearTDConverge.v` | original over `MDP/LinearTDNoise` and `Probability/RobbinsSiegmund` [25] |
| `theories/MDP/ChainProcess.v` | original over `MDP/ChainMixing` and `Probability/FiniteLebesgue` [26] |
| `theories/MDP/ChainCondExp.v` | original over `MDP/ChainProcess` and `Measure/CondExpSets` [27] |
| `theories/MDP/ChainPoissonBounds.v` | original over `MDP/ChainMixing` and `Analysis/GeometricSeries` [28] |
| `theories/MDP/ChainPoisson.v` | original over `MDP/ChainPoissonBounds` and `PmfSeries` [29] |
| `theories/MDP/ChainPoissonFinite.v` | original over `MDP/ChainPoisson` [30] |
| `theories/MDP/LinearTDPoisson.v` | original over `MDP/ChainPoissonFinite` and `LinearTDMean` [31] |
| `theories/MDP/LinearTDChainStep.v` | original over `MDP/LinearTDPoisson` and `LinearTDSample` [32] |
| `theories/MDP/LinearTDChainBound.v` | original over `MDP/LinearTDChainStep` and `Analysis/VectorBounds` [33] |
| `theories/MDP/ChainStepNoise.v` | original over `MDP/ChainProcess` and `FiniteSelect` [34] |
| `theories/MDP/LinearTDChainIterates.v` | original over `MDP/LinearTDIterates` and `LinearTDChainBound` [35] |
| `theories/MDP/LinearTDChainNoise.v` | original over `MDP/ChainStepNoise`, `LinearTDChainIterates` and `Measure/CondExpRealFactor` [36] |
| `theories/MDP/LinearTDChainSets.v` | original over `MDP/LinearTDChainNoise`, `LinearTDChainStep` and `LinearTDSample` [37] |
| `theories/MDP/LinearTDChainShift.v` | original over `MDP/LinearTDChainSets` and `LinearTDChainBound` [38] |
| `theories/MDP/LinearTDChainConverge.v` | original over `MDP/LinearTDChainShift` and `Probability/RobbinsSiegmund` [39] |
| `theories/MDP/BellmanResidual.v` | original over `MDP/Mdp` and `BellmanPolicy` [40] |
| `theories/MDP/PerformanceDifference.v` | original over `MDP/BellmanResidual` and `QValues` [41] |
| `theories/MDP/EmpiricalPmf.v` | original over `MDP/Pmf` and `PmfExpectation` [42] |
| `theories/MDP/SampleComplexity.v` | original over `MDP/PerformanceDifference`, `Probability/Hoeffding` and `FiniteUnion` [43] |
| `theories/MDP/StochasticPolicy.v` | original over `MDP/Mdp`, `BellmanPolicy` and `BellmanOptimal` [44] |
| `theories/MDP/PolicyGradient.v` | original over `MDP/StochasticPolicy`, `BellmanResidual` and `PerformanceDifference` [45] |
| `theories/MDP/SoftmaxPolicy.v` | original over `MDP/PolicyGradient` and `Analysis/ExpDerivative`, `LnDerivative` [46] |
| `theories/MDP/SoftmaxPartial.v` | original over `MDP/SoftmaxPolicy` and `BellmanResidual` [47] |
| `theories/MDP/SoftmaxDomination.v` | original over `MDP/SoftmaxPartial` and `BellmanResidual` [48] |
| `theories/MDP/BanditSoftmax.v` | original over `MDP/SoftmaxPolicy` [49] |
| `theories/MDP/BanditSmooth.v` | original over `MDP/BanditSoftmax` and `Optimization/SecondDerivative`, `Analysis/ConvexTangent` [50] |
| `theories/MDP/BanditAscent.v` | original over `MDP/BanditSmooth` [51] |
| `theories/MDP/BanditRanked.v` | original over `MDP/BanditAscent` [52] |
| `theories/MDP/BanditLipschitz.v` | original over `MDP/BanditSmooth` and `Analysis/FTC` [53] |
| `theories/MDP/SoftmaxDirection.v` | original over `MDP/BanditLipschitz` and `SoftmaxPolicy` [54] |
| `theories/MDP/SoftmaxSmooth.v` | original over `MDP/SoftmaxDirection`, `PolicyGradient` and `BellmanResidual` [55] |
| `theories/MDP/SoftmaxGradient.v` | original over `MDP/SoftmaxDirection` and `SoftmaxPolicy` [56] |
| `theories/MDP/SoftmaxStep.v` | original over `MDP/SoftmaxGradient` and `SoftmaxSmooth` [57] |
| `theories/MDP/SoftmaxGap.v` | original over `MDP/SoftmaxGradient` and `BellmanOptimal` [58] |
| `theories/MDP/SoftmaxLojasiewicz.v` | original over `MDP/SoftmaxGap` and `SoftmaxDomination` [59] |
| `theories/MDP/SoftmaxRate.v` | original over `MDP/SoftmaxStep`, `SoftmaxLojasiewicz` and `BanditAscent` [60] |
| `theories/MDP/BanditLists.v` | original over `MDP/BanditSoftmax` and `Combinatorics/ListSumMap` [61] |
| `theories/MDP/BanditMonotone.v` | original over `MDP/BanditAscent` [62] |
| `theories/MDP/BanditPotential.v` | original over `MDP/BanditMonotone` and `BanditLists` [63] |
| `theories/MDP/BanditTrail.v` | original over `MDP/BanditPotential` [64] |
| `theories/MDP/BanditStall.v` | original over `MDP/BanditTrail` [65] |
| `theories/MDP/BanditEventually.v` | original over `MDP/BanditStall` [66] |
| `theories/MDP/BanditShare.v` | original over `MDP/BanditEventually` [67] |
| `theories/MDP/BanditLower.v` | original over `MDP/BanditShare` and `BanditAscent` [68] |
| `theories/MDP/SoftmaxImprove.v` | original over `MDP/SoftmaxStep`, `SoftmaxDirection` and `BanditLipschitz` [69] |
| `theories/MDP/SoftmaxLimits.v` | original over `MDP/SoftmaxImprove` and `SoftmaxRate` [70] |
| `theories/MDP/SoftmaxVanish.v` | original over `MDP/SoftmaxLimits`, `SoftmaxStep` and `Analysis/LimitFiniteSum`, `LimitOrder` [71] |
| `theories/MDP/SoftmaxScores.v` | original over `MDP/SoftmaxVanish` and `SoftmaxLimits` [72] |
| `theories/MDP/SoftmaxUnbounded.v` | original over `MDP/SoftmaxScores`, `SoftmaxVanish` and `BanditLists` [73] |
| `theories/MDP/SoftmaxTrail.v` | original over `MDP/SoftmaxUnbounded` and `SoftmaxScores` [74] |
| `theories/MDP/SoftmaxDiverge.v` | original over `MDP/SoftmaxTrail` and `SoftmaxUnbounded` [75] |
| `theories/MDP/SoftmaxOrder.v` | original over `MDP/SoftmaxTrail` and `SoftmaxLimits` [76] |
| `theories/MDP/SoftmaxLead.v` | original over `MDP/SoftmaxOrder` and `SoftmaxUnbounded` [77] |
| `theories/MDP/SoftmaxRestTerms.v` | original over `MDP/SoftmaxLead` and `SoftmaxDiverge` [78] |
| `theories/MDP/SoftmaxNoGain.v` | original over `MDP/SoftmaxRestTerms` and `SoftmaxLead` [79] |
| `theories/MDP/SoftmaxOptimal.v` | original over `MDP/SoftmaxNoGain` and `SoftmaxGap` [80] |
| `theories/MDP/SoftmaxRuleWeight.v` | original over `MDP/SoftmaxOptimal`, `SoftmaxVanish` and `SoftmaxRate` [81] |
| `theories/MDP/DiscountedTelescope.v` | original over `MDP/BellmanResidual` [87] |
| `theories/MDP/TotalVariance.v` | original over `MDP/DiscountedTelescope` and `PmfVariance` [87] |
| `theories/MDP/ReturnLaw.v` | original over `MDP/PmfVariance` and `Mdp` [88] |
| `theories/MDP/ReturnVariance.v` | original over `MDP/ReturnLaw` and `TotalVariance` [88] |
| `theories/Optimization/LinearCone.v` | original over section 11's `DotProduct` [82] |
| `theories/Optimization/ListBounds.v` | original [83] |
| `theories/Optimization/FourierMotzkinStep.v` | original over `Optimization/LinearCone` and `ListBounds` [84] |
| `theories/Optimization/FourierMotzkinExtend.v` | original over `Optimization/FourierMotzkinStep` [84] |
| `theories/Optimization/Farkas.v` | original over `Optimization/FourierMotzkinExtend` and section 9's `MatrixTranspose` [85] |
| `theories/Optimization/LPStacked.v` | original over `Optimization/LinearCone` and section 11's `BlockVector` [86] |
| `theories/Optimization/LPDuality.v` | original over `Optimization/Farkas` and `LPStacked` [86] |

Notes:

1. (moved with its file to `Original-Analysis.md` on 2026-10-21)
2. (moved with its file to `Original-Analysis.md` on 2026-10-21)
3. (Jensen's inequality for finite convex combinations, by induction splitting off the last weight; the square and absolute-value corollaries; Boyd and Vandenberghe, section 3.1.8)
4. (moved with its file to `Original-Analysis.md` on 2026-10-21)
5. (convex subsets contain the points between their points; `IsMonotoneOn`; a monotone derivative supports, so a non-negative second derivative gives convexity, under `ExcludedMiddle`; the converse at points with a right neighbourhood in the subset; on the whole line the two agree; `exp` convex again, `Analysis/Young`'s `convex_exp` by tangent lines since 2026-10-21; Boyd and Vandenberghe, section 3.1.4)
6. (convex functions on `fvec n`, with `Algebra/Convex`'s `IsConvex R` for sets since 2026-10-20; supported by a gradient field implies convex; a convex function with gradients supported by them, through its restriction to a segment and the one-variable tangent theorem; minimum at a stationary point; Boyd and Vandenberghe, sections 2.1.4, 3.1.1, 3.1.3, 4.2.3)
7. (`‖A x - b‖²` supported by `2 Aᵀ (A x - b)`, so convex, with that gradient by the chain rule; a zero of `Aᵀ (A x - b)` a minimiser, since 2026-10-20 by section 11's normal equations; Boyd and Vandenberghe, sections 3.1.3, 4.2.3)
8. (`IsLipschitzVec` and `IsSmoothVec` on squared norms; Young's inequality for the dot product, so `⟨u, d⟩ ≤ k |d|²` from `|u|² ≤ k² |d|²` without Cauchy-Schwarz; the descent lemma, by a non-positive derivative along the segment; under `ExcludedMiddle`; Garrigos and Gower, arXiv 2301.11235, Lemma 2.25, and Nesterov (2018), Lemma 1.2.3, for the statements)
9. (the step `x - (1/L) g x` and its iterates; sufficient decrease by `|g x|² / 2L`; for `f` supported by its gradient, or convex, `f x_{t+1} - f xs ≤ L |x_0 - xs|² / 2 (t + 1)` by induction on a potential; under `ExcludedMiddle`; Garrigos and Gower, Theorem 3.4, and Nesterov, Theorem 2.1.14, for the statements)
10. (`IsStronglyConvexVec` and `IsPLVec` in gradient form; strong convexity gives the PL inequality at every value, by Young's inequality; under PL the values contract by `1 - μ/L` per step; for a strongly convex function the squared distance to a minimiser contracts by `1 - μ/L`; under `ExcludedMiddle`; Garrigos and Gower, arXiv 2301.11235, Lemma 2.18 and Theorems 3.6 and 3.9, and Karimi, Nutini and Schmidt (2016), Theorem 1, for the statements)
11. (the recursions `d (t+1) ≤ d t - c a t + e` and `d (t+1) ≤ q d t + e` on real sequences, summed and solved; the squared distance after the step `x - γ (u + v)` expanded; `|g x|² ≤ 2L (f x - f xs)` at a minimiser of a smooth function; the bounds inside the expectation for smooth convex and strongly convex functions; under `ExcludedMiddle`; Garrigos and Gower, arXiv 2301.11235, for the statements)
12. (random iterates `X (t+1) = X t - γ G t` on a probability space; the noise `G t - g (X t)` unbiased as orthogonal in expectation to the iterate and its gradient, its variance bounded by `σ²`; the expected squared distance after one step; `γ Σ_{t < T} (E f (X t) - f xs) ≤ E |X 0 - xs|² + T γ² σ²` for smooth convex `f` and `γ ≤ 1/2L`; `E |X t - xs|² ≤ (1 - γμ)^t E |X 0 - xs|² + γ σ² / μ` for smooth strongly convex `f` and `γ ≤ 1/L`; under `ExcludedMiddle` and Univalence; Garrigos and Gower, arXiv 2301.11235, the rates of SGD for smooth convex and strongly convex functions in their bounded-variance form, for the statements)
13. (`IsConditionallyUnbiased`: the iterate and its gradient `F t`-measurable, each coordinate of `G t` with the integral of that of `g (X t)` over the sets of `F t`; the noise orthogonal in expectation to every `F t`-measurable map with integrable squared norm, so `IsUnbiasedSGD` under the second moments of the rates; `|a b| ≤ a² + b²` for the integrability of coordinates; Garrigos and Gower, arXiv 2301.11235, for the statements)
14. (step sizes `γ t`; the squared distance known at time `t`; the noise orthogonal on every set of `F t` to `F t`-measurable maps; the squared distance after the step on the sets of `F t`, with conditional second moment of the noise at most `σ²`, below `|X t - xs|² - Z t + γ t² σ²` for smooth convex and strongly convex `f`; Garrigos and Gower, arXiv 2301.11235, for the statements)
15. (for `L`-smooth convex `f` with `Σ γ²` finite, `|X t - xs|²` converging and `Σ γ t (f (X t) - f xs)` finite almost surely; for strongly convex `f` with `Σ γ` divergent, `|X t - xs|² → 0` almost surely; Garrigos and Gower, arXiv 2301.11235, for the statements)
16. (point indicators on a type with decidable equality; a function of a point of `X ≃ Fin m` a sum of point indicators, and its expectation under a distribution the sum weighted by point probabilities; the indicator of a level set the point indicator; an expectation of measurable maps measurable)
17. (tabular TD(0) policy evaluation: its iterates are the Q-learning iterates of the MDP whose one action at each state is the rule's, the rule's long-term value a fixed point of that MDP's Bellman operator on Q-functions, so the iterates converge to it almost surely, merely; statement from Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*)
18. (stationary mass functions of a chain; the chain's action and the stationary-weighted square norm; Jensen row by row from the non-negative variance; the chain non-expansive, `E_d (u · P u) ≤ ‖u‖²_d`; statements from Tsitsiklis and Van Roy (1997), lemma 1)
19. (the action of `n` steps of a chain, affine and keeping bounds and stationary expectations; Doeblin's condition `δ E_ν f ≤ Pᵐ f`, under which `Pᵐ` shrinks ranges by `1 - δ`; geometric mixing `|(Pᵏᵐ⁺ʳ f)(s) - E_d f| ≤ (1 - δ)ᵏ (b - a)` and, for `0 < δ`, uniqueness of stationary expectations; 2026-10-20; following Levin, Peres and Wilmer, theorem 4.9, and Meyn and Tweedie, chapter 16, nothing copied)
20. (features, the expected update of linear TD, the projected Bellman equation; the update strongly monotone, and the TD fixed point unique for features with `c ‖u‖² ≤ ‖Φu‖²_d`; statements from Tsitsiklis and Van Roy (1997), lemma 3 and theorem 1)
21. (a function of a point of a finite type as the sum of its values weighted by point indicators, its expectation weighted by the masses; `0 ≤ |u|²`, `|u · v| ≤ |u|² + |v|²`, the squared norm after a step; linearity in the second argument, `|u + v|² ≤ 3 |u|² + 3 |v|²` and `|A v|² ≤ ‖A‖² |v|²`, added 2026-10-20)
22. (the law of a transition, `s` from `d` then `s'` from `t s`; the temporal-difference error and the sampled update `G = δ φ(s)`, whose mean is the expected update; the drift `(θ - θs) · g θ ≤ -(1 - γ) c |θ - θs|²` at a TD fixed point; `|G|² ≤ K₀ + K₁ |θ - θs|²` by Cauchy-Schwarz, with constants from finite sums over the states; statements from Tsitsiklis and Van Roy (1997))
23. (the iterates of linear TD from sampled transitions with deterministic step sizes; known at time `k` when each event `(sₖ, s'ₖ) = (x, y)` is known at time `k + 1`; the squared distance to any `θs` after a step, and below a deterministic bound, so integrable; Tsitsiklis and Van Roy (1997) for the update)
24. (the noise of linear TD, a sum over transitions of `1{(sₖ, s'ₖ) = (x, y)} - P((sₖ, s'ₖ) = (x, y))` times a factor known at time `k`; bounded and integrable; of integral zero over every set of `Fₖ` when each event is independent of `Fₖ`; Williams, section 9.7, for taking out what is known)
25. (each event `(sₖ, s'ₖ) = (x, y)` of probability `d(x) t(x)(y)`; `E (Vₖ₊₁ | Fₖ) ≤ (1 - αₖ (1 - γ) c) Vₖ + αₖ² K₀` on the sets of `Fₖ` for `αₖ K₁ ≤ (1 - γ) c`; `|θₖ - θs|² → 0` almost surely for `Σ αₖ²` bounded and `Σ αₖ` divergent; Tsitsiklis and Van Roy (1997) for the statement, Robbins and Siegmund (1971) for the method)
26. (states `sₖ` of a finite type adapted to a filtration, the Markov property in set form `P(U ∩ {sₖ = x} ∩ {sₖ₊₁ = y}) = P(U ∩ {sₖ = x}) t(x)(y)` for `U` in `Fₖ`; its summed and `n`-step forms `Σ_y f(y) P(U ∩ {sₙ₊ₖ = y}) = Σ_x (Pⁿ f)(x) P(U ∩ {sₖ = x})`, and the law of `sₙ₊ₖ`; 2026-10-20; following Levin, Peres and Wilmer, section 1.1, nothing copied)
27. (a function of the state in `L²`; `E[f(sₙ₊ₖ) | Fₖ] = (Pⁿ f)(sₖ)` and `P(sₖ₊₁ = y | Fₖ) = t(sₖ)(y)`; 2026-10-20; following Williams, *Probability with Martingales*, chapter 9, nothing copied)
28. (partial sums `Σ_{n<N} (Pⁿ g)(s)`; for a stationary `d`, `a ≤ g ≤ b` and `E_d g = 0` under Doeblin's condition, `Σ_{n<N} |(Pⁿ g)(s)| ≤ m (b - a) / δ` by blocks of `m` terms against the geometric series, every tail after `k m` terms at most `(1 - δ)ᵏ m (b - a) / δ`, and the partial sums Cauchy; no `ExcludedMiddle`; 2026-10-20; following Benveniste, Métivier and Priouret, *Adaptive Algorithms and Stochastic Approximations*, part II, chapter 2, nothing copied)
29. (the solution `h = Σₙ Pⁿ g` of the Poisson equation by completeness, within `(1 - δ)ᵏ m (b - a) / δ` of the `k m`-th partial sum and bounded by `m (b - a) / δ`; `h - P h = g` and `E_d h = 0`; a bounded `P`-harmonic function constant, so bounded solutions differ by a constant and `h` the only one with mean zero; no `ExcludedMiddle`; 2026-10-20; following Benveniste, Métivier and Priouret, part II, chapter 2, nothing copied)
30. (on a finite chain under Doeblin's condition, `poisson_centred g` solves `h - P h = g - E_d g` with mean zero, bounded by `m (2 centred_bound g) / δ`, and is the only solution with mean zero; no `ExcludedMiddle`; 2026-10-20; following Benveniste, Métivier and Priouret, part II, chapter 2, nothing copied)
31. (the TD update given the state, `td_cond θ x`, affine in `θ` with coefficients `td_coef_c` and `td_coef_A`, and `td_mean` the same at their stationary means; `td_poisson θ x = ĉ x + Â x θ` solves `Ĝ - P Ĝ = td_cond θ - td_mean θ` with mean zero, changes by `Â (θ - θ')`, and has bounded coefficients; no `ExcludedMiddle`; 2026-10-20; following Tsitsiklis and Van Roy (1997), section VI, and Benveniste, Métivier and Priouret, part II, chapter 2, nothing copied)
32. (one step `θ' = θ + α d(θ, (x, y))` of linear TD at a transition; the perturbation `H(θ, x) = (θ - θs)ᵀ Ĝ(θ, x)`; the noise terms `td_M1`, the update less its mean given the state, and `td_M2`, `H(θ, y)` less its mean given the state, both of mean zero over `y ~ t(x)`; the identity `|θ' - θs|² + 2α' H(θ', y) = |θ - θs|² + 2α H(θ, x) + 2α (M₁ + M₂) + 2α (θ - θs)ᵀ td_mean θ + α² |d|² + 2 (α' H(θ', y) - α H(θ, y))`; 2026-10-20; following Tsitsiklis and Van Roy (1997), section VI, and Benveniste, Métivier and Priouret, part II, chapter 2, nothing copied)
33. (`Ĝ(θ, x) = Ĝ(θs, x) + Â(x) (θ - θs)`; `|Ĝ(θ, x)|² ≤ 3 KG + 3 KA V` and `|H(θ, x)| ≤ KH (1 + V)` with `V = |θ - θs|²`; after a step with `0 ≤ α ≤ 1`, `|H(θ', y) - H(θ, y)| ≤ α KR (1 + V)`; the remainder `|α' H(θ', y) - α H(θ, y)| ≤ (α' α KR + (α - α') KH) (1 + V)` for `0 ≤ α' ≤ α ≤ 1`; 2026-10-20; following the same, nothing copied)
34. (the centred step indicator `1{sₖ = x} (1{sₖ₊₁ = y} - t(x)(y))` of a chain, bounded by 1 and of integral zero over the sets of `Fₖ` by the Markov property; its product with a bounded factor known at time `k` integrable; `f(a, b) - (P f(a, ·))(a)` as a sum of these indicators over the transitions; 2026-10-20; following Levin, Peres and Wilmer, section 1.1, nothing copied)
35. (the iterates of linear TD driven by the transitions `(sₖ, sₖ₊₁)` of a chain, `θₖ` known at time `k`; `H(θ, x)` measurable in `θ`, `H(θₖ, sₖ)` integrable; `KH` and `KR` non-negative; 2026-10-20; following Tsitsiklis and Van Roy (1997), section VI, nothing copied)
36. (the noise `M₁ + M₂` at the sampled transition is `Σ_{x,y}` of centred step indicators times `q(θₖ, x, y) = (θₖ - θs)ᵀ d(θₖ, (x, y)) + H(θₖ, y)`; integrable, of integral zero over every set of `Fₖ`; 2026-10-20; following the same and Williams, section 9.7, nothing copied)
37. (with `Wₖ = |θₖ - θs|² + 2αₖ H(θₖ, sₖ)` and `0 ≤ αₖ₊₁ ≤ αₖ ≤ 1`, pointwise `Wₖ₊₁ ≤ Wₖ - 2αₖ (1 - γ) c Vₖ + βₖ (1 + Vₖ) + 2αₖ Nₖ`, and on every set of `Fₖ` `∫ Wₖ₊₁ ≤ ∫ (Wₖ - 2αₖ (1 - γ) c Vₖ + βₖ (1 + Vₖ))`; `Σ βₖ ≤ (K₀ + K₁ + 2 KR) S2 + 2 KH α₀` when `Σ αₖ² ≤ S2`; 2026-10-20; following Tsitsiklis and Van Roy (1997), section VI, and Benveniste, Métivier and Priouret, part II, chapter 2, nothing copied)
38. (`Uₖ = Wₖ + 2 KH αₖ` between `Vₖ / 2` and `2 Vₖ + 4 KH αₖ` for `4 KH αₖ ≤ 1`; on every set of `Fₖ` `∫ Uₖ₊₁ ≤ ∫ (Uₖ - αₖ (1 - γ) c Vₖ + βₖ)` for `βₖ ≤ αₖ (1 - γ) c`; 2026-10-20; following Tsitsiklis and Van Roy (1997), section VI, nothing copied)
39. (`|θₖ - θs|² → 0` almost surely along the chain for `Σ αₖ²` bounded and `Σ αₖ` divergent; 2026-10-20; following Tsitsiklis and Van Roy (1997), theorem 1, nothing copied)
40. (`Σ γⁿ E_{Pⁿ(s)} f` along a rule, and `(1 - γ)` times it as the occupancy expectation; `V(s) - W(s)` the discounted sum of the residual `T W - W`; 2026-10-20; following Kakade and Langford (2002), section 6, and Agarwal, Jiang, Kakade and Sun, chapter 1, nothing copied)
41. (the performance difference lemma and the simulation lemma with the bound `ε ρ / (1 - γ)²`, the reward depending on the next state; 2026-10-20; following Kakade and Langford (2002), lemma 6.1, and Agarwal, Jiang, Kakade and Sun, chapters 1 and 2, nothing copied)
42. (the empirical mass function of `n + 1` samples, its expectation the sample mean; 2026-10-20; nothing copied)
43. (the plug-in model of a generative model for one decision rule: a bad event of probability at most `|X| · 2 exp(-N τ² / (2 B²))`, off which the plug-in value is `τ / (1 - γ)`-accurate; 2026-10-20; following Agarwal, Jiang, Kakade and Sun, chapter 2, nothing copied)
44. (policies as weights on a listed support of actions, a mass function on them; the policy's one-action MDP paid its expected reward; `V(x) = Σ_a π(a | x) Q(x, a)`; 2026-10-20; following Sutton, McAllester, Singh and Mansour (2000), nothing copied)
45. (for weights differentiable in `u`, `d/du V_u(s) = Σ γⁿ E_{Pⁿ_u(s)} Σ_a π'(a | x) Q_u(x, a)`, by BellmanResidual's identity and the simulation lemma for continuity; 2026-10-20; following Sutton, McAllester, Singh and Mansour (2000), theorem 1, nothing copied)
46. (softmax weights on a nonempty support, their derivative along `θ + v d` through `1 / Z = exp (- ln Z)`, and the policy gradient in advantage form; 2026-10-20; following Agarwal, Kakade, Lee and Mahajan (2021) and Mei et al. (2020), nothing copied)
47. (the derivative of `V_θ(μ)` in the single score `θ(x, σ x)` by the softmax policy gradient, factored as the weight of `σ x`, the advantage and the discounted visits to `x` from `μ`; a listed term at most the sum; a discounted expectation at least its start; 2026-10-20; following Mei, Xiao, Szepesvári and Schuurmans (2020), lemma 8; nothing copied)
48. (gradient domination, the non-uniform Łojasiewicz inequality in ℓ1 form: `V^σ(μ) - V_θ(μ) ≤ Σ_x |g_x| / ((1 - γ) μ(x) π_θ(σ x | x))` for any deterministic `σ` on listed actions and `μ > 0`, and its uniform corollary; 2026-10-20; following Mei et al. (2020), lemma 8, and Agarwal, Kakade, Lee and Mahajan (2021), lemma 4.1; nothing copied)
49. (the softmax bandit as `SoftmaxPolicy` with one state, `Unit`, and discount 0; means and covariances against the weights; the expected reward's first and second derivatives along `θ + v d`, `Cov(d, r)` and `E((d - E d)² (r - V))`; 2026-10-20; following Mei, Xiao, Szepesvári and Schuurmans, arXiv 2005.06392v3, section 3.2.1, equation (10))
50. (restated: the ascent half of Mei et al.'s lemma 2 only, with the constant 1 for their 5/2, from the second derivative at least `- Σ d²` for rewards in `[0, 1]` and the tangent of a convex function, under `ExcludedMiddle` and `Funext`; their proof bounds the Hessian's spectral norm; 2026-10-20)
51. (update 1, its one-step ascent `c Σ g²` with `c = η (1 - η/2)` for `0 ≤ η ≤ 2`, the non-uniform Łojasiewicz inequality squared and without a unique optimal arm, a rate for `δ_{s+1} ≤ δ_s - a δ_s²`, and the pseudo-rate of lemma 4 (first bound) for a lower bound `m` on `π_s(a⋆)`; 2026-10-20; Mei et al., update 1 and lemmas 3 and 4)
52. (restated: theorem 3 for start scores ranking an optimal arm first, uniform scores included, by an invariant in place of their proposition 2, for any `0 ≤ η ≤ 2` as `δ_T (K² + c T) ≤ K²`, and at `η = 2/5` as `δ_T (T + 1) ≤ 5 K²`; the sum bound of theorem 3 not proved; 2026-10-20)
53. (first-order bounds for the softmax bandit: means of functions bounded by `M`, covariances at most `2 m M`, the mean Lipschitz in the scores with constant `2 m M` by the increment bounds of the fundamental theorem, and the ascent inequality for rewards in `[0, ρ]`; 2026-10-20; following Mei, Xiao, Szepesvári and Schuurmans, arXiv 2005.06392v3, section 3.2.1; nothing copied)
54. (values and Q-values of policies on listed actions in `[0, 1/(1 - γ)]` for rewards in `[0, 1]`; the integrand `Gd` of the derivative of the softmax value along a direction, `|Gd| ≤ m/(1 - γ)`, and the per-state ascent `Σ_a (π_{θ+u} - π_θ) Q_θ ≥ Gd - B/(2(1 - γ))`; 2026-10-20; Mei et al., lemma 7, page 6; nothing copied)
55. (restated: the ascent half of lemma 7 along any direction, `V_{θ+u}(s) ≥ V_θ(s) + D_θ(s)(Gd) - 2 B / (1 - γ)³` for `|u| ≤ m`, `Σ_a u² ≤ B` and `m² ≤ B`, by the value difference, the per-state ascent and the simulation identity, with no second derivative; 2026-10-20; Mei et al., lemma 7, page 6)
56. (the gradient `g(x, a) = N(x) π_θ(a | x) A_θ(x, a)` with discounted visits `N` from `μ`, and its pairing with a direction as the derivative of the objective; 2026-10-20; Mei et al., lemma 1, page 6; nothing copied)
57. (one step `θ + η g` gaining `η G - 2 η² G / (1 - γ)³`, so `η G / 2` at `η = (1 - γ)³ / 4`; 2026-10-20; Mei et al., algorithm 1 and theorem 4's step size `(1 - γ)³ / 8`, page 6; nothing copied)
58. (an optimal deterministic rule `σ`, one no listed action improves on, bounds every softmax value, as any function no listed action improves on bounds every policy on the listed actions (2026-10-20); the gap `δ(θ) = Σ_s μ(s) (V^σ(s) - V_θ(s))` in `[0, 1/(1 - γ)]`; 2026-10-20; Mei et al., lemma 8 and theorem 4, page 6; nothing copied)
59. (restated: lemma 8 in the gradient's coordinates, weighted by `1 / μ(x)`, as `δ(θ) ≤ Σ_x |g(x, σ x)| / ((1 - γ) m c)` for `μ ≥ m` and `π_θ(σ x | x) ≥ c`, and squared, `δ² ≤ n G / ((1 - γ) m c)²`; 2026-10-20)
60. (restated: theorem 4's `O(1/t)` rate as `δ_T (1 + a T) ≤ 1 / (1 - γ)` with `a = η (m c)² (1 - γ) / (2 n)`, a lower bound `c` on `π_{θ_t}(σ x | x)` for `t < T` assumed in place of lemma 9; theirs `16 S / (c² (1 - γ)⁶ t)` times distribution-mismatch factors; 2026-10-20)
61. (finite lists over the reals: `(Σ f)² ≤ |l| Σ f²`, a listed term of a sum non-negative on the list at most the sum, a least element of a decidable property, positive lower bounds over a list and over `0, ..., n`, a common time for properties that persist; 2026-10-20; nothing copied; a lower bound of any function on a list, a listed element exceeding `c` or none, and sums at most the length times `c`, 2026-10-20)
62. (the value of exact softmax policy gradient on a bandit increases by at least `η (1 - η/2) G_t` for `0 < η < 2`, so the squared gradients are summable; `π(a) = e^{θ(a) - θ(b)} π(b)`; `e^{-x} ≤ 1 - x/3` on `[0, 2]`; 2026-10-20; Mei, Xiao, Szepesvári and Schuurmans, arXiv 2005.06392v3, lemma 5, page 4; nothing copied)
63. (if the value stays at or below `ρ < r(a⋆)` and has passed the rewards below `ρ` by `ε` at `t₀`, the ratio `π_t(L)/π_t(a⋆)` of the arms below `ρ` to `a⋆` falls by `κ π_t(L)/|l|` after `t₀`; 2026-10-20; replaces the asymptotic convergence of Agarwal, Kakade, Lee and Mahajan (2021) that Mei et al. cite for lemma 5)
64. (in the same setting, `Σ_{t ≥ t₀} π_t(L)` is bounded, and an arm with reward `ρ` trails `a⋆` by a bounded amount after `t₀`; 2026-10-20)
65. (in the same setting, `1 ≤ |l| π_t(L) + |l|² C G_t` after `t₀`, whose sum over `t` is bounded: the stall is absurd; 2026-10-20)
66. (restated: the value eventually exceeds every sub-optimal reward, from any start, for any `0 < η < 2`, under `ExcludedMiddle`, by the least reward never passed; Mei et al. take `π_t(a⋆) → 1` from Agarwal et al.; 2026-10-20)
67. (restated: lemma 5 for the summed weight `π_t(A⋆)` of the optimal arms, as in Mei et al.'s remark on non-unique optimal actions (page 5), from any start and any `0 < η < 2`, as a mere existence; their proof for a unique optimal arm and `η = 2/5`; 2026-10-20)
68. (restated: theorem 2 from any start as `δ_T (1 + η (1 - η/2) c² T / |l|) ≤ 1`, with the Łojasiewicz inequality for the optimal set `(π(A⋆) δ)² ≤ |l| G`; theirs `5/(c² t)` at `η = 2/5` for a unique optimal arm; 2026-10-20)
69. (restated: Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, lemma C.2 (page 60), the value at every state and every Q-value rising under one step, for `0 ≤ η ≤ 2 (1 - γ)²` where theirs is `η ≤ (1 - γ)² / 5`, by the bandit ascent inequality at each state and contraction coinduction in place of the performance difference lemma; under `ExcludedMiddle`; 2026-10-20)
70. (restated: the same, lemmas C.3 (page 61) and C.4 (page 62), the limits of the values and Q-values along the iterates at SoftmaxStep's step, and the eventual sign of an advantage with nonzero limit, pair by pair rather than with one time and their `Δ` for all pairs; under `ExcludedMiddle`; 2026-10-20)
71. (restated: Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, lemma C.5 (pages 62 and 63): the squared gradient summable through the ascent of SoftmaxStep, so every listed coordinate tends to 0; with `μ(x) > 0` at the one state, not everywhere, the weight of an action with nonzero limit advantage tends to 0 and the actions with limit advantage 0, by an indicator, carry weight tending to 1; under `ExcludedMiddle`; 2026-10-20)
72. (restated: the same, lemma C.6 (page 63), the score moving strictly with the sign of its limit advantage from some time on, at a state with `μ(x) > 0`, and so bounded below or above; the gradient summing to 0 over the listed actions and the summed score constant, from the proof of lemma C.7 (page 64); under `ExcludedMiddle`; 2026-10-20)
73. (restated: Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, lemma C.7 (pages 63 and 64), at a state with `μ(x) > 0` and a listed action of positive limit advantage: the normaliser exceeds every bound from some time on, so do some scores of any listed actions whose weight tends to 1, the actions of limit advantage 0 among them, and some score falls below every bound; as eventual bounds, not limits of the largest and least scores; under `ExcludedMiddle`; 2026-10-20)
74. (the proof of lemma C.11 (pages 65 and 66) recast: with the advantage of `a` below `-c` from `T` on, each listed score stays above `min(L, θ_T(x, b)) - η/(1 - γ)² - (θ_T(x, a) - θ_k(x, a))/((1 - γ)² μ(x) c)` while `a`'s stays at or above `L`, by induction, in place of their sums over the times another score decreases; 2026-10-20)
75. (restated: the same, lemma C.11, second claim: an action with negative limit advantage has score eventually below every bound, at a state with `μ(x) > 0` and a listed action of positive limit advantage; the first claim is SoftmaxScores' `score_up_from`; under `ExcludedMiddle`; 2026-10-20)
76. (restated: Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, lemma C.8 (page 64), for every action of limit advantage at most 0 rather than 0, after a lead time from which the improving action's advantage is positive and its Q-value above theirs; lemma C.10 (page 65) one action at a time, under `ExcludedMiddle`; 2026-10-20)
77. (restated: the same, lemmas C.9 (pages 64 and 65) and C.12 (page 67), the set `B₀(a₊)` as an indicator defined by `ExcludedMiddle` over all actions, not only those of limit advantage 0; C.12's divergence as a bound exceeded from some time on; 2026-10-20)
78. (restated: the same, equations (46) and (47) of the proof of theorem 5.1 (pages 67 and 68): each unmarked action's term at least `-π_k(a₊) A_∞(x, a₊)/(2n)` from some time on, the sum non-negative; the ratio of weights through `Analysis/Exp`'s `exp_lower` instead of `ln`; 2026-10-20)
79. (the proof of theorem 5.1 (pages 67 and 68) recast: the marked gradient sum at most 0, so the marked summed score does not rise, against its unboundedness, instead of a strictly negative sum against divergence; every listed action's limit advantage at most 0 where `μ(x) > 0`; 2026-10-20)
80. (restated: the same, theorem 5.1 (page 18): with `μ > 0`, the limit value at least that of every policy and every rule on the listed actions, and `V_∞ = V^σ`, so `V_k → V^σ`, for a rule `σ` optimal among them; `ltv σ ≤ W` for `W` no listed action improves on, by the Bellman residual; 2026-10-20)
81. (restated: Mei, Xiao, Szepesvári and Schuurmans, arXiv 2005.06392v3, lemma 9 and theorem 4 (page 6), for a rule `σ` that is the only listed action attaining its value, as the gap `Δ*(s) > 0` of lemma 9's proof (pages 30 to 33) assumes; lemma 9 proved from Agarwal et al.'s theorem 5.1 (SoftmaxOptimal) and SoftmaxVanish's share of the actions of limit advantage 0, in place of Mei et al.'s invariant regions; the bound over states as `1/(1 + Σ_x 1/c_x)`; theorem 4 as SoftmaxRate's pseudo-rate at every `T` with that bound; 2026-10-20)
82. (rows `(a, c)` for `a · x ≤ c` over an ordered field; the cone of a family of rows as an inductive family, closed under sums and non-negative multiples and carried by maps of rows; rows of the cone hold where the family holds; 2026-10-23)
83. (a point between two lists of bounds, by comparing; 2026-10-23; its `pairs_map` and `for_all` lemmas, once copies of `Numbers/FourierMotzkin`'s, moved to `Hierarchy/ListPairs` by the S14-5 fix, 2026-10-24)
84. (Fourier-Motzkin elimination of the last unknown over an ordered field, the step of `Numbers/FourierMotzkin` with coefficients in the field: its rows in the cone of the system, and its solutions extending, the last coordinate between the bounds the rows give; 2026-10-23)
85. (Farkas's lemma for `A x ≤ b`: a solution or a `y ≥ 0` with `Aᵀ y = 0` and `y · b < 0`, not both, by induction on the unknowns through 84; the statement as the theorem of the alternative, from no single text; Mathlib's `ProperCone.hyperplane_separation` (`Analysis.Convex.Cone.Dual`) is the topological form, not followed; 2026-10-23)
86. (duality of linear programs over an ordered field, the primal `max c · x`, `A x ≤ b`, `x ≥ 0`, and the dual `min b · y`, `Aᵀ y ≥ c`, `y ≥ 0`: weak duality, equal values certifying optimality, and strong duality when both are feasible, by Farkas's lemma (85) on the system in `(x, y)` that adds `b · y ≤ c · x`, which `LPStacked` builds and reads block by block; the textbook route, from no single text; Mathlib at `56a00585` has no duality of linear programs; 2026-10-23)
87. (the total-variance lemma, part (a): the one-step variance of the backup target and its discounted sum at discount `γ²`, with lemma 6's equation and bounds (16) and (17) of Azar, Munos and Kappen, "Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model", *Machine Learning* 91(3), 2013, authors' manuscript hal-00831875v1, section 4.1, pp. 7–8 and 12–13, checked on the rendered pages; variances on states rather than state-action pairs, and the proofs of (16) and (17) are docs/hints/15-mdp.md's, not the paper's, with the constant `√((1 + γ)/(1 - γ))` in (17) for the paper's `2 log 2 · √β`; nothing copied; 2026-10-24)
88. (the total-variance lemma, part (b): the law of the discounted `n`-step return as a mass function, its mean the `n`-th partial sum of the value's series, the finite-horizon recursion of its variance from the law of total variance (`pmf_variance_bind`, added to `MDP/PmfVariance`), and the `n`-step variances converging to the total variance of (87), lemma 6 proper of Azar, Munos and Kappen (2013), authors' manuscript hal-00831875v1, section 4.1, pp. 7–8 and 12; the proof by docs/hints/15-mdp.md's steps 7–10, not the paper's; 2026-10-24)
