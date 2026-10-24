# Original: measure theory

Rows for the original files (no upstream proof) under `theories/Measure/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Measure/SigmaAlgebra.v` | original over `Hierarchy/Subsets` [1] |
| `theories/Measure/SigmaGenerated.v` | original over `Measure/SigmaAlgebra` [2] |
| `theories/Measure/MeasurableMap.v` | original over `Measure/SigmaGenerated` [3] |
| `theories/Measure/Borel.v` | original over `Measure/MeasurableMap` and section 12's `Topology/Space`, `Compact`, `CompactInterval` [4] |
| `theories/Measure/FiniteMeasure.v` | original over `Measure/SigmaAlgebra` and section 5's `Sequences`, `LimitAlgebra` [5] |
| `theories/Measure/MeasureMonotone.v` | original over `Measure/Measure` and `ExtendedIncreasing` [6] |
| `theories/Measure/MeasureContinuity.v` | original over `Measure/MeasureMonotone` and `MeasureLimits` [7] |
| `theories/Measure/Pushforward.v` | original over `Measure/MeasurableMap` and `FiniteMeasure` [8] |
| `theories/Measure/IntervalLength.v` | original over section 2's axiomatic reals and the kernel's lists [9] |
| `theories/Measure/OuterMeasure.v` | original over `Measure/IntervalLength` and `Reals/Completeness` [10] |
| `theories/Measure/LebesgueInterval.v` | original over `Measure/OuterMeasure` and section 12's `CompactInterval` [11] |
| `theories/Measure/ExtendedReal.v` | original over the kernel's sum type [12] |
| `theories/Measure/ExtendedSup.v` | original over `Measure/ExtendedReal` and `OuterMeasure` [13] |
| `theories/Measure/ExtendedSeries.v` | original over `Measure/ExtendedSup` and section 1's `RangeSum` [14] |
| `theories/Measure/Measure.v` | original over `Measure/ExtendedSeries` and `FiniteMeasure` [15] |
| `theories/Measure/MeasureLimits.v` | original over `Measure/Measure` and `DisjointDifferences` [16] |
| `theories/Measure/Caratheodory.v` | original over `Measure/ExtendedSeries` [17] |
| `theories/Measure/CaratheodoryMeasure.v` | original over `Measure/Caratheodory`, `MeasureLimits` and `MeasureContinuity` [18] |
| `theories/Measure/LebesgueOuter.v` | original over `Measure/Caratheodory`, `ExtendedSeries`, `ExtendedSup` and `Hierarchy/DiagonalSum` [19] |
| `theories/Measure/LebesgueHalfLine.v` | original over `Measure/LebesgueOuter` and section 2's `MinMax` [20] |
| `theories/Measure/RealGrid.v` | original over `Hierarchy/DiagonalSum`, `Reals/Archimedean` and `Topology/RealMetric` [21] |
| `theories/Measure/LebesgueBorel.v` | original over `Measure/LebesgueHalfLine`, `RealGrid`, `CaratheodoryMeasure` and `Borel` [22] |
| `theories/Measure/RealDense.v` | original over `Measure/RealGrid` [23] |
| `theories/Measure/MeasurableReal.v` | original over `Measure/Borel`, `MeasurableMap`, `RealGrid`, `RealDense` and section 5's `Continuity` [24] |
| `theories/Measure/MeasurableLimit.v` | original over `Measure/MeasurableReal` [71] (moved from `MeasurableReal` on 2026-10-20) |
| `theories/Measure/MeasurableSelect.v` | original over `Measure/MeasurableReal` and section 5's `FiniteArgmax` [25] |
| `theories/Measure/MeasurableExtended.v` | original over `Measure/SigmaGenerated`, `MeasurableMap` and `ExtendedSup` [26] |
| `theories/Measure/SimpleFunction.v` | original over `Measure/MeasurableExtended`, `MeasurableReal` and `RealDense` [27] |
| `theories/Measure/SimpleApproximation.v` | original over `Measure/SimpleFunction`, `RealDense` and `ExtendedSeries` [28] |
| `theories/Measure/ExtendedSupSet.v` | original over `Measure/ExtendedSup` and `Reals/Completeness` [29] |
| `theories/Measure/ExtendedScaling.v` | original over `Measure/ExtendedSup` [30] |
| `theories/Measure/SimpleIntegral.v` | original over `Measure/Measure` and `ExtendedSeries` [31] |
| `theories/Measure/SimpleRep.v` | original over `Measure/SimpleIntegral`, `SimpleApproximation` and `RealDense` [32] |
| `theories/Measure/SimpleStandard.v` | original over `Measure/SimpleRep` and `SimpleFunction` [33] |
| `theories/Measure/Integral.v` | original over `Measure/SimpleRep`, `ExtendedSupSet`, `ExtendedScaling` and `MeasureLimits` [34] |
| `theories/Measure/IntegralAdditive.v` | original over `Measure/Integral`, `SimpleStandard` and `SimpleApproximation` [35] |
| `theories/Measure/IntegralScaling.v` | original over `Measure/IntegralAdditive` and `SimpleRep` [36] |
| `theories/Measure/Integrable.v` | original over `Measure/IntegralScaling` [37] |
| `theories/Measure/IntegralLinear.v` | original over `Measure/Integrable` [38] |
| `theories/Measure/ExtendedLimits.v` | original over `Measure/ExtendedScaling` and section 5's `Sequences` [39] |
| `theories/Measure/DominatedConvergence.v` | original over `Measure/IntegralLinear`, `ExtendedLimits` and Fatou's lemma in `IntegralAdditive` [40] |
| `theories/Measure/IndicatorReal.v` | original over `Measure/Integrable` and `SimpleIntegral` [41] |
| `theories/Measure/LebesgueIntervals.v` | original over `Measure/LebesgueBorel` and `IndicatorReal` [42] |
| `theories/Measure/LebesgueRiemann.v` | original over `Measure/LebesgueIntervals` and section 5's `DarbouxSums`, `Integral`, `ExtremeValue` [43] |
| `theories/Measure/LebesgueContinuous.v` | original over `Measure/LebesgueRiemann` and section 5's `ExtremeValue`, `IntegralContinuous` [44] |
| `theories/Measure/ChangeOfVariables.v` | original over `Measure/IntegralAdditive`, `Integrable` and `Pushforward` [45] |
| `theories/Measure/ExtendedToReal.v` | original over `Measure/ExtendedLimits`, `IndicatorReal` and `IntegralScaling` [46] |
| `theories/Measure/WithDensity.v` | original over `Measure/ExtendedToReal`, `IntegralAdditive` and `IntegralScaling` [47] |
| `theories/Measure/Holder.v` | original over `Measure/LpIntegrable` and `Analysis/Young` [48] |
| `theories/Measure/AlmostEverywhere.v` | original over `Measure/Integral`, `SimpleRep` and `SimpleIntegral` [49] |
| `theories/Measure/IntegralAE.v` | original over `Measure/AlmostEverywhere` and `LpIntegrable` [50] |
| `theories/Measure/HolderLinf.v` | original over `Measure/EssentialSup`, `LinfIntegrable` and `AlmostEverywhere` [51] |
| `theories/Measure/AELimit.v` | original over `Measure/AlmostEverywhere`, `IntegralAE` and `MeasurableReal` [52] |
| `theories/Measure/SigmaTree.v` | original over `Measure/Dynkin` and HoTT's W-types [53] |
| `theories/Measure/ProductSigma.v` | original over `Measure/SigmaGenerated` and `PiLambda` [54] |
| `theories/Measure/SequenceSigma.v` | original over `Measure/ProductSigma` and `SigmaGenerated` [55] |
| `theories/Measure/SectionMeasure.v` | original over `Measure/ProductSigma` and `Dynkin` [56] |
| `theories/Measure/ProductMeasure.v` | original over `Measure/SectionMeasure`, `ExtendedToReal` and `WithDensity` [57] |
| `theories/Measure/ProductUnique.v` | original over `Measure/ProductMeasure` and `MeasureUnique` [58] |
| `theories/Measure/SigmaFinite.v` | original over `Measure/MeasureLimits` and `ExtendedScaling` [59] |
| `theories/Measure/ProductSigmaFinite.v` | original over `Measure/ProductMeasure` and `SigmaFinite` [60] |
| `theories/Measure/ProductSigmaUnique.v` | original over `Measure/ProductUnique` and `ProductSigmaFinite` [61] |
| `theories/Measure/IteratedIntegral.v` | original over `Measure/Integral`, `IntegralAdditive` and `IntegralScaling` [62] |
| `theories/Measure/Tonelli.v` | original over `Measure/IteratedIntegral`, `ProductSigmaFinite` and `ProductSigmaUnique` [63] |
| `theories/Measure/IntegrableFinite.v` | original over `Measure/IntegralAE`, `AELimit` and `Integrable` [64] |
| `theories/Measure/IteratedIntegrable.v` | original over `Measure/IteratedIntegral` and `IntegrableFinite` [65] |
| `theories/Measure/Fubini.v` | original over `Measure/IteratedIntegrable` and `Tonelli` [66] |
| `theories/Measure/CondExpPosL2.v` | original over `Measure/CondExpSets` and `CondExpPosExists` [67] |
| `theories/Measure/CondExpRealFactor.v` | original over `Measure/CondExpPosFactor` [68] |
| `theories/Measure/DisjointDifferences.v` | original over `Measure/FiniteMeasure` [69] |
| `theories/Measure/ExtendedIncreasing.v` | original over `Measure/ExtendedSeries` and section 5's `MonotoneConvergence` [70] |
| `theories/Measure/MeasureAgree.v` | original over `Measure/Integral` and `Integrable` [72] |
| `theories/Measure/LebesgueTranslate.v` | original over `Measure/LebesgueOuter` and `OuterMeasure` [73] |
| `theories/Measure/IntegralTranslate.v` | original over `Measure/LebesgueTranslate`, `LebesgueBorel` and `ChangeOfVariables` [74] |
| `theories/Measure/IntegralDilate.v` | original over `Measure/LebesgueTranslate`, `Integrable` and `ChangeOfVariables` [75] |
| `theories/Measure/SimpleDense.v` | original over `Measure/LpIntegrable`, `DominatedConvergence` and `SimpleFunction` [76] |
| `theories/Measure/IntervalApprox.v` | original over `Measure/LebesgueBorel`, `LebesgueOuter` and `OuterMeasure` [77] |
| `theories/Measure/StepFunction.v` | original over `Measure/IntervalApprox`, `IndicatorReal` and `LpIntegrable` [78] |
| `theories/Measure/SimpleStep.v` | original over `Measure/StepFunction`, `SimpleStandard` and `ExtendedToReal` [79] |
| `theories/Measure/StepDense.v` | original over `Measure/SimpleStep` and `SimpleDense` [80] |
| `theories/Measure/Tent.v` | original over `Measure/StepFunction`, `IndicatorReal` and `LebesgueBorel` [81] |
| `theories/Measure/ContinuousDense.v` | original over `Measure/Tent` and `StepDense` [82] |
| `theories/Measure/LpTranslate.v` | original over `Measure/IntegralTranslate` and `Minkowski` [83] |
| `theories/Measure/TranslateContinuous.v` | original over `Measure/LpTranslate`, `ContinuousDense` and `Analysis/UniformContinuity` [84] |
| `theories/Measure/SetAlgebra.v` | original over `Measure/SigmaAlgebra` and `DisjointDifferences` [85] |
| `theories/Measure/HahnKolmogorov.v` | original over `Measure/SetAlgebra`, `CaratheodoryMeasure` and `LebesgueOuter` [86] |
| `theories/Measure/HahnKolmogorovUnique.v` | original over `Measure/HahnKolmogorov` [87] |

Notes:

1. (the operation class `Measurable` and the property class `IsSigmaAlgebra`, the empty subset, complements given as any subset with the complement's members so that the class needs no Funext, and unions of sequences; the record `MeasurableSpace`; the whole space, complements, binary unions as unions of `seq_two`; countable and binary intersections and differences under `ExcludedMiddle`; the discrete σ-algebra; Folland, *Real Analysis*, section 1.2)
2. (the generated σ-algebra as membership in every σ-algebra of the universe below that contains the family, so one universe up and without resizing; a σ-algebra under Funext, containing the family, least, monotone; Folland, section 1.2)
3. (`IsMeasurableMap` by preimages; identities, composites, maps out of a discrete σ-algebra; the image σ-algebra; a map into a generated σ-algebra measurable when the generators' preimages are; Folland, section 2.1, proposition 2.1)
4. (the Borel σ-algebra generated by the opens; opens Borel, closed subsets Borel under `ExcludedMiddle`; continuous maps Borel measurable; closed intervals and closed rays of `R` Borel, the Borel σ-algebra `measurable_R` of `R`; Folland, sections 1.2 and 2.1, corollary 2.2)
5. (the property class `IsFiniteMeasure` over an explicit real-valued `mu`: non-negative, zero on the empty subset, countably additive on disjoint sequences as `Un_cv` of partial sums; extensional under Univalence (finite additivity moved to `MeasureMonotone` on 2026-10-20); the zero measure, sums, non-negative scalings and, since 2026-10-19, restriction `U ↦ mu (U ⊓ W)` to a measurable subset; Folland, *Real Analysis*, section 1.3)
6. (finite additivity, monotonicity and binary subadditivity, since 2026-10-20 read from `Measure` through `of_real`; under Univalence and `ExcludedMiddle`: splitting along a measurable subset, differences, monotonicity, `mu (U ⊔ V) + mu (U ⊓ V) = mu U + mu V`, subadditivity; Folland, theorem 1.8)
7. (continuity from below, since 2026-10-20 read from `MeasureLimits` through `of_real`, and from above by differences from the first term, under Univalence and `ExcludedMiddle`; Folland, theorem 1.8 (c) and (d))
8. (the image of a finite measure under a measurable map, a finite measure with the same total mass; identities and composites by `idpath`; Folland, section 2.1)
9. (open intervals, total lengths of lists of intervals, splitting a list at a member; a finite cover of `[a, b]` by open intervals has total length at least `b - a`, by induction on the list; Royden, *Real Analysis*, chapter 2, proposition 1, for the argument)
10. (interval covers and outer bounds; the Lebesgue outer measure as the relation `is_outer_measure`, unique, non-negative, monotone, existing under `ExcludedMiddle` for a subset with an outer bound; points of outer measure `0`; Folland, *Real Analysis*, section 1.5)
11. (open intervals open in the metric topology; initial segments of a cover as the kernel's `list_restrict`; the outer measure of `[a, b]` is `b - a` under `ExcludedMiddle`, by Heine-Borel; Folland, section 1.5, and Royden, chapter 2)
12. (`ennreal` as the non-negative reals plus `Unit`; the order a partial order, `0` least and `∞` greatest; addition and multiplication with `0 · ∞ = 0` as operation-class instances, commutative, associative, unital, distributive and monotone; the tactic `ennreal_solve`; Folland, *Real Analysis*, chapter 0 and section 2.1, for the statements; Mathlib `ENNReal` for the encoding)
13. (`is_sup`, unique; suprema of sequences under `ExcludedMiddle` from `Reals/Completeness`, `sup_seq` monotone; `lebesgue_outer` as a `[0, ∞]`-valued function agreeing with `is_outer_measure`, `∞` exactly without an outer bound, monotone, `0` at a point; Folland, chapter 0 and section 1.5)
14. (`[0, ∞]` a commutative monoid under `+`; partial sums by `sum_range`; `esum` as the supremum of partial sums under `ExcludedMiddle`, additive and monotone, eventually-zero sequences; the supremum of a sum of increasing sequences; `of_real`, and a convergent non-negative real series summing to `of_real` of its limit; Folland, chapter 0)
15. (the property class `IsMeasure` over an explicit `[0, ∞]`-valued `mu`, countable additivity stated as a supremum; finite additivity under Univalence, monotonicity and subadditivity under `ExcludedMiddle`; the zero measure; finite measures as measures through `of_real`; a measure restricted to a smaller σ-algebra; Folland, section 1.3; FormalML `ProbTheory/Measures` `is_measure` read for the shape, nothing copied)
16. (continuity from below by the disjoint differences; finite unions `union_upto`; countable subadditivity; Folland, theorem 1.8)
17. (the property class `IsOuterMeasure` over an explicit `[0, ∞]`-valued `nu` on all subsets, countable subadditivity stated by bounds of partial sums; finite subadditivity; Carathéodory measurability `caratheodory` as a `Measurable` instance, its `≥` criterion, null subsets, complements, binary unions and meets, under Univalence and `ExcludedMiddle`; Folland, section 1.4; FormalML `ProbTheory/Measures` `is_outer_measure_alt`, `μ_measurable` read for the shape, nothing copied)
18. (partial sums over the finite unions of a disjoint sequence; countable unions measurable; the Carathéodory subsets a σ-algebra and the outer measure a measure on them, complete; Folland, theorem 1.11)
19. (tolerances `eps / 2^(k+1)`; `lebesgue_outer` bounded through outer bounds; countable subadditivity under `ExcludedMiddle` and `HasTrChoice 0 nat`, covers of the terms listed along `diag_pair`; `lebesgue_outer` an `IsOuterMeasure`; Folland, section 1.5, and Royden, chapter 2)
20. (`of_real` monotone; the outer measure of an open interval at most its length; covers cut at a point, the two pieces summing to the length; the half-lines `t < x` and `x ≤ t` Carathéodory measurable for `lebesgue_outer`; Folland, section 1.5, and Royden, chapter 2)
21. (a floor in `nat` by search over the decidable order; grid intervals with endpoints `(k - N ± 1) / (n + 1)` listed along `diag_pair`; every open subset of `R` the union of the grid intervals inside it; Folland, section 1.5, and Royden, chapter 1)
22. (open rays unions of closed rays; open intervals, opens and so Borel subsets Carathéodory measurable for `lebesgue_outer`; `lebesgue` a measure on `measurable_R`; the measure of `[a, b]` and of `(a, b)` is `b - a`; Folland, section 1.5)
23. (grid points `(k - N) / (n + 1)` listed along `diag_pair`; a grid point between any two reals and above any real; Folland, section 2.1)
24. (the ray criterion for Borel measurability of `f : X -> R`; constants, continuous images, maxima, minima (since S5-6), sums through grid points, partial sums of a sequence (since S6-10), products through squares; pointwise limits moved to `MeasurableLimit`; Folland, section 2.1; FormalML not read)
25. (finite unions over `Fin m`; a function `g (h z) z` of a map `h` into a finite type with measurable level sets; the maximum over a finite type of measurable maps; FormalML's `rv_qmin1`, QLearn/Tsitsiklis, for the statement)
26. (the σ-algebra on `[0, ∞]` generated by the rays `a ≤ t`; the ray criterion; `of_real` of a measurable function; suprema of sequences; Folland, section 2.1)
27. (steps at the grid levels; `IsSimple`; the increasing approximants, the largest step at a grid level below the function, simple and below it; Folland, section 2.1, Theorem 2.10, over grid levels instead of dyadic ones)
28. (the supremum of the approximants is the function; sums of `[0, ∞]`-valued measurable functions; Folland, section 2.1, Theorem 2.10 and Proposition 2.6)
29. (suprema of predicates on `[0, ∞]` under excluded middle, by the proof of `sup_exists`; infima as suprema of lower bounds; lower limits of sequences; Folland, section 0.5)
30. (multiplication by a finite constant commutes with suprema of sequences; a value below `s` when all its products with `m / (m + 1)` are; Folland, section 0.5)
31. (indicators; lists of coefficients and subsets, their values and integrals; splitting along a subset; the integral monotone in the value, by induction on both lists with constants added to both sides; Folland, section 2.2, Proposition 2.13, without passing to atoms)
32. (values of measurable lists measurable; the set where one measurable `[0, ∞]`-valued function lies below another measurable, through grid points; scaling, restriction, concatenation; Folland, sections 2.1 and 2.2)
33. (every simple function the value of a measurable list, over the subsets where it first takes each listed value; Folland, section 2.1)
34. (`lintegral` as the supremum over lists below the function; monotone; the integral of a list; the monotone convergence theorem by the sets where `m / (m + 1)` times a list lies below the sequence; Folland, section 2.2, Theorem 2.14; FormalML not read)
35. (additivity on simple functions by concatenation, in general by monotone convergence; infima of measurable functions measurable; Fatou's lemma; Folland, section 2.2, Proposition 2.15 and Lemma 2.18)
36. (`of_real (c y) = c of_real y`; the integral of `c f` by scaled representations and monotone convergence; `to_real` with `0` at `∞`, additive, homogeneous and monotone on finite elements; Folland, section 2.2, Proposition 2.14; the integral against `c mu` is `c` times that against `mu`, through the simple approximants, added for Lebesgue measure on `R` (c2), 2026-10-24)
37. (the absolute value the sum of the parts; `IsIntegrable` as measurable with the integral of the absolute value finite; both parts finite; dominated functions, sums, multiples, negatives and absolute values integrable; `integral` the difference of the parts' integrals; Folland, section 2.3; scaling the measure by `c` keeps integrability and scales the integral by `c`, added for Lebesgue measure on `R` (c2), 2026-10-24)
38. (the parts of a sum; the integral additive, homogeneous and monotone; the absolute value of the integral at most the integral of the absolute value; Folland, section 2.3, Propositions 2.21 and 2.22)
39. (a value below a supremum below a term, under excluded middle; the lower limit of `of_real (a n)` at least `of_real L` when `a` tends to `L`, by the fractions `m / (m + 1)`; the converse eventual bound for non-negative `a`); the increasing sequences of 2026-10-19 moved to `ExtendedIncreasing` on 2026-10-20
40. (the integral of a non-negative integrable function read back in `[0, ∞]`; the limit of a dominated sequence dominated and integrable; the dominated convergence theorem by Fatou's lemma for `2 g` less the distance to the limit; Folland, section 2.3, Theorem 2.24)
41. (the real indicator `rind` by excluded middle, `of_real` of it the `[0, ∞]`-valued indicator; monotone in the set, `χ_(U ∪ V) = χ_U + χ_V - χ_(U ∩ V)` and `|χ_A - χ_E| ≤ χ_(A Δ E)`, added 2026-10-24 for Density in `Lᵖ` (b2); measurable by the ray criterion; its integral the measure; products with functions bounded on the subset integrable; Folland, sections 2.1 and 2.2)
42. (half-open intervals `ico a c` Borel, of measure `c - a` between the open and closed intervals; their indicators add over adjacent intervals; points Borel; Folland, section 1.5)
43. (pieces of a continuous function integrable; lower Darboux sums below and upper sums above the Lebesgue integral on `[a, b)`, by induction on the sums; `RiemannInt` equal to it; the same on `[a, b]`; Folland, section 2.4, Theorem 2.28 a); since 2026-10-19 for `f` Borel measurable and bounded on bounded intervals, as a Riemann integrable function is, the continuous case moved to `LebesgueContinuous`
44. (a continuous function Borel measurable and bounded on bounded intervals, so `RiemannInt f a b` its Lebesgue integral on `[a, b)`; split from `LebesgueRiemann` on 2026-10-19; Folland, section 2.4, Theorem 2.28 a)
45. (`epushforward`, the image of a `[0, ∞]`-valued measure, a measure; representations pulled back along `f`; `∫ g d(f_* mu) = ∫ g ∘ f dmu` by the simple approximants and monotone convergence; integrability and the integral transferred; under `ExcludedMiddle`; Folland, sections 2.1 and 10.1)
46. (products of readings; the value of a representation the reading of a real sum; a measure with finite values on the measurable subsets read through `to_real` a finite measure; Folland, sections 1.3 and 2.1)
47. (`with_density mu d`, `U ↦ ∫ d 1_U dmu`, a measure by monotone convergence; `∫ g d(d mu) = ∫ d g dmu` for `g` into `[0, ∞]` and for integrable real `g`; under `ExcludedMiddle`; Folland, section 2.2, Exercise 2.14)
48. (Hölder's inequality for conjugate exponents: the product integrable and `∫ Rabs (f g) ≤ ‖f‖ₚ ‖g‖_q`, through Young's inequality at every scaling, so a zero norm needs no almost-everywhere argument; under `ExcludedMiddle`; Folland, *Real Analysis*, Theorem 6.2, for the statement)
49. (`ae mu P`, a record carrying the measurable null set; closure under consequence and pairs; almost-everywhere equality an equivalence; the integral in `[0, ∞]` monotone along almost-everywhere inequalities, with no measurability, by restricting simple functions off the null set; Folland, *Real Analysis*, section 2.2, for the statements)
50. (Markov's inequality in `[0, ∞]`; a measurable function with zero integral vanishes almost everywhere, by the null sets where it exceeds `1/(n + 1)`; the real integral, integrability and the `Lᵖ` integral and norm respect almost-everywhere equality; a zero `Lᵖ` norm; Folland, Proposition 2.16 and section 6.1, for the statements)
51. (the real integral monotone along almost-everywhere inequalities; domination almost everywhere; Hölder's inequality for `1` and `∞`; Folland, *Real Analysis*, Theorem 6.8, for the statement)
52. (countable conjunctions of almost-everywhere statements; a measurable function into `[0, ∞]` with finite integral finite almost everywhere; the measurable limit of a sequence Cauchy almost everywhere; Folland, *Real Analysis*, sections 2.1 and 2.2, for the statements)
53. (the σ-algebra generated by a family as the subsets named by well-founded trees; each in the generated λ-system at any universe, by induction; a σ-algebra under `HasTrChoice 0 nat`, the trees a set; Dynkin's theorem with the generated σ-algebra read at any universe; Durrett, *Probability: Theory and Examples*, appendix A, for the statement)
54. (measurable rectangles a π-system; the product σ-algebra they generate; the projections measurable; sections of members measurable, the subsets with measurable sections being a σ-algebra; Folland, sections 1.2 and 2.5, Proposition 2.34; FormalML `ProbTheory/ProductSpace` `is_measurable_rectangle` read for the shape at commit `8ee433dc802fca35f6bceb6dacb69d3c1315e886`)
55. (the σ-algebra on sequences generated by the cylinders `{h | h k ∈ U}`; coordinates measurable, and maps into sequences measurable when each coordinate is; pairs of measurable maps measurable into the product σ-algebra; Folland, *Real Analysis*, Propositions 1.4 and 2.4, for the statements; for the history-dependent forms of Dvoretzky's theorem)
56. (slices along a map `g : X -> Y -> Z`; the subsets with measurable slices of measurable measure a λ-system for a finite measure; `x ↦ ν(E_x)` and `y ↦ μ(E^y)` measurable by Dynkin's theorem over the rectangles, whose sections have two values; Folland, section 2.5, Theorem 2.36, the finite case; FormalML `ProbTheory/ProductSpace` `product_ps_section_measurable_fst` read for the shape)
57. (`x ↦ ν(E_x)` measurable into `[0, ∞]` for `ν` finite on measurable subsets; `E ↦ ∫ ν(E_x) dμ` a measure by monotone convergence whenever these maps are measurable, `μ(A) ν(B)` on rectangles with `ν(B)` finite; Folland, section 2.5, Theorem 2.36; FormalML `ProbTheory/ProductSpace` `explicit_product_measure_fst`, `product_measure_product`, lines 339-342 and 1326-1332, read for the shape)
58. (for `μ` and `ν` finite on measurable subsets, the product measure finite and the only measure with `μ(A) ν(B)` on rectangles, under countable choice; the swap `Y × X → X × Y` measurable, taking rectangles to rectangles; Folland, section 2.5, Theorem 2.36; FormalML `ProbTheory/ProductSpace` `product_ps_unique`, lines 721-726, read for the shape)
59. (`sup (u k · c) = (sup u) · c` in `[0, ∞]`; the restriction `U ↦ μ(U ∩ S)` a measure, finite on measurable subsets when `μ(S)` is; along an increasing measurable cover a measure the supremum of its restrictions; σ-finite measures by an `Exhaustion` record, finite measures by the constant one; Folland, sections 1.2 and 1.3)
60. (for σ-finite `ν`, `ν(E_x)` the supremum of the finite restrictions' values, so measurable in `x`; the product measure a measure, `μ(A) ν(B)` on every measurable rectangle; Folland, section 2.5, Theorem 2.36)
61. (for σ-finite `μ` and `ν`, the rectangles of the two exhaustions exhaust `X × Y`; a measure with `μ(A) ν(B)` on rectangles restricted to them the product of the finite restrictions, so the product measure, under countable choice; `∫ μ(E^y) dν = ∫ ν(E_x) dμ`; Folland, section 2.5, Theorem 2.36)
62. (for a pairing `g : X -> Y -> Z` with measurable slices and a measure `ρ` on `Z` with `ρ(E) = ∫ ν(y ↦ E (g x y)) dμ`, `x ↦ ∫ f(g x y) dν` measurable with integral `∫ f dρ`, through indicators, multiples, sums, simple representations and monotone convergence; finite multiples of measurable maps into `[0, ∞]` measurable; Folland, section 2.5, Theorem 2.37 a)
63. (Tonelli's theorem for σ-finite `μ` and `ν`: both iterated integrals measurable and equal to `∫ f d(μ × ν)`, the order over `X` first under countable choice; Folland, section 2.5, Theorem 2.37 a)
64. (`to_real ∘ h` measurable for measurable `h` into `[0, ∞]`, by the set where `h` exceeds every natural number; for `∫ h` finite, `to_real ∘ h` with the same integral as `h`, integrable, with real integral `to_real (∫ h)`; Folland, sections 2.2 and 2.3)
65. (along a pairing `g` as there, for `f` integrable against `ρ`: almost every slice integrable, the slice integrals integrable with integral `∫ f dρ`, through the slices of the positive and negative parts; Folland, section 2.5, Theorem 2.37 b)
66. (Fubini's theorem for σ-finite `μ` and `ν` and `f` integrable against `μ × ν`: in both orders almost every slice integrable and the iterated integral `∫ f d(μ × ν)`, the order over `X` first under countable choice; Folland, section 2.5, Theorem 2.37 b)
67. (a measurable class equal to the `L²` conditional expectation of a non-negative function is its conditional expectation in `[0, ∞]`; Williams, *Probability with Martingales*, section 9.5, for the statement)
68. (for integrable `D` with integral zero over every set of `G`, `∫ D W = 0` for every `G`-measurable `W`, with no bound or integrability of `W` or `D W`: the parts of `D` agree over the sets of `G`, so against `W⁺` and `W⁻`, and the parts of `D W` are `D⁺ W⁺ + D⁻ W⁻` and `D⁺ W⁻ + D⁻ W⁺`)
69. (the differences of consecutive terms of a sequence of subsets, disjoint on an increasing sequence, with its union under `ExcludedMiddle`, measurable on measurable terms; moved from `MeasureContinuity` on 2026-10-20; Folland, theorem 1.8 (c))
70. (order reflection and injectivity of `of_real` on non-negative reals; an increasing non-negative sequence converges to `l` exactly when `of_real l` is the supremum of its terms, moved from `ExtendedLimits` on 2026-10-20; Folland, section 2.2)
71. (a pointwise limit of measurable real functions measurable, `f x ≤ t` as a meet over `m` of eventual bounds `t + 1 / (m + 1)`, by the ray criterion of `MeasurableReal`; Folland, section 2.1, Proposition 2.7)
72. (two `[0, ∞]`-valued measures equal on the measurable sets have equal simple integrals of measurable representations, so equal integrals, the same integrable functions and equal integrals of them; for the image of a measure against a product measure, which `prod_measure_unique` identifies on measurable sets only; 2026-10-23)
73. (translates `x - t ∈ A` and dilates `{c a | a ∈ A}` of subsets of `R`; covers by open intervals moved and stretched, the reflection `dilate (-1)` for `c < 0`, so `|t + A| = |A|` and `|cA| = |c| |A|` with `0 · ∞ = 0`; Axler, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), Definition 2.6 and 2.7, p. 16, and Exercise 2A.2, p. 23, read on the rendered pages; Lebesgue measure on `R` (c1), 2026-10-24)
74. (the same for Lebesgue measure; translates of Borel subsets Borel, at their own universe by pulling back each σ-algebra containing the open sets (2026-10-24, for Density in `Lᵖ` (d)); the image of Lebesgue measure under `x ↦ x - t` is itself, so `∫ g(x - t) dx = ∫ g` and integrability is kept, by the change of variables; Axler, Exercises 2B.7, p. 38, and 3A.15(a), p. 86, read in the extracted text; Lebesgue measure on `R` (c1), 2026-10-24)
75. (the map `x ↦ c x` Borel measurable; dilates of Borel subsets Borel, for `c ≠ 0` as the preimage under `x ↦ c⁻¹ x` and for `c = 0` as `{0}` or empty, by excluded middle; the image of Lebesgue measure under `x ↦ c x` is `|c⁻¹|` times Lebesgue measure, so `∫ g(c x) dx = |c|⁻¹ ∫ g` and integrability is kept, by the change of variables and the integral against a scaled measure; the reflection `x ↦ -x` as `c = -1`; Axler, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), Exercises 2B.8, p. 38, and 3A.15(b), p. 86, read on the rendered pages; Lebesgue measure on `R` (c2), 2026-10-24)
76. (the real approximants `approx (of_real y) n - approx (of_real (- y)) n`, between `0` and `y` and tending to `y`; for `f` in `Lᵖ` and `0 < p`, `|f - gₙ|ᵖ ≤ |f|ᵖ` tends to `0` pointwise, so `‖f - gₙ‖ₚ → 0` by dominated convergence; `approx_real_le` and `approx_real_cv` moved here from `Probability/IndependentNonneg`; Axler, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), 3.44, p. 96, and Exercise 7A.17, p. 200, read on the rendered pages; Density in `Lᵖ` (a), 2026-10-24)
77. (finite unions of open intervals, open and so Borel; a cover of a Borel `A` with `λ(A) = r < ∞` by open intervals of total length at most `r + ε/2` has a union `G` with `λ(G \ A) ≤ ε/2`, and the intervals past an index where the partial sums of the lengths are within `ε/4` of their limit cover `A \ E`, so `λ(A \ E) + λ(E \ A) ≤ ε` for `E` the first intervals' union; in place of Axler's open superset and its disjoint intervals, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), proof of 3.47, pp. 97-98, read on the rendered page; Density in `Lᵖ` (b1), 2026-10-24)
78. (step functions `Σ cₖ χ_(aₖ, bₖ)` over open intervals, as lists of triples, closed under sums and scaling; the indicator of a finite union of open intervals a step function, by `χ_(U ∪ V) = χ_U + χ_V - χ_(U ∩ V)` and induction over the number of intervals; a step function bounded by `(Σ |cₖ|) χ_K` for `K` a finite union of intervals `[aₖ, bₖ)`, so in `Lᵖ` for every `0 < p`; `(a + b)ᵖ ≤ 2ᵖ (aᵖ + bᵖ)`; Axler, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), Definition 3.46, p. 97, read on the rendered page; Density in `Lᵖ` (b2), 2026-10-24)
79. (a simple function in `Lᵖ` the value `srep_rvalue` of a representation with `λ(Aₖ) < ∞` where `cₖ > 0`, as `cₖᵖ χ_(Aₖ) ≤ |s|ᵖ`; each such `Aₖ` replaced by a finite union of open intervals within `δ`, so a step function within `(Σ cₖ) χ_D` of it, `λ(D) ≤ δ`; Axler, proof of 3.47, pp. 97-98, read on the rendered page; Density in `Lᵖ` (b2), 2026-10-24)
80. (step functions dense in `Lᵖ` of Lebesgue measure, `0 < p < ∞`: the simple approximant of `Measure/SimpleDense` and step functions near its two parts, `|f - g|ᵖ ≤ 2ᵖ (|f - (s - t)|ᵖ + Bᵖ χ_D)` dominated and integrated, in place of the triangle inequality, which fails for `p < 1`; Axler, 3.47, p. 97, and Exercise 7A.18, p. 201, read on the rendered pages; Density in `Lᵖ` (b2), 2026-10-24; `lp_perturb`, the `2ᵖ` estimate with its constants, stated on its own for `Measure/ContinuousDense` too, 2026-10-24)
81. (the tent `clamp 0 1 ((x - a)/w) · clamp 0 1 ((b - x)/w)`, a product of clamps in place of a trapezoid by cases, continuous by `Analysis/Continuity`, zero off `(a, b)`, `1` on `[a + w, b - w]`, and within `χ` of `(a, a + w) ∪ (b - w, b)` of `χ_(a, b)` even when `b - a < 2w`; the tent sum of a step function within `(Σ |cₖ|) χ_G` of it, `λ(G) ≤ 2 n w` for `n` intervals; Axler, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), proof of 3.48 and its figure, p. 98, read on the rendered page; Density in `Lᵖ` (c), 2026-10-24)
82. (continuous functions zero off a bounded set dense in `Lᵖ (R)` for every `0 < p`: a step function from `Measure/StepDense`, its tent sum, and `lp_perturb` for `|f - τ| ≤ |f - g| + B χ_G`, in place of Axler's triangle inequality, which fails for `p < 1`; `Lᵖ` of an interval `(u, v)` read as the `f` in `Lᵖ (R)` zero off it, the step function's intervals cut down to `(u, v)` first; Axler, 3.48, p. 98, for `p = 1`, and Exercise 7A.19, p. 201, for `0 < p < ∞`, read on the rendered pages; Density in `Lᵖ` (c), 2026-10-24)
83. (translates `f(· - t)` of an `f` in `Lᵖ` in `Lᵖ` with the same norm, by `∫ g(x - t) dx = ∫ g`; `‖f_s - f_t‖ₚ = ‖f - f_(t - s)‖ₚ`; `‖f - f_t‖ₚ ≤ 2 ‖f‖ₚ` for `1 ≤ p` by Minkowski's inequality; Axler, *Measure, Integration & Real Analysis* (2020, author's PDF of 12 June 2026), Exercise 7A.23(a), p. 201, read in the extracted text; Density in `Lᵖ` (d), 2026-10-24)
84. (for `g` continuous and zero off `[-M, M]`, Heine–Cantor on `[-L - 1, L + 1]`, `L = |M| + 1`, gives `|g - g_h| ≤ η χ_[-L, L)` for `|h| < min(δ, 1)`, so `‖g - g_h‖ₚ → 0` for every `0 < p`; for `f` in `Lᵖ`, `1 ≤ p`, a `g` within `ε/3` from `Measure/ContinuousDense` and Minkowski's inequality; `t ↦ ‖f - f_t‖ₚ` bounded by `2 ‖f‖ₚ` and uniformly continuous, `|N(s) - N(t)| ≤ ‖f - f_(s - t)‖ₚ`; Axler, Exercise 7A.23(a), p. 201, read in the extracted text; Density in `Lᵖ` (d), 2026-10-24)
85. (algebras of sets as a class over an explicit family, as `PiLambda`'s systems are, with an instance for each σ-algebra; pre-measures, restated: `μ₀ ∅ = 0` in place of finite additivity, as Tao's Exercise 1.7.4 (i) allows, so finite additivity, monotonicity and countable subadditivity inside the algebra are proved; Tao, *An Introduction to Measure Theory* (AMS GSM 126, 2011, author's preliminary version), Definition 1.7.7, p. 185)
86. (the Hahn–Kolmogorov theorem: the infimum over covers by members of the algebra, as the `sup_set` of its lower bounds, an outer measure under countable choice, equal to `μ₀` on the algebra, which it makes Carathéodory measurable, so a measure on the σ-algebra the algebra generates; Tao, Theorem 1.7.8, p. 185, proof pp. 186–187)
87. (uniqueness for a pre-measure exhausted by members of finite measure: any measure agreeing with `μ₀` on the algebra is below the extension, and agrees with it on each part of the disjoint differences of the exhaustion, without Dynkin's theorem; Tao, Exercise 1.7.7, p. 187)
