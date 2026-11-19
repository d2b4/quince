# Original

No upstream proof. `Reals/Axioms.v` followed, until 2026-11-18 when
it became a re-export of the Dedekind cuts (`Reals/Dedekind.v`), the shape of Rocq Stdlib's
`Raxioms.v` (an Archimedean ordered field declared axiomatically) but is
written fresh against Coq-HoTT, its operations registered as instances
of the `Hierarchy` classes and, since 2026-10-17, its laws one axiom
`IsArchimedeanField R` of `Hierarchy/OrderedRing`; `Ring.v`, `Order.v`, `Inequalities.v` and
`Pow.v` are new; `OrderTheory/GaloisConnection.v` and `ClosureOperator.v`
(2026-10-17) are original over `Hierarchy/Orders`, with Mathlib's
statement lists; `Sum.v` (2026-10-17) is the Stdlib-named facade over
`Hierarchy/RangeSum`; `Combinatorics/Permutation.v` (2026-10-17) is
the permutation relation on the kernel's lists, with Rocq Stdlib's
`Sorting.Permutation` as statement list only. `Hierarchy/Power.v`,
`Combinatorics/Binomial.v` and `Counting.v` (2026-10-17) are powers on
the hierarchy, the binomial theorem and the bridge from the kernel's
`fcard` to Quince's sums, with Mathlib's statement shapes; `Reals/Pow.v`
became a facade over `Power.v` the same day. `Reals/MinMax.v`, `Abs.v`,
`AbsTriangle.v` and `Dist.v` (2026-10-17) are the maximum, minimum,
absolute value and distance on the axiomatic reals, with Rocq Stdlib's
`Rbasic_fun.v` and `Rfunctions.v` as statement lists only;
`Reals/Archimedean.v` and `Analysis/Sequences.v`, `LimitAlgebra.v`,
`LimitOrder.v` (2026-10-17) are convergent sequences and the algebra,
order and Archimedean limits, with Stdlib's `Rseries.v`, `SeqProp.v`
and `Rlimit.v` as statement lists only and the truncated existential
in place of `exists`; `Analysis/Series.v`, `PowLimit.v` and
`GeometricSeries.v` (2026-10-17) are series, the vanishing of powers
below one and the geometric series, with Stdlib's `Rfunctions.v`,
`PartSum.v` and `Rseries.v` as statement lists only;
`Analysis/FunctionLimits.v` and `Continuity.v` (2026-10-17) are limits
of functions at a point and continuity, with Stdlib's `Rlimit.v` and
`Ranalysis1.v` as statement lists only; `Analysis/Derivatives.v` and
`ChainRule.v` (2026-10-17) are derivatives at a point, with Stdlib's
`Ranalysis1.v`, `Ranalysis2.v` and `Rderiv.v` as statement lists
only; `Analysis/CauchyComplete.v` and `MonotoneConvergence.v`
(2026-10-17) are Cauchy completeness and monotone convergence from the
completeness axiom, with Stdlib's `Rseries.v`, `SeqProp.v` and
`Rcomplete.v` as statement lists only; `Analysis/IntervalCover.v` and
`ExtremeValue.v` (2026-10-17) are bounds and extreme values on closed
intervals, with Stdlib's `Rtopology.v` and `Ranalysis1.v` as statement
lists only; `Analysis/Rolle.v` and `MeanValue.v` (2026-10-17) are
Rolle's theorem, the mean value theorem and monotonicity, with Stdlib's
`Ranalysis1.v` and `MVT.v` as statement lists only. `Analysis/ExpDerivative.v` and
`LnDerivative.v` (2026-10-17) are the derivatives and continuity of
the stubbed `exp` and `ln`, from the stub axioms alone, with Stdlib's
`Exp_prop.v` and `Rpower.v` (rocq-stdlib 9.1.0) as statement lists
only; Stdlib's proofs go through power series and the inverse-function
rule, Quince's through a quadratic bound on the error. `Analysis/UniformContinuity.v` (2026-10-17) is
Heine-Cantor on [a, b] under `ExcludedMiddle`, with Stdlib's
`Rtopology.v` and `RiemannInt.v` (`Heine_cor2`) as statement lists
only; Stdlib goes through compactness of [a, b], Quince through the
supremum argument of `IntervalCover.v`. `Analysis/DarbouxSums.v`,
`Integral.v` and `IntegralContinuous.v` (2026-10-17) are the Darboux
integral on [a, b] and the integrability of continuous functions, with
Stdlib's `RiemannInt.v` as a statement list only; Stdlib integrates by
step functions over either order of the endpoints, Quince by Darboux
sums with `a ≤ b`. `Analysis/DarbouxAlgebra.v`, `DarbouxPlus.v`,
`IntegralLinear.v` and `IntegralAdditive.v` (2026-10-17) are the
linearity, monotonicity, bounds and additivity of that integral, with
the same Stdlib file as a statement list only. `Analysis/IntegralDerivative.v`,
`Primitive.v` and `FTC.v` (2026-10-17) are the two forms of the
fundamental theorem of calculus, with the same Stdlib file as a
statement list only; Stdlib's `FTC_Riemann` asks for a continuously
differentiable function, Quince's for a derivative on [a, b] and an
integrable `f`. `Analysis/Improper.v`, `ImproperComparison.v`,
`ImproperLine.v` and `ImproperExp.v` (2026-10-17) are improper
integrals over half-lines and the line; Rocq Stdlib has none, so they
have no statement list. `Analysis/IntermediateValue.v` and
`MonotoneInverse.v` (2026-10-18) are the intermediate value theorem and
the continuous inverse of a continuous strictly increasing function,
with Stdlib's `Rsqrt_def.v` (`IVT`) and `Ranalysis5.v` as statement
lists only; Stdlib bisects, Quince takes the least upper bound, and
neither file needs `ExcludedMiddle`. `Analysis/IntegrationRules.v`
(2026-10-18) is integration by parts and by substitution, with Stdlib's
`RiemannInt.v` and `NewtonInt.v` as statement lists only.
`Analysis/TaylorPoly.v` and `Taylor.v` (2026-10-18) are Taylor
polynomials and the Lagrange remainder, with Spivak's *Calculus* as the
statement list only. `Analysis/AbsoluteSeries.v`, `RatioTest.v`,
`Radius.v` and `CauchyProduct.v` (2026-10-18) are absolute
convergence, the ratio test, the radius of convergence and Mertens'
theorem, with Stdlib's `Rseries.v`, `PartSum.v`, `Alembert.v`,
`PSeries_reg.v` and `Cauchy_prod.v` as statement lists only; Stdlib
proves the Cauchy product for two absolutely convergent series, Quince
for one. `Analysis/UniformConvergence.v`, `UniformDerivative.v`,
`PowerSeriesTerms.v` and `PowerSeries.v` (2026-10-18) are uniform
convergence, the M-test, the derivative of a uniform limit and the
continuity and termwise derivative of power series, with Stdlib's
`PSeries_reg.v` as a statement list only; Stdlib's
`derivable_pt_lim_CVU` (in `Ranalysis5.v`) asks for a continuous
limit derivative, Quince's does not. `Analysis/ExpSeries.v`, `ExpBinomial.v` and `ExpModel.v`
(2026-10-18) are the exponential series and its proof of the four
`Analysis/Exp` axioms, with Stdlib's `Exp_prop.v` as a statement list
only. `Analysis/LnModel.v` (2026-10-18) is its inverse by the
intermediate value theorem, a model of the two `Analysis/Ln` axioms, with
Stdlib's `Rpower.v` as a statement list only. `Analysis/ParamCover.v`,
`ParamContinuity.v` and `ParamDerivative.v` (2026-10-18) are parametric
integrals, original, with Spivak's *Calculus* as a statement list only. `Analysis/LipschitzIntegrable.v`,
`Pi.v`, `JointContinuity.v`, `GaussianDerivative.v` and `Gaussian.v`
(2026-10-18) are original; the proof of the Gaussian integral by
differentiation under the integral sign follows the outline of K.
Conrad's expository note "The Gaussian integral", cited for the idea
only, nothing copied. `Combinatorics/FinSumPermute.v`, `FiniteSum.v`
and `Probability/FiniteSpace.v`, `Conditional.v`, `Expectation.v`
(2026-10-18) are original, with Mathlib's probability mass functions as
statement shapes only. `Probability/Markov.v`, `BinomialMoments.v`
and `WeakLaw.v` (2026-10-18) are original, with standard statements;
the binomial moments are re-proved by the recursion in the number of
trials, not taken from the StatsBook binomial files.
`Analysis/IntegralPiecewise.v`, `ExpPolyDecay.v`, `ImproperPiecewise.v`
and `Probability/Density.v`, `UniformDensity.v`,
`ExponentialDensity.v` (2026-10-18) are original, with textbook
statements. `Analysis/ImproperAlgebra.v` and `Probability/DiffEntropy.v`
(2026-10-18) are original, with Cover and Thomas, *Elements of
Information Theory*, chapter 8, as a statement list only. `Analysis/ImproperSubstitution.v`, `GaussianTail.v` and
`Probability/NormalDensity.v`, `NormalEntropy.v` (2026-10-18) are
original, with the same statement list for the normal entropy. `Probability/DensityKL.v` (2026-10-18) is original, with the same
statement list. `Probability/FiniteSelection.v`, `Independence.v`,
`IndependentComplements.v`, `UnionBound.v` and `BorelCantelli.v`
(2026-10-18) are original, with Durrett, *Probability: Theory and
Examples*, sections 1.1, 2.1 and 2.3, as a statement list only;
FormalML was not read. `Analysis/` (2026-10-17) stubs the exponential and the
logarithm with six axioms, the textbook properties from which Rocq
Stdlib's Exp_prop.v, Rpower.v and R_sqrt.v derive the identities the
statistics line uses; the lemma names follow Stdlib's, nothing is
copied, and `sqrt`, `pow` and `Rpower` are definitions.
`Experiments/SpecEquiv.v` is a demonstration written for the HoTT
experiment. `Reals/Construction/` (three files, 311 lines) was an
unfinished attempt at constructive rationals on Coq-HoTT's
`natpair_integers` and `field_of_fractions`, with two axioms; it was
retired on 2026-10-17 when `Numbers/Rationals*` landed the rationals
as a decidable ordered field on the kernel's quotient with no axiom.
`Numbers/IntSign.v`, `RationalsOrder.v` and `RationalsOrderedField.v`
are original: the fraction order a/b ≤ c/d iff a*d ≤ c*b follows the
`Zle` pattern of Coq-HoTT's `natpair_integers`, the statement list is
`Hierarchy/OrderedRing`, and every law is lifted from fractions
through a Boolean encoding so that no Funext is assumed.

`NumberTheory/` (2026-10-18) starts with the integers' divisibility,
gcd and Bézout: `Algebra/Divisibility.v` gives the laws of the
existing `multiples_of` in a commutative ring, and the four
`NumberTheory/Int*` files reach the kernel's `Spaces.Nat.Division`
(`NatDivides`, `nat_gcd`, `nat_bezout`, imported and not re-proved)
through the natural absolute value, with Rocq Stdlib 9.1.0
`ZArith.Znumtheory` as the statement list only. The primes row
(`PrimeDivides`, `PrimeFactorization`, with `Combinatorics/InfinitePrimes`
and `PermutationCons`) uses the kernel's `IsPrime`, `Prime`,
`nat_divides_prime_l`, `exists_prime_divisor` and `prime_factorization`
the same way, and proves the uniqueness the kernel leaves open.
`IntMod`, `IntModUnits` and `IntModField` are the integers modulo `n`
over section 9's `QuotientRing`, with Mathlib's `ZMod` as the statement
list only; `IntResidue`, `IntModFinite`, `Totient`, `Euler` and
`Algebra/FiniteAbelianPower` give Euler's and Fermat's theorems by the
product of a finite abelian group, not through Lagrange's theorem, so
no Univalence is assumed. Wilson's theorem (`Combinatorics/ListNoDup`,
`Algebra/InversePairs`, `Algebra/WilsonField`, `WilsonResidues`, `Wilson`) is Gauss's pairing
proof over lists, with Mathlib's `ZMod.wilsons_lemma` as the statement
only. The Chinese remainder theorem for the integers (`IntCRT`,
`IntModCRT`) specialises section 9's `ChineseRemainder`; its round
trips are checked on least residues, so no Univalence is assumed.

`LinearAlgebra/` (2026-10-18) starts on section 9's free modules and
matrices: vectors over a field are `fvec`, with no second type.
`VectorSpace` gives the span as the image of the combination map,
linear independence, the standard basis and cancellation of a non-zero
scalar; `LinearMap` gives the equivalence of matrices with linear maps
and invertibility, over any commutative ring. Coq-HoTT's
`Algebra.Rings.Vector` and `Matrix` (commit `fd312335`) and UniMath's
`Algebra.Matrix` (commit `5ed6c6b7`) were read for coverage; neither
states the span, independence or the correspondence with maps, so the
files are original, with Mathlib's statements as the list only.

The rows are in one file per group of top-level directories:

- `Original-Foundations.md`: hierarchy, numbers, reals, order theory, combinatorics, number theory and experiments.
- `Original-Analysis.md`: analysis.
- `Original-Measure.md`: measure theory.
- `Original-Probability.md`: probability and statistics.
- `Original-Algebra.md`: algebra, linear algebra, tensors and topology.
- `Original-Optimization.md`: optimisation and Markov decision processes.
- `Original-Logic.md`: logic (since 2026-10-30).
