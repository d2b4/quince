# Concept map

The library's table of contents, written ahead of its content. Each
node is a subject Quince intends to cover, with its state, the
`theories/` directory it lands in, and the sources it draws on. Work is
chosen by walking this map; see
[process/selecting-sources.md](process/selecting-sources.md).

States: **present** (the node's files exist and follow the standards),
**partial** (some files exist), **defect** (files exist but violate a
standard and must be refounded before the node grows), **absent**.
Order within a section is the intended build order; later nodes depend
on earlier ones.

A node whose sources begin with "original" has no upstream proof. Its
statement list comes from the reference it names, which need not be
checked out: a session writes the statements from that reference and
proves them fresh, as the HoTT Book rows of section 2 did. Such a node is
not blocked for want of a checkout.

A row naming FormalML is re-proved: FormalML's proofs are classical and
built on Coquelicot, so a session restates them over Quince's reals and
hierarchy, with `ExcludedMiddle` as a section hypothesis where they need
it. Its license gate and ledger section are done by the first batch
that reads it.

A row's Sources cell names the node's upstream sources and the Quince
files it landed in. It does not list declarations: the files hold them,
and the ledger records each file's origin. Planning reads this map
often, so a row stays short enough to compare with its neighbours.

Last revised 2026-10-18. Revise the map when a node changes state, not
on a schedule: update this date and the node's row. The batch's commit
message records what changed.

## 0. Kernel (imported, not built)

Coq-HoTT `Basics`, `Types`, `Truncations`, `HIT`, `Colimits`,
`Modalities`, `Universes`, `Spaces`. The line is
[standards/kernel.md](standards/kernel.md). Nothing to fill.

## 1. Hierarchy (`theories/Hierarchy/`)

| Node | State | Sources |
| --- | --- | --- |
| Operation classes and notations: `Le`, `Lt`, `Meet`, `Join`, `Top`, `Bot`, `Plus`, `Mult`, `Zero`, `One`, `Neg`, `Inv`, `Apart` | present | Quince `Hierarchy/Operations`, `Notations`; re-proved from Coq-HoTT `Classes.interfaces.canonical_names`, with Mathlib's `Order` and `Algebra` names where they differ |
| Order predicates: `IsPreOrder`, `IsPartialOrder`, `IsTotalOrder`, `IsStrictOrder`, apartness | present | Quince `Hierarchy/Orders`, `Apartness`; re-proved from Coq-HoTT `Classes.interfaces.orders`, `abstract_algebra`. `OrderTheory/PartialOrder` refounded on `IsPartialOrder` since 2026-10-17 |
| Semilattice and lattice predicates through Boolean and Heyting | present | Quince `Hierarchy/Lattice`, `LatticeOrder`, `BoundedLattice`, `Complement`, `DistributiveLattice`, `BooleanAlgebra`, `Exponential`, `Heyting`, with `HPropLattice` as the second instance; from UniMath `OrderTheory.Lattice.*` in the shape of Coq-HoTT `Classes.interfaces.abstract_algebra` |
| Algebra predicates: semigroup, monoid, group, abelian group, semiring, ring, commutative ring, integral domain, field, decidable field | present | Quince `Hierarchy/Monoid` (over explicit operations), `Ring`, `Field`; re-proved from Coq-HoTT `Classes.interfaces.abstract_algebra`, with Mathlib's noncommutative semiring and ring and its zero-product law; `Classes.theory.*` and UniMath `Algebra.*` remain sources for the theory of each |
| Ordered algebra: ordered ring, ordered field, Archimedean field | present | Quince `Hierarchy/OrderedRing` (the ordered field with decidable trichotomy), with `Reals/Axioms` as the instance; re-proved from Coq-HoTT `Classes.interfaces.orders` in Mathlib's shape. The constructive ordered field of HoTT Book chapter 11 is `Hierarchy/ConstructiveOrderedField` since 2026-10-18, with these ordered fields as instances (`DecidablePseudoOrder`) |
| Structure records derived from the predicates, one per structure | present | Quince `Hierarchy/OrderStructures`, `AlgebraStructures`; mechanical from the rows above |

## 2. Numbers (`theories/Numbers/`)

| Node | State | Sources |
| --- | --- | --- |
| Natural numbers as the initial semiring; order, distance, bounded search | present | Quince `Numbers/Nat`, `Combinatorics/BoundedSearch`; re-proved from Coq-HoTT `Classes.implementations.peano_naturals`, `Classes.theory.naturals` |
| Integers; ring and order | present | Quince `Numbers/Int` (the kernel's `Spaces.Int`), `IntOrder`; statement list from Coq-HoTT `Classes.implementations.natpair_integers`, whose quotient of pairs the kernel's type replaces |
| Rationals (a): a ring tactic for the integers, so the quotient-respect proofs of (b) and (c) are mechanical | present | Quince `Numbers/IntRing` (axiom-free, through a Prop-valued equality decided by cases; `Reals/Ring` made axiom-free the same way); Rocq Stdlib `Ring` through the allow-list |
| Rationals (b): Q as a quotient of pairs of integers; ring and decidable field | present | Quince `Numbers/Rationals` (over the kernel's `Colimits.Quotient`), `RationalsRing`, `RationalsField` (decidable paths without univalence; a field and integral domain under Funext); re-proved from Coq-HoTT `Classes.implementations.field_of_fractions` |
| Rationals (c): the order on Q, total and compatible with the field; retire `Reals/Construction/` | present | Quince `Numbers/RationalsOrder` (decidable by computation), `RationalsOrderedField`, `IntSign`; no axiom, no Funext. `Reals/Construction/` retired 2026-10-17; nothing in `theories/` imports above the kernel line |
| Reals, axiomatic: Archimedean ordered field | present | Quince `Reals/Axioms` (one structure axiom `IsArchimedeanField R` over section 1, the laws of Rocq Stdlib's `Raxioms` projected from it), `Ring`, `Order` |
| Reals, constructed (a): two-sided Dedekind cuts over `Numbers/Rationals` and their equality; the cuts live one universe above their predicates, with no resizing | present | Quince `Numbers/RationalsTactic`, `Numbers/Cuts`; HoTT Book section 11.2, statements only, proofs written fresh; decided 2026-10-17: a model of `Reals/Axioms`, not a replacement, so `R` stays an axiom and nothing downstream changes; no Cauchy higher inductive-inductive type, no private inductive, no UniMath port |
| Reals, constructed (b1): the additive group of cuts: addition, negation, zero, commutativity, associativity, unit, inverses | present | Quince `Numbers/RationalsArchimedean`, `CutsApprox`, `CutsAdd`, `CutsAddLaws`; HoTT Book section 11.2, statements only |
| Reals, constructed (b2a): multiplication of cuts is a cut and is commutative | present | Quince `Numbers/RationalsMinMax`, `QIntervals`, `CutsBox`, `CutsBoxDecide` (locatedness through narrow boxes), `CutsMult`; HoTT Book section 11.2, statements only |
| Reals, constructed (b2b): the unit, associativity and distributivity of multiplication | present | Quince `Numbers/CutsSep`, `CutsMultLaws`; HoTT Book section 11.2, statements only |
| Reals, constructed (c): the order on cuts and the Archimedean property | present | Quince `Numbers/CutsOrder`, `CutsOrderAlg`; HoTT Book section 11.2, statements only |
| Reals, constructed (d1): the reciprocal of a positive cut, and the product with it is one | present | Quince `Numbers/CutsInv`, `CutsInvLaw` (constructive); HoTT Book section 11.2, statements only |
| Reals, constructed (d2): the field, and the cuts an `IsArchimedeanField` instance under a section hypothesis `ExcludedMiddle` (`Reals/Axioms` is classical: `IsOrderedField` carries decidable trichotomy) | present | Quince `Numbers/CutsRing`, `CutsField` (under `ExcludedMiddle` and `Univalence` as section hypotheses); HoTT Book section 11.2; the kernel's `ExcludedMiddle`, never a global axiom; needs (d1). The constructive ordered field over an apartness stays a later refinement |
| Reals, constructed (e): completeness of the cuts, discharging the axiom of `Reals/Completeness` in the model | present | Quince `Numbers/CutsComplete` (under `ExcludedMiddle`); HoTT Book section 11.2; needs (d) |
| Ring and field tactic bridge | present | Quince `Reals/Ring` (axiom-free since 2026-10-17: the Prop-valued equality has its carrier as a parameter, so it eliminates into paths); Stdlib `Ring`, `Field` through the allow-list |
| Linear arithmetic (a): the rationals into any ordered field: `of_Q` an injective, order-preserving and order-reflecting ring map, agreeing with `of_nat` and `of_int` | present | Quince `Numbers/OfInt`, `OfQ`, `OfQOrder`, over `Hierarchy/OrderedField` and `Numbers/DecFieldTactic`; original, Coq-HoTT `Classes.theory.rationals`, `Classes.orders.fields` for the statement list only |
| Linear arithmetic (b): linear forms: a reified syntax of linear terms with rational coefficients, its denotation in an ordered field, normalisation to a coefficient list, and soundness of normalisation | present | Quince `Numbers/LinearForm`, `LinearTerm`; original, Rocq Stdlib `micromega/RingMicromega`, `EnvRing` for the shape only |
| Linear arithmetic (c): Fourier-Motzkin elimination on systems of linear forms, computed in Gallina over `Q`, sound: a refutation it finds is a non-negative combination of the hypotheses that denotes `0 < 0` | present | Quince `Numbers/LinearConstraint`, `FourierMotzkin`; soundness only, no completeness; original, Rocq Stdlib `micromega/Fourier`, `RingMicromega` for the certificate idea only |
| Linear arithmetic (d): the tactic: Ltac reification of the goal and hypotheses over any `IsOrderedField`, negation of the goal, a call to (c); tested by re-proving ten lemmas of `Reals/Order` and `Reals/Inequalities` with it | present | Quince `Numbers/LinarithSound`, `Linarith`, `LinarithTests` (lemmas of `Reals/Inequalities` restated over any ordered field, since `Numbers/` may not import `Reals/`); inverses of atom-free terms read as constants since 2026-10-18, when `Analysis/` began to call it; the coefficients reduced after each elimination step since the same day (`Numbers/RationalsReduce`), since unreduced quarters made three hypotheses take over 6 GB; original, Rocq Stdlib `Lra` for the user interface only; no plugin |

## 3. Order theory and domains (`theories/OrderTheory/`)

| Node | State | Sources |
| --- | --- | --- |
| Preorders, partial orders, monotone maps, lifts, quotients, sums | present | UniMath `OrderTheory.Preorders`, `OrderTheory.Posets.*`; the `PartialOrder` record carries section 1's `IsPartialOrder` |
| Directed sets, DCPOs, pointed DCPOs, Scott-continuous maps | present | UniMath `OrderTheory.DCPOs.Core.*`; TypeTopology `DomainTheory` is the origin of this material; the `DCPO` record carries section 1's `IsPartialOrder` |
| DCPO constructions: products, sums, exponentials, equalizers, sub-DCPOs, lifts | present | UniMath `OrderTheory.DCPOs.Examples.*` |
| Scott topology, way-below, bases, continuous and algebraic DCPOs | present | UniMath `OrderTheory.DCPOs.Core.*`, `Basis.*` |
| Fixpoint theorems: least fixpoint, Pataraia | present | UniMath `OrderTheory.DCPOs.FixpointTheorems.*` |
| Sharp and maximal elements, Hausdorff separation, intrinsic apartness | present | UniMath `OrderTheory.DCPOs.Elements.*` |
| Galois connections, closure operators | present | Quince `OrderTheory/GaloisConnection`, `ClosureOperator`; original, shapes from Mathlib `Order.GaloisConnection`, `Order.Closure`; UniMath `OrderTheory.Posets` has neither |
| Complete lattices, Knaster-Tarski | present | Quince `Hierarchy/CompleteLattice` (an `HProp` under Univalence), `OrderTheory/KnasterTarski`; re-proved from UniMath `OrderTheory.Lattice.CompleteHeyting`, fixpoints original with Mathlib `Order.FixedPoints` shapes |
| Well-founded relations; ordinals as a set: extensionality, order isomorphisms, simulations | present | Quince `OrderTheory/WellFounded`, `Ordinal` (paths under Univalence), `Simulation`; re-proved from Coq-HoTT `Sets.Ordinals`; HoTT Book section 10.3 |
| The ordinal of ordinals: initial segments, `<` on `Ordinal`, successor, limit | present | Quince `OrderTheory/InitialSegment`, `OrdinalOfOrdinals` (under Univalence), `OrdinalSuccessor`, `OrdinalLimit` (the limit as the kernel's set quotient); re-proved from Coq-HoTT `Sets.Ordinals` without its `PropResizing`, the relation of an ordinal constrained to its carrier's universe; HoTT Book section 10.3 |

## 4. Combinatorics (`theories/Combinatorics/`)

| Node | State | Sources |
| --- | --- | --- |
| Graph paths, equivalence-relation closure | present | UniMath `Combinatorics.GraphPaths`, `Equivalence_Relations` |
| Option type, decidable sets, bounded search | present | UniMath `Combinatorics.Maybe`, `DecSet`, `BoundedSearch` |
| Lists: induction, maps, folds, membership, permutations | present | Kernel `Spaces.List` (imported, not re-proved), Quince `Combinatorics/Permutation`; original, statement list of Rocq Stdlib `Lists.Permutation`; UniMath `Combinatorics.Lists` is vector-encoded and has no permutations, not followed |
| Finite sums and products over lists and finite types | present | Quince `Hierarchy/RangeSum`, `Combinatorics/ListSum`, `Reals/Sum` (Stdlib `PartSum` names for the StatProofBook route); shapes from Mathlib `Algebra.BigOperators`; UniMath `Combinatorics.FiniteSequences` builds on `stn` and was not followed |
| Finite types, cardinality, counting | present | Kernel `Spaces.Finite`, `Spaces.Nat.Factorial`, `Spaces.Nat.Binomial` (imported, not re-proved); Quince `Hierarchy/Power` (`Reals/Pow` its facade at `R`), `Combinatorics/Binomial`, `Counting`; original, shapes from Mathlib; UniMath `Combinatorics.StandardFiniteSets` is covered by the kernel's `Fin` and not followed |
| Graphs: graphs as types of vertices and edges, morphisms of graphs, metric trees | present | Quince `Combinatorics/Graph`, `MetricTree`, `Numbers/NatTree`; UniMath `Combinatorics.Graph`, `MetricTree` (the latter over `Numbers/Nat`'s distance) |
| Kuratowski-finite types and subtypes, and their closure properties | present | Quince `Combinatorics/FinArith`, `KFiniteTypes`, `KFiniteDecidable`, `KFiniteSubtypes`; UniMath `Combinatorics.KFiniteTypes`, `KFiniteSubtypes` |

## 5. Analysis (`theories/Analysis/`)

| Node | State | Sources |
| --- | --- | --- |
| Transcendental functions as axiomatic stubs: `exp`, `ln`, `sqrt`, `pow`, with the identities the statistics line needs | present | Quince `Analysis/Exp` (four axioms), `Ln` (two), `Rpower` and `Sqrt` (defined from them), `Reals/Pow` and `Reals/Inequalities`; Rocq Stdlib `Exp_prop`, `Rpower`, `R_sqrt` gave the statement list |
| Absolute value, maximum and minimum on the reals; the distance | present | Quince `Reals/MinMax`, `Abs`, `AbsTriangle`, `Dist`; original over `Reals/Axioms`, Rocq Stdlib `Rbasic_fun`, `Rfunctions` for the statement list only |
| Sequences and limits: convergence, uniqueness, the algebra of limits, order and squeeze, the Archimedean limit of 1/n | present | Quince `Analysis/Sequences` (limits with a truncated existential), `LimitAlgebra`, `LimitOrder`, `Reals/Archimedean`; original, Rocq Stdlib `Rseries`, `SeqProp`, `Rlimit` for the statement list only |
| Series: convergence of partial sums over `Reals/Sum`, linearity, the geometric series, comparison | present | Quince `Analysis/Series`, `PowLimit`, `GeometricSeries`; original, Rocq Stdlib `Rfunctions`, `PartSum`, `Rseries` for the statement list only. The comparison test for convergence belongs to the completeness row below |
| Completeness: least upper bounds, monotone and Cauchy convergence | present | Quince `Reals/Completeness` (the tenth axiom of `R`, Stdlib `Raxioms.completeness` in shape), `Analysis/CauchyComplete` (constructive), `MonotoneConvergence` (under `ExcludedMiddle`) |
| Limits of functions at a point and continuity: punctured neighbourhoods, the algebra of limits, uniqueness, continuity, composition, sequential continuity | present | Quince `Analysis/FunctionLimits`, `Continuity` (original; Stdlib `Rlimit`, `Ranalysis1` statement lists, the truncated existential in place of `exists`) |
| Derivatives: the difference-quotient limit and the algebra of derivatives (constants, identity, sums, scalars, products, the chain rule, powers) | present | Quince `Analysis/Derivatives`, `ChainRule` (original; Stdlib `Ranalysis1`, `Ranalysis2`, `Rderiv` statement lists; the chain rule through the Caratheodory slope) |
| Extreme values: a function continuous on [a, b] is bounded there and attains its maximum and minimum | present | Quince `Analysis/IntervalCover`, `ExtremeValue` (under `ExcludedMiddle`); Stdlib `Rtopology`, `Ranalysis1` statement lists |
| Rolle, the mean value theorem, monotonicity from the sign of the derivative | present | Quince `Analysis/Rolle`, `MeanValue` (under `ExcludedMiddle`); Stdlib `Rolle`, `MVT` statement lists |
| Derivatives of `exp` and `ln` from the stub axioms: continuity of `exp`, `exp' = exp` by squeezing `exp h - 1` between `h` and `h / (1 - h)` (from `exp_ineq1_le` at `h` and `-h`), continuity of `ln` and `ln' x = 1 / x` for `x > 0` | present | Quince `Analysis/ExpDerivative`, `LnDerivative` (by a quadratic error bound), over `Exp`, `Ln`, `ChainRule`; original, Rocq Stdlib `Exp_prop`, `Rpower` for the statement list only; no new axiom |
| Integration (a): uniform continuity on [a, b] (Heine-Cantor) | present | Quince `Analysis/UniformContinuity` (under `ExcludedMiddle`), over `ExtremeValue`; original, Rocq Stdlib `Rtopology`, `RiemannInt` for the statement list only |
| Integration (b): Darboux sums over partitions of [a, b], the integral by `Reals/Completeness` where lower and upper sums come together; continuous functions are integrable | present | Quince `Analysis/DarbouxSums` (without common refinements), `Integral` (the Darboux criterion), `IntegralContinuous` (under `ExcludedMiddle`); original, Rocq Stdlib `RiemannInt` for the statement list only (Stdlib integrates by step functions); `[a, b]` with `a ≤ b` only |
| Integration (c): linearity, monotonicity, bounds by the minimum and maximum, additivity over adjacent intervals | present | Quince `Analysis/DarbouxAlgebra`, `DarbouxPlus`, `IntegralLinear`, `IntegralAdditive`; original, Rocq Stdlib `RiemannInt` for the statement list only |
| Integration (d): the fundamental theorem of calculus in both forms: `fun x => integral a x f` has derivative `f x` for continuous `f`, and the integral of `f'` over [a, b] is `f b - f a` | present | Quince `Analysis/IntegralDerivative`, `Primitive`, `FTC` (the last two under `ExcludedMiddle`); original, Rocq Stdlib `RiemannInt` for the statement list only |
| Integration (e): improper integrals over [a, ∞) and over the whole line as limits of integrals over [a, b]; comparison; the integral of `exp (- λ x)` over [0, ∞) | present | Quince `Analysis/Improper`, `ImproperComparison`, `ImproperLine`, `ImproperExp` (comparison and the exponential under `ExcludedMiddle`); original; Rocq Stdlib has no improper integral |
| The intermediate value theorem; a continuous strictly monotone function on an interval has a continuous inverse | present | Quince `Analysis/IntermediateValue`, `MonotoneInverse`; original, without `ExcludedMiddle` (completeness gives the point, the order is decidable); Rocq Stdlib `Rsqrt_def`, `Ranalysis5` for the statement list only |
| Integration (f): integration by parts and substitution, for continuous integrands and continuously differentiable maps on [a, b] | present | Quince `Analysis/IntegrationRules` (under `ExcludedMiddle`); original, Rocq Stdlib `RiemannInt`, `NewtonInt` for the statement list only |
| Higher derivatives and Taylor's theorem with the Lagrange remainder | present | Quince `Analysis/TaylorPoly`, `Taylor` (under `ExcludedMiddle`); original; Spivak, *Calculus*, the chapter on Taylor polynomials, for the statement list |
| Power series (a): absolute convergence, the ratio test, the radius of convergence, the Cauchy product | present | Quince `Analysis/AbsoluteSeries`, `RatioTest`, `Radius` (partly under `ExcludedMiddle`), `CauchyProduct` (Mertens' theorem); original; Rocq Stdlib `Alembert`, `Cauchy_prod`, `PSeries_reg` for the statement list only |
| Power series (b): continuity and termwise differentiation inside the radius of convergence | present | Quince `Analysis/UniformConvergence`, `UniformDerivative` (under `ExcludedMiddle`), `PowerSeriesTerms`, `PowerSeries`; original, Rocq Stdlib `PSeries_reg` for the statement list only |
| The exponential as a power series: the series satisfies the four `Analysis/Exp` axioms, stated as one record matching them field by field. A model, as the cuts are for `Reals/Axioms`; retiring the axioms is a separate decision, recorded in the backlog when this lands | present | Quince `Analysis/ExpSeries`, `ExpBinomial`, `ExpModel`; no `ExcludedMiddle`; original, Rocq Stdlib `Exp_prop` for the statement list only; retiring the axioms is a backlog line |
| The logarithm as the inverse of the series exponential satisfies the two `Analysis/Ln` axioms, as one record | present | Quince `Analysis/LnModel`; no `ExcludedMiddle`; original, Rocq Stdlib `Rpower` for the statement list only |
| Parametric integrals: uniform continuity on a rectangle; continuity and differentiation under the integral sign | present | Quince `Analysis/ParamCover`, `ParamContinuity`, `ParamDerivative`; all under `ExcludedMiddle`; original, Spivak, *Calculus*, for the statement list |
| π and the Gaussian integral: `π` defined as `4 ∫₀¹ 1 / (1 + x²)`, and `∫ exp (- x²)` over the line equal to `sqrt π`, by differentiating `(∫₀ᵗ exp (- x²))² + ∫₀¹ exp (- t² (1 + x²)) / (1 + x²)` in `t` | present | Quince `Analysis/LipschitzIntegrable`, `Pi` (without `ExcludedMiddle`), `JointContinuity`, `GaussianDerivative`, `Gaussian` (under `ExcludedMiddle`, over the `Exp` stub); original, K. Conrad, "The Gaussian integral", for the proof by differentiation under the integral sign |
| Calculus on `R`ⁿ (a): vectors as section 11's `fvec` over `R`; partial and directional derivatives; the derivative as a linear map, with a remainder small against the Euclidean norm; a differentiable map has its partials and is continuous | present | Quince `Analysis/VectorBounds`, `FrechetDerivative`, `DirectionalDerivative`; the remainder bound on squared norms, so no square root; no `ExcludedMiddle`; `Analysis/` imports `Combinatorics/`, `Algebra/` and `LinearAlgebra/` since 2026-10-18; original, Spivak, *Calculus on Manifolds*, chapter 2, for the statements |
| Calculus on `R`ⁿ (b): the gradient as the vector of partials, the multivariable chain rule, maps with continuous partials differentiable | present | Quince `Analysis/VecChainRule`, `Gradient`, `PartialIncrement`, `ContinuousPartials`; real-valued maps as maps into `fvec 1`; the chain rule and the gradient without `ExcludedMiddle`, the continuous-partials theorem under it (through the mean value theorem); original, Spivak, *Calculus on Manifolds*, chapter 2 (theorems 2-2 and 2-8), for the statements |
| Calculus on `R`ⁿ (c): second partials and the Hessian, symmetric for maps with continuous second partials; Taylor's theorem to second order; at a stationary point a positive definite Hessian gives a local minimum and a minimum gives a positive semidefinite Hessian | present | Quince `Analysis/SecondDifference`, `SecondPartials`, `LineDerivative`, `Taylor2`, `SecondOrder`; the Hessian as the rows of gradients of the partials, its symmetry from the second difference; positive definiteness as `hᵀ H h ≥ c |h|²`, the minimum strict in the quantitative form `f (x + h) ≥ f x + c |h|² / 4`; all under `ExcludedMiddle` except `LineDerivative`; original, Spivak, *Calculus on Manifolds*, chapter 2, and Apostol, *Mathematical Analysis*, chapters 12 and 13, for the statements |

## 6. Probability and statistics (`theories/StatsBook/`)

| Node | State | Sources |
| --- | --- | --- |
| Probability axioms and elementary theorems (27 files) | present | StatProofBook, through Rocq Stdlib proofs kept outside the repository |
| Expectation, variance, covariance and correlation identities, and the model-comparison identities that need only the real field (60 files) | present | Same route; the ledger's StatProofBook table lists them |
| Model evidence: log Bayes factors, log model and family evidences, posterior model probabilities under `exp` and `ln`, Bayesian model averaging; logistic regression log-odds | present | Quince `StatsBook/BmaLme`, `LbfDer`, `LbfLme`, `LfeLme`, `PmpLbf`, `PmpLme`, `LogregLonp`, `LogregPnlo`; StatProofBook P67, P137, P64, P65, P73, P66, P72, P105 through the same route, over section 5's `exp` and `ln` stubs |
| Goodness of fit and maximum log-likelihood, standard scores, the mean as the minimiser of mean squared error, method of moments for the Beta, Gamma and Wald distributions, the corrected AIC limit | present | Quince `StatsBook/FstatMll`, `RsqMll`, `SnrMll`, `CorrZ`, `MeanMse`, `BetaMome`, `GammaMome` (original, no page), `WaldMome`, `AiccAic` (as `Un_cv`); StatProofBook P443, P14, P444, P299, P469, P28, P423, P316 through the same route |
| Sample statistics over lists: sums, means and sums of squared errors over the kernel's lists; the sample mean minimises the sum of squares; Bayes' theorem over a finite partition; one-way ANOVA (OLS estimates, the partition of the sum of squares, the F-statistic in terms of OLS estimates); the variance of the OLS estimators in simple linear regression | present | Quince `Combinatorics/ListConcat`, `ListSumMap`, `ListMap2` (original list laws), `StatsBook/StatsLibList` (shared), `MeanMinimizesSse` (original, no page), `BayesTh`, `Anova1Ols`, `Anova1F`, `Anova1Fols`, `SlrOlsvar`; StatProofBook P4, P369, P370, P377, P273 through the same route; `StatsBook/` may import `Combinatorics/` since 2026-10-17 |
| Two-way ANOVA over balanced three-level data: factor, cell and grand means, the F-test for main effects, the partition of the total sum of squares | present | Quince `StatsBook/StatsLibRange` (shared), `Anova2Means`, `Anova2Pss`, `Anova2Fme`; StatProofBook P379, P372 through the same route, reproved over data indexed by `nat -> nat -> nat -> R` with `Hierarchy/RangeSum` |
| Discrete expectation over a probability mass function on {0, ..., n}; the Bernoulli and discrete uniform distributions | present | Quince `StatsBook/StatsLibPMF` (shared), `StatsLibBern` (shared), `BernPmf`, `BernMean`, `BernVar`, `DuniPmf`; StatProofBook P96, P22, P301, P140 through the same route |
| Binomial distribution: probability mass function, mean, variance and its range | present | Quince `StatsBook/StatsLibBin` (shared), `BinPmf`, `BinMean`, `BinVar`, `BinVarrange`; StatProofBook P97, P23, P302, P304 through the same route, the sum by `Combinatorics/Binomial` |
| Shannon entropy, cross-entropy and Kullback-Leibler divergence of distributions on {0, ..., n}: KL as cross-entropy minus entropy, non-negativity of entropy, Gibbs' inequality, the Bernoulli entropy and divergence, the uniform's entropy and its maximality | present | Quince `StatsBook/StatsLibEntropy` (shared), `BernEnt`, `BernKl`, `EntNonneg`, `KlEnt`, `KlNonneg`, `DuniEnt`, `DuniMaxent`; StatProofBook P334, P419, P57, P113, P117, P410, P411 through the same route; the mutual-information files `CmiJcde`, `CmiMcde`, `CmiMjde`, `DmiJce`, `DmiMce`, `DmiMje` were already present over abstract reals |
| Finite probability spaces: a mass function on a finite type, events as decidable subsets, conditional probability, independence, random variables and expectation, agreeing with `StatsLibPMF` on {0, ..., n} | present | Quince `Combinatorics/FinSumPermute`, `FiniteSum`, `Probability/FiniteSpace`, `Conditional`, `Expectation` (agreeing with `StatsLibPMF`, which the layer table keeps `Probability/` from importing); no `ExcludedMiddle`; original, Mathlib `Probability.ProbabilityMassFunction` for the statement shapes |
| Markov's and Chebyshev's inequalities; the weak law of large numbers for Bernoulli trials, through the binomial variance | present | Quince `Probability/Markov`, `BinomialMoments`, `WeakLaw`; no `ExcludedMiddle`; original, standard statements. The binomial moments are re-proved by the recursion rather than taken from `StatsLibBin`, which the layer table keeps `Probability/` from importing |
| Densities on the line: a non-negative function whose improper integral is 1, its distribution function, the expectation of a function under it; the continuous uniform and exponential densities, their means and variances | present | Quince `Analysis/IntegralPiecewise`, `ExpPolyDecay`, `ImproperPiecewise`, `Probability/Density`, `UniformDensity`, `ExponentialDensity`; means and variances and the exponential's mass under `ExcludedMiddle`; original, textbook statements; the StatProofBook route has no continuous proofs |
| Differential entropy (a): the continuous uniform, `ln (b - a)`, and the exponential, `1 - ln λ` | present | Quince `Analysis/ImproperAlgebra`, `Probability/DiffEntropy` (the exponential's under `ExcludedMiddle`), over section 5's `ln` stub; original, Cover and Thomas, *Elements of Information Theory*, chapter 8, for the statements |
| Differential entropy (b): the normal density, its integral, mean and variance, and its entropy `ln (2 π e σ²) / 2` | present | Quince `Analysis/Sqrt`, `ImproperSubstitution`, `GaussianTail`, `Probability/NormalDensity`, `NormalEntropy`; under `ExcludedMiddle`; original, Cover and Thomas, chapter 8, for the statements |
| Kullback-Leibler divergence between densities and its non-negativity | present | Quince `Analysis/ImproperAlgebra`, `Probability/DensityKL` (the exponential case under `ExcludedMiddle`); original, Cover and Thomas, chapter 8, for the statements |
| Multiple linear regression in matrix form: the normal equations, the least-squares estimate minimises the residual sum of squares, the hat matrix symmetric and idempotent | present | Quince `LinearAlgebra/Symmetric`, `Statistics/LinearRegression`; the estimate and hat matrix over any commutative ring given an inverse of `Xᵀ X`, the minimisation over any ordered field; original, textbook statements |
| Measure-theoretic probability: probability spaces as measure spaces, random variables as measurable maps | present | Quince `Measure/Borel` (closed rays), `Pushforward`, `Probability/ProbabilityMeasure`, `RandomVariable`, `DistributionFunction`; probability measures refine section 13's finite measures; random variables Borel measurable into `R`, their laws and distribution functions; the closed rays Borel under `ExcludedMiddle`; original, Folland, *Real Analysis*, sections 1.5, 2.1 and 10.1, for the statements |
| Independence of events and of random variables in a probability space; the Borel-Cantelli lemmas | present | Quince `Probability/FiniteSelection`, `Independence`, `IndependentComplements`, `UnionBound`, `BorelCantelli`; mutual independence as every finite selection multiplying; complements, countable subadditivity and both lemmas under Univalence and `ExcludedMiddle`; original, Durrett, *Probability: Theory and Examples*, sections 2.1 and 2.3, for the statements |
| Expectation as a Lebesgue integral: the expectation of an integrable random variable, linear and monotone, given by the law; agreeing with the finite-space and density expectations above | absent | Original; needs section 13's Lebesgue integral rows (d) and (e); Folland, *Real Analysis*, section 10.1, and Durrett, section 1.6, for the statements; FormalML `ProbTheory/Expectation`, `RbarExpectation` cover it, to be re-proved |
| The strong law of large numbers: for independent identically distributed random variables, first with a finite fourth moment by Borel-Cantelli, then with a finite mean (Etemadi) | absent | Original; needs the independence and expectation rows above; Durrett, sections 2.3 and 2.4, for the statements; FormalML `QLearn/slln` (Kolmogorov's form, after Ash) covers it, to be re-proved |
| `Lᵖ` spaces of random variables (a): `Lᵖ` for `1 ≤ p` and `L∞`, Hölder's and Minkowski's inequalities, completeness | absent | Re-proved from FormalML `ProbTheory/RandomVariableLpNat`, `RandomVariableLpR`, `RandomVariableLinf` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs the expectation-as-integral row above; the batch lets `Probability/` import `Topology/` |
| `Lᵖ` spaces of random variables (b): `L²` a Hilbert space | absent | Re-proved from FormalML `ProbTheory/RandomVariableL2`, `RealVectorHilbert` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (a) and section 12's Hilbert spaces (a); the batch lets `Probability/` import `Algebra/` |
| Conditional expectation (a): the conditional expectation of an `L²` random variable given a sub-σ-algebra, as the orthogonal projection onto its `L²` functions | absent | Re-proved from FormalML `ProbTheory/ConditionalExpectation` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs `Lᵖ` (b) and section 12's Hilbert spaces (b) |
| Conditional expectation (b): extended to integrable and to non-negative random variables; linear and monotone; the tower and pull-out laws; the vector-valued case | absent | Re-proved from FormalML `ProbTheory/ConditionalExpectation`, `VectorConditionalExpectation` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (a) |
| Martingales (a): filtrations, adapted processes, martingales, sub- and supermartingales; stopping times and stopped processes; optional stopping | absent | Re-proved from FormalML `ProbTheory/Martingale`, `MartingaleStopped` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs conditional expectation (b) |
| Martingales (b): upcrossings and the martingale convergence theorem | absent | Re-proved from FormalML `ProbTheory/MartingaleConvergence` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (a) |

## 7. Category theory (`theories/Categories/`)

| Node | State | Sources |
| --- | --- | --- |
| Precategories, functors, natural transformations, the functor precategory | present | Quince `Categories/Category` (operation classes, `IsPreCategory`, the record `PreCategory`), `Functor`, `NaturalTransformation`, `FunctorCategory`; UniMath `CategoryTheory.Core.*`, `opp_precat`, `whiskering`, `FunctorCategory`, reproved onto classes |
| Isomorphisms and univalent categories: isomorphisms as a proposition, `idtoiso`, univalence, the category of sets univalent under Univalence | present | Quince `Categories/Iso`, `Univalent` (sets univalent under Univalence); UniMath `CategoryTheory.Core.Isos`, `Univalence`, `PosetCat`, `Categories.HSET.Univalence`, reproved onto records |
| The Yoneda lemma and the Yoneda embedding fully faithful | present | Quince `Categories/Yoneda` (under Funext); UniMath `CategoryTheory.yoneda` |
| Adjunctions | present | Quince `Categories/Adjunction`; UniMath `CategoryTheory.Adjunctions.Core` |
| Terminal and initial objects, binary products and coproducts | present | Quince `Categories/Terminal`, `BinProduct`; UniMath `CategoryTheory.Limits.Terminal`, `Initial`, `BinProducts`, `BinCoproducts` |
| Limits and colimits of diagrams: graphs, diagrams, cones, limits and colimits, equalizers and pullbacks | present | Quince `Categories/Diagram`, `Equalizer`; UniMath `CategoryTheory.Limits.Graphs`, `Equalizers`, `Pullbacks` |
| Equivalences of categories (a): fully faithful and essentially surjective functors, adjoint equivalences; a fully faithful, essentially surjective functor out of a univalent category is an adjoint equivalence | present | Quince `Categories/FullyFaithful`, `Equivalence`, `EquivalenceFromFF`; UniMath `CategoryTheory.Core.Functors`, `Equivalences.Core`, `Equivalences.FullyFaithful`, reproved onto records; split from the equivalences node 2026-10-18 |
| Equivalences of categories (b): isomorphisms of precategories; under Univalence, paths between precategories are isomorphisms, and between univalent categories adjoint equivalences are paths | present | Quince `Categories/CategoryIso`, `CategoryEquality`; UniMath `CategoryTheory.catiso`, `CategoryEquality`, `Equivalences.Core`, reproved by contractibility of the total space |
| Slice, coslice and comma categories | present | Quince `Categories/Slice`, `Coslice`, `Comma`; UniMath `CategoryTheory.slicecat`, `coslicecat`, `CommaCategories`, reproved onto the operation classes |
| Monads, their algebras, the Kleisli category, and the monad of an adjunction | present | Quince `Categories/Monad`, `MonadAlgebra`, `Kleisli`; UniMath `CategoryTheory.Monads.Monads`, `MonadAlgebras`, `KleisliCategory`, reproved onto records |
| Exponentials and cartesian closed categories; sets cartesian closed | present | Quince `Categories/Exponential`, `CartesianClosed`; UniMath `CategoryTheory.Exponentials`, `Categories.HSET.Structures`, reproved from the universal property |
| Presheaves, the category of elements, representable functors | present | Quince `Categories/Presheaf`, `Elements`, `Representable`; UniMath `CategoryTheory.Presheaf`, `Elements`, `RepresentableFunctors.Representation`, reproved onto records |
| Kan extensions; pointwise extensions of set-valued functors | present | Quince `Categories/Reflection`, `Coreflection`, `KanExtension`, `LanSets`, `RanSets`; UniMath `CategoryTheory.Adjunctions.Reflections`, `Coreflections`, `LeftKanExtension`, `RightKanExtension`, reproved through universal arrows |
| Monoidal categories (a): monoidal precategories with whiskering, unitors, associator, triangle and pentagon; the tensor of morphisms; the cartesian monoidal structure of chosen products and a terminal object, and of sets | present | Quince `Categories/Monoidal`, `CartesianMonoidal`; UniMath `CategoryTheory.Monoidal.Categories` (sections 1 and 7), `Monoidal.Examples.CartesianMonoidal`, `SetCartesianMonoidal`, reproved onto a record; split from the monoidal node 2026-10-18 |
| Monoidal categories (b): lax and strong monoidal functors, the identity and composites, monoidal natural transformations | present | Quince `Categories/MonoidalFunctor`, `MonoidalNat`; UniMath `CategoryTheory.Monoidal.Functors`, reproved onto records; split from the monoidal node 2026-10-18 |
| Monoidal categories (c): the derived coherence laws, the unitors agreeing at the unit (Kelly), the inverse triangle and pentagon | present | Quince `Categories/MonoidalCoherence`; UniMath `CategoryTheory.Monoidal.Categories` (sections 3, 4 and 6); split from the monoidal node 2026-10-18 |
| Additive and abelian categories (a): zero objects and zero morphisms; monomorphisms and epimorphisms; kernels and cokernels | present | Quince `Categories/ZeroObject`, `MonicEpi`, `Kernel`, `Cokernel`; UniMath `CategoryTheory.Limits.Zero`, `Limits.Kernels`, `Limits.Cokernels`, `Monics`, `Epis`; split from the additive and abelian node 2026-10-18 |
| Additive and abelian categories (b): preadditive categories, abelian groups of morphisms with bilinear composition; zero morphisms as the units; monics and epis by vanishing composites | present | Quince `Categories/Preadditive`, `PreadditiveKernel`; UniMath `CategoryTheory.PrecategoriesWithAbgrops`, `PreAdditive`; the groups of morphisms are Hierarchy's `IsAbGroup`, since `Categories/` may not import `Algebra/`; split from the additive and abelian node 2026-10-18 |
| Additive and abelian categories (c): additive categories, a zero object and binary biproducts; biproducts are products and coproducts | present | Quince `Categories/DirectSum`, `Additive`; UniMath `CategoryTheory.Additive`; split from the additive and abelian node 2026-10-18 |
| Additive and abelian categories (d): abelian categories, kernels and cokernels of every morphism, monics kernels and epis cokernels; a monic epimorphism is an isomorphism | present | Quince `Categories/Abelian`, `AbelianKernel`; UniMath `CategoryTheory.Abelian`, the abelian precategory over the additive one; the image factorisation is not yet ported; split from the additive and abelian node 2026-10-18 |
| Additive and abelian categories (e): exact sequences and the five lemma | present | Quince `Categories/AbelianPullback`, `Exact`, `ShortExact`, `FourLemma`, `FiveLemma`; UniMath `CategoryTheory.FiveLemma`, `ShortExactSequences`, `PseudoElements`, `AbelianPushoutPullback`; diagram chases by covers rather than pseudo-elements; split from the additive and abelian node 2026-10-18 |

## 8. Experiments (`theories/Experiments/`)

Theorem transport between equivalent specifications: present. A leaf;
nothing imports it.

## 9. Algebra (`theories/Algebra/`)

The theory of the structures whose predicates section 1 defines.

| Node | State | Sources |
| --- | --- | --- |
| Group homomorphisms, subgroups, kernels and images; the subgroup generated by a subset, by words, without resizing | present | Quince `Algebra/GroupHom`, `Subgroup`, `KernelImage`, `SubgroupGenerated`; Coq-HoTT `Algebra.Groups.Group`, `Subgroup`, reproved over Hierarchy's `IsGroup` |
| Normal subgroups, quotient groups, and the first, second and third isomorphism theorems | present | Quince `Algebra/NormalSubgroup`, `QuotientGroup`, `FirstIsomorphism`, `SecondIsomorphism`, `ThirdIsomorphism`; Coq-HoTT `Algebra.Groups.QuotientGroup`, `Classes.theory.ua_first_isomorphism`, `ua_second_isomorphism`, `ua_third_isomorphism`, reproved over Hierarchy's `IsGroup` |
| Finite groups: cosets and Lagrange's theorem; group actions, orbits, stabilisers, the orbit-stabiliser theorem | present | Quince `Algebra/LeftCoset`, `Lagrange`, `GroupAction`, `OrbitStabiliser`; Coq-HoTT `Algebra.Groups.Finite`, `QuotientGroup`, reproved; UniMath `Algebra.GroupAction`, reproved as a class; the orbit-stabiliser theorem original, Mathlib statement shapes |
| The symmetric group on `Fin n`: transpositions generate it, and the sign homomorphism | present | Quince `Algebra/SymmetricGroup`, `Transpositions`, `PairSums`, `Sign`; original, Mathlib `GroupTheory.Perm.Sign` for the statement shapes; the kernel's `fin_transpose_last_with`, `fin_equiv_hfiber` imported |
| Abelian groups: groups of homomorphisms, biproducts, finite sums, cyclic groups and the integers | present | Quince `Algebra/AbHom`, `Biproduct`, `IntPower`, `Cyclic`; Coq-HoTT `Algebra.AbGroups.AbHom`, `Biproduct`, `FiniteSum`, `Cyclic`, `Z`, reproved over Hierarchy's `IsAbGroup`; the integers of `Numbers/Int` |
| Free monoids and free groups; presentations | present | Quince `Algebra/FreeMonoid`, `FreeGroupWords`, `FreeGroup`, `NormalClosure`, `Presentation`; UniMath `Algebra.Free_Monoids_and_Groups`; Coq-HoTT `Algebra.Groups.FreeGroup`, `Presentation` |
| Ring homomorphisms, ideals, quotient rings | present | Quince `Algebra/RingHom`, `Ideal`, `IdealGenerated`, `QuotientRing`, `RingFirstIsomorphism`; Coq-HoTT `Algebra.Rings.Ring`, `CRing`, `Ideal`, `QuotientRing`; UniMath `Algebra.RigsAndRings` |
| The Chinese remainder theorem for commutative rings; localisation | present | Quince `Algebra/CRingNormal`, `CRingTactic`, `ProductRing`, `ChineseRemainder`, `Localization`, `LocalizationRing`, `LocalizationRec`; Coq-HoTT `Algebra.Rings.Ring`, `ChineseRemainder`, `Localization`; the ring-identity tactic original |
| Modules over a ring: submodules, quotient modules, homomorphisms, free modules of finite rank | present | Quince `Algebra/Module`, `ModuleHom`, `Submodule`, `QuotientModule`, `FreeModule`, `FreeModuleRec`; Coq-HoTT `Algebra.Rings.Module`, `Vector`, `KroneckerDelta`; the universal property of the free module original |
| Matrices over a ring: the matrix ring, transpose, the Kronecker delta | present | Quince `Algebra/Matrix`, `MatrixRing`, `MatrixTranspose`; the Kronecker delta in `FreeModule`; Coq-HoTT `Algebra.Rings.Matrix`, `KroneckerDelta`, `Vector` |
| Polynomials over a commutative ring: the polynomial ring, evaluation, degree, division by a monic polynomial | present | Quince `Algebra/PolyList`, `PolyCongruence`, `Polynomial`, `PolyRing`, `PolyEval`, `PolyDegree`, `PolyDivision`; original, Mathlib `Polynomial` for the statement shapes |
| Universal algebra: signatures with finite arities, algebras, homomorphisms, term algebras and their universal property | present | Quince `Algebra/UAlgebra`, `UAHom`, `UATerm`, `UATermSet`, `UATermRec`; Coq-HoTT `Algebra.Universal.Algebra`, `Homomorphism`, `TermAlgebra`, restated to finite arities; UniMath `Algebra.Universal.*` |
| Universal algebra: congruences, quotient algebras, subalgebras, the first, second and third isomorphism theorems | present | Quince `Algebra/FinQuotient`, `UACongruence`, `UAQuotient`, `UASubalgebra`, `UAFirstIso`, `UASecondIso`, `UAThirdIso`; Coq-HoTT `Algebra.Universal.Congruence`, `Classes.theory.ua_quotient_algebra`, `ua_subalgebra`, `ua_first_isomorphism`, `ua_second_isomorphism`, `ua_third_isomorphism`, restated to finite arities; finite choice for classes original; UniMath `Algebra.Universal.*` |
| Constructive algebra: apartness rings, constructive fields and the arithmetic of apartness and inverses in them | present | Quince `Hierarchy/ApartRing`, `Field` (`IsField` over `IsApartRing` since 2026-10-18), `ConstructiveField`; UniMath `Algebra.Apartness`, `ConstructiveStructures`; Coq-HoTT `Classes.theory.apartness`, `Classes.theory.fields` |
| Constructive algebra: pseudo-orders, pseudo-ordered rings, and the ordered field over an apartness of HoTT Book chapter 11, the refinement named in section 1; ordered fields with decidable trichotomy, and the rationals, as instances | present | Quince `Hierarchy/PseudoOrder`, `PseudoOrderedRing`, `LatticeOfOrder`, `ConstructiveOrderedField`, `DecidablePseudoOrder`, `Numbers/RationalsConstructive`; Coq-HoTT `Classes.interfaces.orders`, `Classes.orders.orders`, `Classes.orders.rings`, `Classes.orders.lattices`, `Classes.orders.fields`; HoTT Book section 11.2 |

## 10. Number theory (`theories/NumberTheory/`)

| Node | State | Sources |
| --- | --- | --- |
| Divisibility, gcd and Bézout on the integers, from the kernel's natural-number versions | present | Quince `Algebra/Divisibility`, `NumberTheory/IntAbs`, `IntDivides`, `IntGcd`, `IntBezout`; kernel `Spaces.Nat.Division` (imported, not re-proved); Rocq Stdlib `ZArith.Znumtheory` for the statement list only |
| Primes: Euclid's lemma, infinitely many primes, uniqueness of prime factorisation (the kernel proves existence) | present | Quince `NumberTheory/PrimeDivides`, `InfinitePrimes`, `PrimeFactorization`, `Combinatorics/PermutationCons`; kernel `Spaces.Nat.Division` (existence of the factorisation); Rocq Stdlib `Znumtheory` for the statement list only |
| The integers modulo `n` as a quotient ring; its units are the residues coprime to `n`; modulo a prime it is a field | present | Quince `NumberTheory/IntMod`, `IntModUnits`, `IntModField`; original; needs section 9's quotient rings |
| Fermat's little theorem, Euler's theorem and the totient (a): residues below `n` represent the classes, so `zmod n` is finite; the totient counts its units; in a finite abelian group every element to the order of the group is one; Euler's and Fermat's theorems | present | Quince `NumberTheory/IntResidue`, `IntModFinite`, `Totient`, `Euler`, `Algebra/FiniteAbelianPower`; original, through section 9's group rows, by the product of a finite abelian group rather than Lagrange |
| Fermat's little theorem, Euler's theorem and the totient (b): Wilson's theorem | present | Quince `NumberTheory/WilsonResidues`, `Wilson`, `Algebra/InversePairs`, `Combinatorics/ListNoDup`; original, Gauss's pairing proof |
| The Chinese remainder theorem for the integers | present | Quince `NumberTheory/IntCRT`, `IntModCRT`; original; section 9's Chinese remainder row specialised, without Univalence |

## 11. Linear algebra (`theories/LinearAlgebra/`)

| Node | State | Sources |
| --- | --- | --- |
| Vectors over a field as `Fin n → F`: the vector space, linear maps, matrices as linear maps | present | Quince `LinearAlgebra/VectorSpace`, `LinearMap`; vectors are section 9's `fvec`; original, Coq-HoTT `Algebra.Rings.Vector`, `Matrix` and UniMath `Algebra.Matrix` read for coverage |
| Gaussian elimination (a): the elementary row operations (adding a multiple of a row, multiplying a row by a scalar, interchanging two rows), each left multiplication by an invertible elementary matrix; row operations keep the solutions of `A v = b` | present | Quince `LinearAlgebra/RowOps`, `RowSwitch`; UniMath `Algebra.GaussianElimination.RowOps` |
| Gaussian elimination (b): row echelon form; over a field with decidable paths every matrix is an invertible matrix times one in row echelon form | present | Quince `LinearAlgebra/Echelon`, `ClearColumn`, `Elimination` (the multiplier computed); UniMath `Algebra.GaussianElimination.Elimination` |
| Gaussian elimination (c): back substitution; an upper triangular matrix with non-zero diagonal is invertible; a square matrix with a one-sided inverse is invertible; every square matrix is decidably invertible | present | Quince `LinearAlgebra/BackSubstitution`, `Invertible` (the decision computed); UniMath `Algebra.GaussianElimination.Corollaries` |
| Gaussian elimination (d): linear systems: the solutions of `A v = b` are one solution plus the kernel, decided by elimination; an invertible matrix gives exactly one solution | present | Quince `LinearAlgebra/Solutions`, `LinearSystem` (the decision computed); original |
| Determinants (a): the Leibniz formula, a sum over the permutations of `Fin n`; the identity and the transpose; linear in each row; a zero row or a repeated row gives zero, and exchanging two rows changes the sign | present | Quince `LinearAlgebra/PermSum`, `Determinant`; original, Mathlib `LinearAlgebra.Matrix.Determinant` for the statement shapes |
| Determinants (b): multiplicativity, `det (A B) = det A * det B` | present | Quince `Combinatorics/FinInjective`, `LinearAlgebra/FunSum`, `DetMult`; over any commutative ring; original, Mathlib `Matrix.det_mul` for the shape |
| Determinants (c): the determinant of an upper triangular matrix is the product of its diagonal; over a field with decidable paths a matrix is invertible exactly when its determinant is non-zero | present | Quince `Combinatorics/FinInjective`, `LinearAlgebra/DetInvertible`; the triangular case over any commutative ring; original, Mathlib `Matrix.det_of_upperTriangular`, `Matrix.isUnit_iff_isUnit_det` for the shapes |
| Inner products on `R`ⁿ: the dot product, Cauchy-Schwarz, the Euclidean norm, orthogonal projection onto the span of finitely many vectors | present | Quince `Hierarchy/OrderedSquares`, `LinearAlgebra/DotProduct`, `EuclideanNorm`, `GramSchmidt`, `OrthogonalProjection`; over any ordered field, the norm over a square root given as a section hypothesis; original, Mathlib `Matrix.dotProduct`, `InnerProductSpace.gramSchmidt`, `orthogonalProjection` for the shapes |
| Least squares: the normal equations, the projection characterisation of the minimiser | present | Quince `LinearAlgebra/LeastSquares`; over any ordered field, the solution computed by elimination; original, textbook statements, Mathlib `orthogonalProjection_minimal` for the shape |
| Symmetric and positive semidefinite matrices; a covariance matrix is positive semidefinite | present | Quince `LinearAlgebra/Symmetric`, `Semidefinite`; over any ordered field, the covariance of weighted points as `Dᵀ diag(w) D`; original, textbook statements, Mathlib `Matrix.PosSemidef` for the shape |

## 12. Topology and metric spaces (`theories/Topology/`)

| Node | State | Sources |
| --- | --- | --- |
| Topological spaces: open sets as a predicate on subsets, continuous maps, bases, the order topology | present | Quince `Hierarchy/Subsets`, `Topology/Space`, `Base`, `OrderTopology`; unions over type-indexed families, so no resizing; UniMath `Topology.Topology`, `Prelim` |
| Filters and limits along filters | present | Quince `Topology/Filter`, `FilterConstructions`, `FilterLimit`; binary meets, no resizing; UniMath `Topology.Filters`, `Topology` |
| Metric spaces and their topology; `R` a metric space; section 5's continuity agrees with topological continuity | present | Quince `Topology/Metric`, `MetricLimit`, `RealMetric`; original; Mathlib `Topology.MetricSpace` for the statement shapes |
| Compactness by open covers; closed bounded intervals compact under `ExcludedMiddle`, from `Analysis/IntervalCover` | present | Quince `Topology/Compact`, `MetricCompact`, `CompactInterval`; finite subcovers as lists of indices of type-indexed covers; original, textbook statements, Mathlib `IsCompact`, `isCompact_Icc` for the shapes |
| Complete metric spaces and the Banach fixed-point theorem | present | Quince `Topology/CompleteMetric`, `Contraction`; `R` complete from section 5's `R_complete`; original, textbook statements, Mathlib `ContractingWith.fixedPoint` for the shape |
| The category of topological spaces | present | Quince `Topology/ContinuousMap`, `CategoryTop`, `TopAdjunction`, `TopUnivalent`; spaces on sets, the forgetful functor faithful with discrete and indiscrete adjoints, isomorphisms homeomorphisms, univalent under Univalence; UniMath `Topology.CategoryTop`, reproved without displayed categories |
| General topology under propositional resizing (a): with Coq-HoTT's `PropResizing` (in the kernel's `Axioms`) as a section hypothesis, a subset that is a neighbourhood of each of its points is open, and a map continuous at every point is continuous; the metric cases (`Topology/Metric` `open_of_locally`, `MetricLimit` `continuous_of_continuous_at`) as corollaries | present | Quince `Topology/Interior`; the interior as the union of the opens inside a subset, indexed by subsets resized into a lower universe, so the propositions' universe lies above `Set`; Univalence for the extensionality of opens; original, UniMath `Topology.Topology` (`neighborhood_isOpen`) and Munkres, *Topology*, sections 13 and 18, for the statements |
| General topology under propositional resizing (b): Hausdorff spaces over `Topology/FilterLimit`'s `IsHausdorff`: compact subsets of a Hausdorff space are closed (shown for metric spaces in `MetricCompact` `compact_closed`), and a continuous bijection from a compact space onto a Hausdorff space is a homeomorphism | present | Quince `Topology/Hausdorff`; the cover of a compact subset by opens separated from a point indexed by resized subsets, as for (a); the homeomorphism also under `ExcludedMiddle`; original, Munkres, sections 17 and 26, for the statements |
| Hilbert spaces (a): real inner product spaces over section 9's modules, the norm, Cauchy-Schwarz and the induced metric; Hilbert spaces as complete inner product spaces; `R`ⁿ one | present | Quince `Topology/InnerProduct`, `InnerNorm` (original, Kreyszig, *Introductory Functional Analysis*, sections 3.1 and 3.2, for the statements), `Hilbert` (re-proved from FormalML `ProbTheory/RealVectorHilbert`, Apache-2.0); no `ExcludedMiddle`; `Topology/` imports `Combinatorics/`, `Algebra/` and `LinearAlgebra/` since 2026-10-18; FormalML `CertRL/LM/hilbert` is LGPL-3 and not used |
| Hilbert spaces (b): the nearest point of a closed convex subset; the orthogonal projection onto a closed subspace and the orthogonal decomposition | present | Quince `Topology/Parallelogram`, `NearestPoint`, `NearestExists`, `OrthoProjection`; uniqueness constructive; existence and the projection under `ExcludedMiddle` and the kernel's countable choice for sets, `HasTrChoice 0 nat`; the projection linear, with Pythagoras; original, Kreyszig, sections 3.3 and 3.4; FormalML `ProbTheory/OrthoProject` read for the shape, the LGPL-3 `CertRL/LM/hilbert` not used |
| Hilbert spaces (c): continuous linear functionals; the Riesz representation theorem; the Lax-Milgram theorem for a bounded coercive bilinear form | present | Quince `Topology/LinearFunctional`, `Riesz`, `BilinearForm`, `LaxMilgram`; bounded and continuous functionals agree; Riesz by projecting onto the kernel, Lax-Milgram by Riesz and the Banach fixed-point theorem, both under (b)'s hypotheses; original, Kreyszig, sections 2.7, 2.8 and 3.8, and Evans, section 6.2, for the statements; FormalML `CertRL/LM` LGPL-3, not used |

## 13. Measure theory (`theories/Measure/`)

Long-run. Each node is split into sub-nodes before work starts.

| Node | State | Sources |
| --- | --- | --- |
| σ-algebras on a type as predicates on its subsets, one universe up; the σ-algebra generated by a family, without resizing | present | Quince `Hierarchy/Subsets` (`complement`), `Measure/SigmaAlgebra`, `SigmaGenerated`, `MeasurableMap`, `Borel`; intersections under `ExcludedMiddle`; the generated σ-algebra quantifies over the universe below; continuous maps Borel measurable; original, Folland, *Real Analysis*, sections 1.2 and 2.1, for the statements |
| Measures: finite and countable additivity, monotonicity, continuity from below and above | present | Quince `Measure/FiniteMeasure`, `MeasureMonotone`, `MeasureContinuity`; real-valued, so finite measures; monotonicity and continuity under `ExcludedMiddle`; `[0, ∞]`-valued measures in the Lebesgue integral (b) below, which takes these as its finite case; original, Folland, *Real Analysis*, section 1.3, for the statements |
| Lebesgue outer measure on `R`, and the measure of an interval | present | Quince `Measure/IntervalLength`, `OuterMeasure`, `LebesgueInterval`; the outer measure a relation `is_outer_measure A r`, a subset with no outer bound having none, so no extended reals; existence and `[a, b]` under `ExcludedMiddle`, the interval by Heine-Borel; original, Folland, *Real Analysis*, section 1.5, and Royden, *Real Analysis*, chapter 2, for the statements |
| The Lebesgue integral (a): the extended non-negative reals `[0, ∞]`, with order, addition, multiplication and suprema of sequences; section 13's outer-measure relation `is_outer_measure` restated as a `[0, ∞]`-valued function and shown to agree with it | present | Quince `Measure/ExtendedReal`, `ExtendedSup`; `[0, ∞]` as the non-negative reals plus `Unit`, with `0 · ∞ = 0`; the semiring laws and monotonicity; suprema and `lebesgue_outer` under `ExcludedMiddle`; original, Folland, *Real Analysis*, chapter 0 and section 1.5, for the statements |
| The Lebesgue integral (b): countable sums in `[0, ∞]`; `[0, ∞]`-valued measures, countably additive, monotone, countably subadditive, continuous from below; section 13's finite measures the finite case | present | Quince `Measure/ExtendedSeries`, `Measure`, `MeasureLimits`; `esum` the supremum of partial sums under `ExcludedMiddle`, the class stating the supremum so needing none; finite measures through `of_real`; original, Folland, sections 1.3 and 1.5, for the statements; FormalML `ProbTheory/Measures` read for the shape |
| Outer measures and Carathéodory's theorem: `[0, ∞]`-valued outer measures on a type; the Carathéodory measurable subsets a σ-algebra, on which the outer measure is a complete measure | present | Quince `Measure/Caratheodory`, `CaratheodoryMeasure`; countable subadditivity stated by bounds of partial sums, so the class needs no `ExcludedMiddle`; the theorem under Univalence and `ExcludedMiddle`; original, Folland, section 1.4, for the statements; FormalML `ProbTheory/Measures` read for the shape |
| Lebesgue measure on `R` (a): the Lebesgue outer measure an outer measure, countably subadditive; half-lines Carathéodory measurable | present | Quince `Hierarchy/DiagonalSum`, `Measure/LebesgueOuter`, `LebesgueHalfLine`; countable subadditivity under `ExcludedMiddle` and countable choice (`HasTrChoice 0 nat`), which it cannot do without; covers interleaved along an enumeration of `nat * nat` by diagonals; original, Folland, section 1.5, and Royden, chapter 2, for the statements |
| Lebesgue measure on `R` (b): open subsets of `R` countable unions of intervals with rational endpoints, so the Borel subsets Carathéodory measurable; Lebesgue measure on them, the length on intervals | present | Quince `Measure/RealGrid`, `LebesgueBorel`; open subsets unions of grid intervals `((a - 1) / (n + 1), (a + 1) / (n + 1))`; `lebesgue` a measure on the Borel σ-algebra under `ExcludedMiddle` and `HasTrChoice 0 nat`; `[a, b]` and `(a, b)` of measure `b - a`; original, Folland, section 1.5, for the statements |
| The Lebesgue integral (c): measurable functions into `R` and `[0, ∞]`, closed under sums, products and limits of sequences; simple functions, and the increasing simple approximation of a non-negative measurable function | absent | Original; needs (a) and the σ-algebra rows above; Folland, section 2.1, for the statements; FormalML `ProbTheory/RealRandomVariable`, `FunctionsToReal`, `SimpleExpectation` cover it, to be re-proved |
| The Lebesgue integral (d): the integral of non-negative simple functions and of non-negative measurable functions; the monotone convergence theorem; additivity, Fatou's lemma | absent | Original; needs (b) and (c); Folland, section 2.2, for the statements; FormalML `ProbTheory/RbarExpectation` covers it, to be re-proved |
| The Lebesgue integral (e): integrable functions and their integral into `R`, linear and monotone; the dominated convergence theorem; agreement with section 5's integral of a continuous function on `[a, b]` | absent | Original; needs (d), the Lebesgue measure rows and section 5's integration rows; Folland, sections 2.3 and 2.4, for the statements; FormalML `ProbTheory/Expectation` covers it, to be re-proved |
| Dynkin's π-λ theorem: the λ-system generated by a π-system is the σ-algebra it generates; two finite measures that agree on a π-system agree on the σ-algebra it generates | absent | Re-proved from FormalML `ProbTheory/Dynkin` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs the σ-algebra and measures rows above; Durrett, *Probability: Theory and Examples*, section 2.1 and appendix A, for the statements |
| The Lebesgue integral (f): product σ-algebras and product measures of σ-finite measures; the theorems of Tonelli and Fubini | absent | Original; needs (e) and the π-λ row above; Folland, section 2.5, for the statements; FormalML `ProbTheory/ProductSpace`, `ProductSpaceDep` cover it, to be re-proved |

## 14. Optimisation (`theories/Optimization/`)

| Node | State | Sources |
| --- | --- | --- |
| Convex sets and convex functions on the reals; Jensen's inequality for finite convex combinations | present | Quince `Optimization/ConvexSet`, `ConvexFunction`, `Jensen`; convexity on a subset of `R`, combinations over `Reals/Sum`; no `ExcludedMiddle`; original, Boyd and Vandenberghe, *Convex Optimization*, chapters 2 and 3, for the statements |
| Convexity from derivatives: a non-negative second derivative gives convexity; at a stationary point a convex function has its minimum | present | Quince `Optimization/ConvexTangent` (no `ExcludedMiddle`), `SecondDerivative` (the second-order condition under `ExcludedMiddle`, by the mean value theorem); `exp` convex; original, Boyd and Vandenberghe, *Convex Optimization*, sections 3.1.3, 3.1.4 and 4.2.3, for the statements |
| Convex functions on `R`ⁿ and their gradients; least squares is convex | absent | Original; needs section 5's calculus on `R`ⁿ rows (a) and (b) and section 11's least-squares row |

## 15. Markov decision processes and reinforcement learning (`theories/MDP/`)

Long-run. Each node is split into sub-nodes before work starts.

| Node | State | Sources |
| --- | --- | --- |
| Finite probability mass functions as a monad: return and bind, the monad laws, expectation under a mass function | absent | Re-proved from FormalML `CertRL/pmf_monad`, `pmf_prob` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs section 6's finite probability spaces row |
| Markov decision processes (a): finite states and actions, decision rules and stationary policies, the discounted long-term value; the Bellman operator of a policy a contraction whose fixed point is its value, by section 12's Banach fixed point | absent | Re-proved from FormalML `CertRL/mdp` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs the mass-function row and section 12's contraction row |
| Markov decision processes (b): the optimal Bellman operator; value iteration converges to the optimal value; policy iteration improves monotonically and reaches an optimal policy; Q-values and their Bellman equation | absent | Re-proved from FormalML `CertRL/mdp`, `qvalues` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (a) |
| Markov decision processes (c): finite-horizon optimality by backward induction | absent | Re-proved from FormalML `CertRL/finite_time` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (b) |
| Stochastic approximation (a): Dvoretzky's theorem | absent | Re-proved from FormalML `QLearn/Dvoretzky`, `infprod`, `lim_add` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs section 6's conditional expectation (b), martingales (b) and strong law rows |
| Stochastic approximation (b): the strong law of large numbers for vector-valued random variables; the theorem of Jaakkola, Jordan and Singh | absent | Re-proved from FormalML `QLearn/vecslln`, `jaakkola_vector` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (a) |
| Stochastic approximation (c): Tsitsiklis's theorem on asynchronous stochastic approximation | absent | Re-proved from FormalML `QLearn/Tsitsiklis` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs (b) |
| Q-learning: convergence of Q-learning to the optimal Q-values of a finite MDP | absent | Re-proved from FormalML `QLearn/qlearn`, `qlearn_aux`, `qlearn_redux`, `Bellman` (classical, over Coquelicot), with `ExcludedMiddle` as a section hypothesis; needs stochastic approximation (c) and Markov decision processes (b) |

## 16. Multilinear algebra and tensors (`theories/Tensor/`)

Long-run. Each node is split into sub-nodes before work starts. Over a
commutative ring unless a row says otherwise.

| Node | State | Sources |
| --- | --- | --- |
| Tensor products (a): free modules on a set (finitely supported formal combinations), beyond section 9's finite rank; multilinear maps | absent | Original; needs section 9's modules row; Mathlib `LinearAlgebra.Finsupp`, `LinearAlgebra.Multilinear` for the shapes |
| Tensor products (b): the tensor product of two modules by its universal property, as a quotient of the free module on their product; symmetry, associativity, the unit, functoriality | absent | Re-proved from Coq-HoTT `Algebra.AbGroups.TensorProduct` (abelian groups, extended to modules); needs (a) and section 9's quotient modules; Mathlib `LinearAlgebra.TensorProduct` for the statement shapes |
| Tensor products (c): the tensor product of free modules of finite rank is free with the product rank; the Kronecker product of matrices represents the tensor product of linear maps | absent | Original; needs (b) and section 11's vectors and matrices rows; Mathlib `Matrix.kroneckerMap` for the shape |
| Tensors as arrays: a tensor of shape `[n₁, ..., nₖ]` as a function on index tuples; outer product, contraction, permutation of indices, reshaping; Einstein summation as contraction; the matrix product and the trace as contractions; agreement with (c) | absent | Original; needs (c) |
| The tensor algebra, and the symmetric and exterior algebras as its quotients | absent | Original; needs (b); Mathlib `LinearAlgebra.TensorAlgebra`, `SymmetricAlgebra`, `ExteriorAlgebra` for the shapes |
| The top exterior power of `Fⁿ` is free of rank one, and the determinant is the induced map, agreeing with section 11's Leibniz determinant | absent | Original; needs the algebras row above and section 11's determinant rows |
| Tensor calculus on `R`ⁿ: higher derivatives as symmetric multilinear maps; the Jacobian and Hessian as tensors; the chain rule as a contraction | absent | Original; needs the arrays row above and section 5's calculus on `R`ⁿ rows (a) to (c) |
| Reverse-mode automatic differentiation over a small language of tensor expressions, proved to compute the derivative of section 5's calculus on `R`ⁿ rows; the bridge to gradient descent and neural-network layers | absent | Original; needs the tensor calculus row above; Selsam, Liang and Dill, "Developing bug-free machine learning systems with formal mathematics" (Certigrad), ICML 2017, as a reference for the statement |

## 17. Rewriting and the metatheory of dependent type theory (`theories/TypeTheory/`)

Future work. The metatheory of dependent type theory proves
weakening, substitution, boundary lemmas, and the symmetry and
transitivity of conversion by induction over the judgments, one case per
rule, and restates the proofs for each variant of a system. Each node
below replaces a family of such per-rule proofs by one general theorem.
Each node is split into sub-nodes before work starts.

| Node | State | Sources |
| --- | --- | --- |
| Abstract rewriting: reflexive-transitive and equivalence closures, joinability; the diamond property, local confluence and Newman's lemma; Hindley-Rosen commutation; weak and strong normalisation; Church-Rosser equivalent to confluence; normal forms unique, and convertibility decidable for a confluent normalising decidable relation | absent | Original, following Terese, *Term Rewriting Systems*, chapter 1, Baader and Nipkow, *Term Rewriting and All That*, chapter 2, and Huet, "Confluent reductions" (1980); needs section 3's well-founded relations and section 4's equivalence-relation closure |
| Functor algebras and initial algebras: Lambek's lemma; the initial algebra of an ω-cocontinuous functor as the colimit of its initial chain (Adámek) | absent | UniMath `CategoryTheory.FunctorAlgebras`, `Chains.Chains`, `Chains.Adamek`, `Chains.OmegaCocontFunctors`; needs section 7's limits and colimits row |
| Syntax with binding: binding signatures; the syntax of a signature as an initial algebra; substitution as a monoid in presheaves over contexts, or a relative monad on finite sets; renaming and substitution lemmas once per signature; extending a signature extends its syntax | absent | UniMath `SubstitutionSystems` (Ahrens, Matthes and Mörtberg, "From signatures to monads in UniMath", 2019); original, following Fiore, Plotkin and Turi, "Abstract syntax and variable binding" (1999), and Altenkirch, Chapman and Uustalu, "Monads need not be endofunctors" (2015), for the statements; needs the row above and section 7's monad, monoidal and presheaf rows |
| Models of dependent type theory: categories with families; natural models as representable maps of presheaves; comprehension categories, equivalent to categories with families; Π, Σ, identity types and universes as structure; the presheaf model; morphisms of models; the statement of initiality | absent | Original, following Dybjer, "Internal type theory" (1996), Awodey, "Natural models of homotopy type theory" (2018), and Ahrens, Lumsdaine and Voevodsky, "Categorical structures for type theory in univalent foundations" (2018); UniMath `Bicategories.ComprehensionCat` for comprehension categories; needs section 7's presheaf, Yoneda and slice rows |
| Gluing and normalisation by evaluation: Artin gluing as a comma category; the scone of a cartesian closed category; the free cartesian closed category on a set of base types; normalisation for the simply typed λ-calculus by gluing along the nerve into presheaves over renamings; then canonicity for a dependent type theory by gluing | absent | Original, following Altenkirch, Hofmann and Streicher, "Categorical reconstruction of a reduction free normalization proof" (1995), Fiore, "Semantic analysis of normalisation by evaluation" (2002), Coquand, "Canonicity and normalization for dependent type theory" (2019), and Kaposi, Huber and Sattler, "Gluing for type theory" (2019); simply typed case first; needs section 7's comma, cartesian closed and presheaf rows, the syntax row, and the models row for the dependent case |

## 18. Computational complexity (`theories/Complexity/`)

Future work. Each node is split into sub-nodes before work starts.

| Node | State | Sources |
| --- | --- | --- |
| Asymptotic notation: `O`, `Ω`, `Θ` and `o` for functions `nat -> nat` and `nat -> R` as preorders and equivalences of eventual growth; closure under sums, products, maxima and composition with monotone maps; logarithms below polynomials below exponentials; polynomial bounds closed under composition | absent | Original, following Knuth, "Big Omicron and big Omega and big Theta" (1976), and Graham, Knuth and Patashnik, *Concrete Mathematics*, chapter 9; needs sections 2 and 5 |
| Recurrences: divide-and-conquer recurrences and the master theorem, the Akra-Bazzi theorem if the analysis allows; linear recurrences by the characteristic polynomial | absent | Original, following Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, chapter 4, Leighton, "Notes on better master theorems for divide-and-conquer recurrences" (1996), and Eberl, "Proving divide and conquer complexities in Isabelle/HOL" (2017), for the statements; needs the row above and section 9's polynomials |
| Cost semantics and amortisation: the cost monad, a writer monad over `(nat, +, 0)`, and its Kleisli category; costed programs and their bounds; the potential method, amortised cost bounding actual cost for a non-negative potential | absent | Original, following Danielsson, "Lightweight semiformal time complexity analysis for purely functional data structures" (2008), Tarjan, "Amortized computational complexity" (1985), and Niu, Sterling, Grodin and Harper, "A cost-aware logical framework" (2022); needs section 7's monad and Kleisli rows and the first row |
| Lower bounds by counting: decision trees; comparison sorting needs `⌈log₂ n!⌉` comparisons in the worst case; `log₂ n!` in `Θ(n log n)` | absent | Original, following Knuth, *The Art of Computer Programming*, volume 3, section 5.3.1, and Cormen et al., section 8.1; needs section 4's finite types and permutations and the first row |
| A reasonable machine model and complexity classes: the weak call-by-value λ-calculus with an invariant cost measure, or Turing machines; polynomial-time computability; polynomial-time reductions closed under composition; P and NP by verifiers; the Cook-Levin theorem as the far target | absent | Original, following Forster, Kunze and Roth, "The weak call-by-value λ-calculus is reasonable for both time and space" (2020), Gäher and Kunze, "Mechanising complexity theory: the Cook-Levin theorem in Coq" (2021), and Balbach, "The Cook-Levin theorem" (2023); needs section 17's abstract rewriting row and the first row |

## Open foundation gaps, taken after defects and before new nodes

None is open. Closed on 2026-10-18: linarith's layer (open since
2026-10-17). `Analysis/` and the layers that may import it may import
`Numbers/Linarith` alone; the tactic reads the inverse of an atom-free
term as a constant, so `x / 2` is half of `x`; nineteen hand-written
inequality lemmas of `Analysis/` are now one call of it.

## Known defects, in the order the process takes them

Fixed on 2026-10-16: section 3's sigma-type packaging of directed sets,
lubs, downward closed subtypes, the monotone-map DCPO and progressive
maps (now records with named projections). The remaining `.1`/`.2`
projections in `OrderTheory/` act on subtype carriers formed once, which
the hierarchy standard allows.

Fixed on 2026-10-17: section 1's lattices, which were bundled records
with packed carriers in `OrderTheory/`; they are `IsX` classes over
`Meet`, `Join`, `Top` and `Bot` in `Hierarchy/`, with the order a
low-priority `Le` instance.

Fixed on 2026-10-17, later the same day: section 3's `PartialOrder`
and `DCPO` records, whose three law fields each are now one
`IsPartialOrder` field, with `make_partial_order` and `make_dcpo`
building them from the kernel's `PreOrder`; the order of a DCPO is
typeclass-opaque so that its instances come from the record.

Fixed on 2026-10-17: section 1's kernel line. The three files of
`Reals/Construction/` that imported `HoTT.Classes` were retired once
`Numbers/Rationals*` gave the rationals as a decidable ordered field on
the kernel's `Colimits.Quotient` (migration step 3 of
[kernel.md](standards/kernel.md)); the standards script now rejects an
import above the line. No defect is open.
