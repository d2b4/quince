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

Last revised 2026-10-20. Revise the map when a node changes state, not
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
| Complete lattices, Knaster-Tarski | present | Quince `Hierarchy/CompleteLattice` (an `HProp` under Univalence), `OrderTheory/KnasterTarski`, `CompleteLatticeDCPO`; re-proved from UniMath `OrderTheory.Lattice.CompleteHeyting`, fixpoints original with Mathlib `Order.FixedPoints` shapes |
| Well-founded relations; ordinals as a set: extensionality, order isomorphisms, simulations | present | Quince `OrderTheory/WellFounded`, `Ordinal` (paths under Univalence), `Simulation`; re-proved from Coq-HoTT `Sets.Ordinals`; HoTT Book section 10.3 |
| The ordinal of ordinals: initial segments, `<` on `Ordinal`, successor, limit | present | Quince `OrderTheory/InitialSegment`, `OrdinalOfOrdinals` (under Univalence), `OrdinalSuccessor`, `OrdinalLimit` (the limit as the kernel's set quotient); re-proved from Coq-HoTT `Sets.Ordinals` without its `PropResizing`, the relation of an ordinal constrained to its carrier's universe; HoTT Book section 10.3 |

## 4. Combinatorics (`theories/Combinatorics/`)

| Node | State | Sources |
| --- | --- | --- |
| Graph paths, equivalence-relation closure | present | UniMath `Combinatorics.GraphPaths`, `Equivalence_Relations` |
| Option type, decidable sets, bounded search | present | UniMath `Combinatorics.Maybe`, `DecSet`, `BoundedSearch` |
| Lists: induction, maps, folds, membership, permutations | present | Kernel `Spaces.List` (imported, not re-proved), Quince `Combinatorics/Permutation`; original, statement list of Rocq Stdlib `Lists.Permutation`; UniMath `Combinatorics.Lists` is vector-encoded and has no permutations, not followed |
| Finite sums and products over lists and finite types | present | Quince `Hierarchy/RangeSum`, `Combinatorics/ListSum`, `FiniteSum`, `FiniteSumRing`, `Reals/Sum` (Stdlib `PartSum` names for the StatProofBook route); shapes from Mathlib `Algebra.BigOperators`; UniMath `Combinatorics.FiniteSequences` builds on `stn` and was not followed |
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
| Calculus on `R`ⁿ (c): second partials and the Hessian, symmetric for maps with continuous second partials; Taylor's theorem to second order; at a stationary point a positive definite Hessian gives a local minimum and a minimum gives a positive semidefinite Hessian | present | Quince `Analysis/SecondDifference`, `SecondPartials`, `LineDerivative`, `Taylor2`, `SecondOrder`; the Hessian as the rows of gradients of the partials, its symmetry from the second difference; positive definiteness as `hᵀ H h ≥ c \|h\|²`, the minimum strict in the quantitative form `f (x + h) ≥ f x + c \|h\|² / 4`; all under `ExcludedMiddle` except `LineDerivative`; original, Spivak, *Calculus on Manifolds*, chapter 2, and Apostol, *Mathematical Analysis*, chapters 12 and 13, for the statements |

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
| Expectation as a Lebesgue integral (a): the expectation of an integrable random variable, linear and monotone, given by the law; agreeing with the finite-space expectation above | present | Quince `Measure/ChangeOfVariables`, `Probability/LebesgueExpectation`, `FiniteLebesgue`; `expectation P f` the integral against `P` read in `[0, ∞]`; the law the image measure, so `E (g ∘ f)` is the expectation of `g` under it; a finite space a sum of Dirac measures on its discrete σ-algebra, where `expectation` is `expect`; under `ExcludedMiddle`; original, Folland, *Real Analysis*, section 10.1, and Durrett, section 1.6, for the statements; FormalML `ProbTheory/Expectation` not read |
| Expectation as a Lebesgue integral (b): a density on the line as a probability measure on the Borel sets; the expectation under it agreeing with the density expectation above | present | Quince `Measure/ExtendedToReal`, `WithDensity`, `Probability/DensityMeasure`; a Borel measurable density as Lebesgue measure with that density, total mass `1` by monotone convergence; the expectation of an integrable `g` the improper integral of `g` times the density, by dominated convergence; measurability is a hypothesis, the density record not carrying it; under `ExcludedMiddle` and `HasTrChoice 0 nat`; original, Folland, sections 2.4 and 10.1, for the statements |
| The strong law of large numbers (a): Markov's and Chebyshev's inequalities for the expectation; the expectation of a product of two independent integrable random variables the product of their expectations; the variance of a sum of pairwise independent random variables the sum of their variances | present | Quince `Probability/MarkovIntegral`, `IndependentSimple`, `IndependentNonneg`, `IndependentProduct`, `VarianceSum`; Markov's and Chebyshev's inequalities; `E (f g) = E f E g` for independent integrable `f`, `g`, first for simple functions, then by monotone convergence for non-negative ones, then by positive and negative parts; the variance of `Σ_{k < n} fₖ` for square-integrable pairwise independent `fₖ`; under `ExcludedMiddle`; original, Durrett, sections 1.6, 2.1 and 2.2, for the statements |
| The strong law of large numbers (b): for independent identically distributed random variables with a finite fourth moment, by Borel-Cantelli | present | Quince `Analysis/InverseSquares`, `SquareSums`, `Probability/StrongLawBounds`, `StrongLaw`, `StrongLawIID`; Rajchman's form for pairwise independent random variables with bounded variances, through Chebyshev at the squares, Markov for the gaps, `Σ 1/K²` and Borel-Cantelli; the row's statement as a corollary, with equal laws; under `ExcludedMiddle`; original, Chung, Theorem 5.1.2, and Durrett, Theorem 2.3.5, for the statements |
| The strong law of large numbers (c): with a finite mean, for pairwise independent identically distributed random variables (Etemadi) | present | Quince `Analysis/Cesaro`, `GeometricIndices`, `GeometricInterpolation`, `Probability/NullEvents`, `Truncation`, `EtemadiBounds`, `EtemadiNonneg`, `Etemadi`; Etemadi's truncation argument: Chebyshev along geometric indices, Borel-Cantelli, interpolation, then positive and negative parts; under `ExcludedMiddle`; original, Etemadi 1981 and Durrett, Theorem 2.4.1, for the statement |
| `Lᵖ` spaces of random variables (a1): real powers vanishing at zero; Young's inequality and the convexity of powers; `Lᵖ` functions for any measure, closed under sums for `1 ≤ p`, with Hölder's and Minkowski's inequalities; on a probability space `Lᵖ ⊆ Lʳ` for `r ≤ p`, the norms increasing with the exponent | present | Quince `Analysis/RealPower`, `PowerContinuity`, `Young`, `Measure/LpIntegrable`, `Holder` (original, Folland, Theorem 6.2), `Minkowski`, `Probability/LpRandom`; re-proved from FormalML `utils/RealAdd` and `ProbTheory/RandomVariableLpR` (classical, over Coquelicot); under `ExcludedMiddle`; Hölder and Minkowski with no almost-everywhere argument |
| `Lᵖ` spaces of random variables (a2): almost-everywhere equality; `Lᵖ` for `1 ≤ p` as the quotient by it, with its operations, a norm absolutely homogeneous, subadditive and zero only at zero, and a metric space | present | Quince `Measure/AlmostEverywhere`, `IntegralAE` (original, Folland, sections 2.2 and 6.1), `LpSpace` (re-proved from FormalML `ProbTheory/RandomVariableLpR`); the null set carried as data, so no choice; the integral in `[0, ∞]` respects almost-everywhere inequalities with no measurability; over the kernel's `Colimits.Quotient`; under `ExcludedMiddle` |
| `Lᵖ` spaces of random variables (a3): `L∞` with the essential supremum, Hölder's inequality for `1` and `∞`, and its quotient a metric space | present | Quince `Measure/EssentialSup`, `LinfIntegrable`, `LinfSpace` (re-proved from FormalML `ProbTheory/RandomVariableLinf`), `HolderLinf` (original, Folland, Theorem 6.8); the essential supremum the infimum of the non-negative essential bounds by the completeness axiom, attained almost everywhere; under `ExcludedMiddle` |
| `Lᵖ` spaces of random variables (a4): completeness of `Lᵖ` for `1 ≤ p` and of `L∞` (Riesz-Fischer) | present | Quince `Measure/AELimit` (original), `LpSums`, `LpTelescope`, `LpComplete`, `LinfComplete`, `LpSpaceComplete` (re-proved from FormalML `ProbTheory/RandomVariableLpR`, `RandomVariableLinf`); a Cauchy sequence of `Lᵖ` or `L∞` functions has a limit in the space, by a telescoping subsequence, Minkowski and monotone convergence, indices by bounded search; the quotients `Lp` and `Linf` complete metric spaces, representatives picked by countable choice (`HasTrChoice 0 nat`); under `ExcludedMiddle` |
| `Lᵖ` spaces of random variables (b): `L²` a Hilbert space | present | Quince `Measure/LpModule`, `L2Inner`, `L2Hilbert` (re-proved from FormalML `ProbTheory/RandomVariableLpR`, `RandomVariableL2`); `Lᵖ` a module for `1 ≤ p`, `∫ f g` an inner product on `L²` whose distance is the `L²` distance, complete under `HasTrChoice 0 nat`; under `ExcludedMiddle`; `Measure/` imports `Algebra/` (since 2026-10-19) |
| Conditional expectation (a): the conditional expectation of an `L²` random variable given a sub-σ-algebra, as the orthogonal projection onto its `L²` functions | present | Quince `Measure/SubSigma`, `L2Sub`, `CondExpL2` (re-proved from FormalML `ProbTheory/OrthoProject`, `ConditionalExpectation`); integrals over a sub-σ-algebra equal the ambient ones, its `L²` classes a closed subspace, and `cond_exp` the projection onto it: the defining property, uniqueness, linearity, idempotence and the norm bound; under `ExcludedMiddle` and `HasTrChoice 0 nat` |
| Conditional expectation (b1): the `L²` laws: non-negative and monotone, `\|E u\| ≤ E \|u\|`, self-adjoint; the tower law for nested sub-σ-algebras; bounded `G`-measurable factors pulled out; on a finite measure, the integrals over the sets of `G` preserved and characterising it, constants fixed, the `L¹` norm not increased | present | Quince `Measure/CondExpOrder`, `CondExpTower`, `CondExpSets` (re-proved from FormalML `ProbTheory/ConditionalExpectation`); non-negativity by testing against the negative part of a `G`-measurable representative, so over any measure; the tower and factor laws from the uniqueness of the projection; the set characterisation when every set has finite measure; under `ExcludedMiddle` and `HasTrChoice 0 nat` |
| Conditional expectation (b2): integrable random variables on a finite measure, as the `L¹` limit of the conditional expectations of their bounded truncations; characterised by the integrals over the sets of `G`; linear, monotone, `L¹` a contraction, the integral and constants kept; agreeing with (b1) on `L²`; the tower law | present | Quince `Measure/IntegrableSets`, `IntegrableTruncation`, `CondExpL1Exists`, `CondExpL1`, `CondExpL1Laws` (re-proved from FormalML `ProbTheory/ConditionalExpectation`); on the quotient `L¹`, defined by unique choice from mere existence; the truncations `f 1_{\|f\| ≤ n}` converge in `L¹` by dominated convergence; non-negativity a proposition on classes; the bounded pull-out law on `L¹` not yet proved; under `ExcludedMiddle` and `HasTrChoice 0 nat` |
| Conditional expectation (b3): non-negative `[0, ∞]`-valued random variables on a finite measure, as the increasing limit of the conditional expectations of their simple approximations; characterised by the integrals over the sets of `G`, unique almost everywhere, monotone, additive, the integral kept, the tower law; agreeing with (b2) on non-negative integrable functions | present | Quince `Measure/ExtendedSets`, `CondExpPosExists`, `CondExpPos` (re-proved from FormalML `ProbTheory/ConditionalExpectation`); a relation with mere existence and uniqueness almost everywhere, not a function, as `[0, ∞]`-valued functions have no quotient here; the approximations' conditional expectations made increasing everywhere by running maxima; scaling and the pull-out law in (b5); under `ExcludedMiddle` and `HasTrChoice 0 nat` |
| Conditional expectation (b4): the vector-valued case, componentwise: vectors of `L¹` classes, characterised by vector integrals over the sets of `G`; on functions unique almost everywhere; linear, monotone, the integrals and constants kept, the tower law; commuting with constant matrices | present | Quince `Measure/CondExpVector`, `CondExpVectorLaws` (re-proved from FormalML `ProbTheory/VectorConditionalExpectation`); `cond_exp1` a module homomorphism, so constant matrices commute with it; representatives by finite choice; the factor-out and Jensen laws not yet proved; under `ExcludedMiddle` and `HasTrChoice 0 nat` |
| Conditional expectation (b5): taking out what is known: a `G`-measurable `[0, ∞]`-valued factor comes out of the integral against a non-negative conditional expectation, and scaling; an integrable function of integral zero over the sets of `G` has integral zero against every `G`-measurable factor, bounded or not; the `L²` conditional expectation of a non-negative function is its `[0, ∞]` one; the conditional expectation of an independent indicator is its probability, with bounded known factors and finite sums | present | Quince `Measure/CondExpPosFactor` (re-proved from FormalML `ProbTheory/ConditionalExpectation`), `CondExpRealFactor`, `CondExpPosL2`, `Probability/CondExpIndependent` (original, following Williams, section 9.7); under `ExcludedMiddle`, and `HasTrChoice 0 nat` for the last two |
| Martingales (a): filtrations, adapted processes, martingales, sub- and supermartingales; stopping times and stopped processes; optional stopping | present | Quince `Probability/Filtration`, `Martingale`, `StoppedProcess`, `OptionalStopping` (re-proved from FormalML `ProbTheory/Martingale`, `MartingaleStopped`); martingales by integrals over the sets of the filtration, agreeing with `cond_exp1` on a finite measure; transforms by predictable sets; `nat`-valued stopping times; optional stopping for bounded times; under `ExcludedMiddle` |
| Martingales (b1): upcrossings of an interval by a real sequence, counted by a two-state automaton; for a submartingale the upcrossing states are predictable, `(Y - a)⁺` is a submartingale, and Doob's upcrossing inequality `(b - a) E U_n ≤ E (Y_n - a)⁺ - E (Y_0 - a)⁺` | present | Quince `Probability/Upcrossings`, `UpcrossingStates`, `UpcrossingInequality` (re-proved from FormalML `ProbTheory/MartingaleConvergence`); the automaton of Durrett, Theorem 4.2.10, for the upcrossing times; on a measure with every set of finite measure; under `ExcludedMiddle` |
| Martingales (b2): the martingale convergence theorem: an `L¹`-bounded submartingale converges almost everywhere to an integrable limit | present | Quince `Probability/Oscillation`, `UpcrossingCount`, `MartingaleConvergence` (re-proved from FormalML `ProbTheory/MartingaleConvergence`); no extended limits: a sequence infinitely often bounded crossing no grid interval often converges to its lower limit; counts finite almost everywhere by monotone convergence, `lim inf \|Y_n\|` by Fatou; the limit `ae_lim`, absolute integral at most the bound; every set of finite measure; under `ExcludedMiddle` |
| Concentration (a): sub-Gaussian random variables; Hoeffding's lemma; Hoeffding's inequality for sums of independent bounded variables; the union bound | present | Quince `Analysis/HoeffdingBound`, `Probability/SubGaussian`, `IndependentBlock`, `Hoeffding`; `E Π h k ∘ f k = Π E (h k ∘ f k)` for independent `f` by Dynkin's theorem, under `HasTrChoice 0 nat`; Hoeffding one- and two-sided, and for finitely many sums by `Probability/UnionBound`; under `ExcludedMiddle`; original, following Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013), and Vershynin, *High-Dimensional Probability* (2018), chapter 2 |
| Concentration (b1): the Azuma-Hoeffding inequality for martingales with bounded differences | present | `Probability/MartingaleDifference` (the conditional form of Hoeffding's lemma), `Probability/Azuma` (`Y n - Y 0` sub-Gaussian; the Azuma-Hoeffding and Azuma inequalities); original, following Williams, exercise E14.2 |
| Concentration (b2): McDiarmid's bounded-differences inequality, through the Doob martingale of a function of independent variables | absent | Original, following the same; needs (b1) and conditional expectation given the first variables of an independent sequence |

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
| The Stone-Weierstrass theorem (a): the Weierstrass approximation theorem, a continuous function on a closed interval a uniform limit of polynomial functions, through Bernstein polynomials | present | `Analysis/PolyFun` (polynomial functions), `Probability/Bernstein` (Bernstein polynomials and their error bound), `Probability/Weierstrass`; original, following Bernstein (1912) as in Feller, vol. II, VII.2, and Rudin, 7.26 |
| The Stone-Weierstrass theorem (b): a subalgebra of the continuous real functions on a compact space that separates points and contains the constants is uniformly dense | present | `Topology/RealContinuous` (continuous real functions on a metric space), `FunctionAlgebra` (`IsFunctionAlgebra`, the uniform closure, two-point interpolation), `Probability/ClosureLattice` (the closure a lattice, through (a)), `Probability/StoneWeierstrass`; on a compact metric space; under `ExcludedMiddle`; in `Probability/` with (a); original, following Rudin, 7.32, and Bourbaki, *General Topology*, X.4 |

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
| The Lebesgue integral (c): measurable functions into `R` and `[0, ∞]`, closed under sums, products and limits of sequences; simple functions, and the increasing simple approximation of a non-negative measurable function | present | Quince `Measure/RealDense`, `MeasurableReal`, `MeasurableExtended`, `SimpleFunction`, `SimpleApproximation`; real-valued: the ray criterion, constants, continuous images, maxima, sums, products, pointwise limits; `[0, ∞]`-valued: `of_real`, suprema of sequences, sums; approximants over grid levels rather than dyadic ones; under `ExcludedMiddle`; original, Folland, section 2.1, for the statements; FormalML `ProbTheory/RealRandomVariable`, `FunctionsToReal`, `SimpleExpectation` not read |
| The Lebesgue integral (d): the integral of non-negative simple functions and of non-negative measurable functions; the monotone convergence theorem; additivity, Fatou's lemma | present | Quince `Measure/ExtendedSupSet`, `ExtendedScaling`, `SimpleIntegral`, `SimpleRep`, `SimpleStandard`, `Integral`, `IntegralAdditive`; simple functions integrated through lists of coefficients and subsets, monotone in the value by splitting one subset at a time; `lintegral` the supremum over lists below the function; monotone convergence, additivity and Fatou's lemma under `ExcludedMiddle`; original, Folland, section 2.2, for the statements; FormalML `ProbTheory/RbarExpectation` not read |
| The Lebesgue integral (e1): integrable functions and their integral into `R`, linear and monotone | present | Quince `Measure/IntegralScaling`, `Integrable`, `IntegralLinear`; the integral of `c f` by monotone convergence; `IsIntegrable` with the integral of the absolute value finite; `integral` the difference of the parts' integrals, read as reals by `to_real`; under `ExcludedMiddle`; original, Folland, section 2.3, for the statements; FormalML `ProbTheory/Expectation` not read |
| The Lebesgue integral (e2): the dominated convergence theorem | present | Quince `Measure/ExtendedLimits`, `DominatedConvergence`; the limit integrable, and the integrals converging, by Fatou's lemma for `2 g` less the distance to the limit; under `ExcludedMiddle`; original, Folland, section 2.3 (Theorem 2.24), for the statement; FormalML `ProbTheory/Expectation` not read |
| The Lebesgue integral (e3): agreement with section 5's integral of a continuous function on `[a, b]` | present | Quince `Measure/IndicatorReal`, `LebesgueIntervals`, `LebesgueRiemann`, `LebesgueContinuous`; for `f` Borel measurable and bounded on bounded intervals, as a Riemann integrable or continuous function is, lower Darboux sums below and upper sums above the Lebesgue integral on `[a, b)`, so `RiemannInt` equals it, and the integral on `[a, b]`; under `ExcludedMiddle` and `HasTrChoice 0 nat`; original, Folland, section 2.4 (Theorem 2.28 a), for the statement |
| Dynkin's π-λ theorem: the λ-system generated by a π-system is the σ-algebra it generates; two finite measures that agree on a π-system agree on the σ-algebra it generates | present | Quince `Measure/PiLambda`, `Dynkin`, `SigmaTree`, `MeasureUnique`; the generated λ-system an intersection over the universe below, a π-system without resizing; finite measures agreeing on the whole space and a π-system agree; at every universe under `HasTrChoice 0 nat`, by well-founded trees; under `ExcludedMiddle`; re-proved from FormalML `ProbTheory/Dynkin`; Durrett, section 2.1 and appendix A, for the statements |
| The Lebesgue integral (f1): product σ-algebras, generated by measurable rectangles; the projections measurable; sections of measurable subsets measurable; for a finite measure `ν` the map `x ↦ ν(E_x)` measurable | present | Quince `Measure/ProductSigma`, `SectionMeasure`; the product σ-algebra generated by measurable rectangles; sections measurable, the subsets with measurable sections a σ-algebra; `x ↦ ν(E_x)` measurable for finite `ν` by Dynkin's theorem, rectangles giving two-valued maps; under `ExcludedMiddle`; original, Folland, section 2.5 (Proposition 2.34, Theorem 2.36), for the statements; FormalML `ProbTheory/ProductSpace` read for the shape |
| The Lebesgue integral (f2a): the product of two finite measures, `E ↦ ∫ ν(E_x) dμ`, a measure with `μ(A) ν(B)` on rectangles, the only one; `∫ μ(E^y) dν = ∫ ν(E_x) dμ` | present | Quince `Measure/ProductMeasure`, `ProductUnique`; `x ↦ ν(E_x)` measurable through `to_real ∘ ν`; a measure by monotone convergence; uniqueness by Dynkin's theorem under countable choice; the swapped iterated integral by uniqueness; finiteness on measurable subsets only; under `ExcludedMiddle`; original, Folland, section 2.5 (Theorem 2.36), for the statements; FormalML `ProbTheory/ProductSpace` read for the shape |
| The Lebesgue integral (f2b): the product measure extended to σ-finite measures | present | Quince `Measure/SigmaFinite`, `ProductSigmaFinite`, `ProductSigmaUnique`; σ-finite measures by an exhaustion carried as data; restrictions; for σ-finite `ν` the product a measure with `μ(A) ν(B)` on rectangles, by suprema of finite restrictions; for σ-finite `μ` too the only one, by the finite case on the exhaustions' rectangles, and the iterated integrals of an indicator equal; under `ExcludedMiddle`, countable choice; original, Folland, sections 1.3 and 2.5 (Theorem 2.36), for the statements |
| The Lebesgue integral (f3): Tonelli's theorem for non-negative measurable functions on a product of σ-finite measures | present | Quince `Measure/IteratedIntegral`, `Tonelli`; iterated integrals along a pairing `g : X -> Y -> Z`, so both orders on `X × Y` without swapping the factors, which would raise the product σ-algebra's universe; through indicators, simple representations and monotone convergence; the order over `X` first under countable choice; under `ExcludedMiddle`; original, Folland, section 2.5 (Theorem 2.37 a), for the statement |
| The Lebesgue integral (f4): Fubini's theorem for integrable functions on a product of σ-finite measures | present | Quince `Measure/IntegrableFinite`, `IteratedIntegrable`, `Fubini`; along a pairing as in (f3), so both orders without a swap; almost every slice integrable, the slice integrals integrable with integral `∫ f d(μ × ν)`, by (f3) on the positive and negative parts; the order over `X` first under countable choice; under `ExcludedMiddle`; original, Folland, section 2.5 (Theorem 2.37 b), for the statement; FormalML `ProbTheory/ProductSpaceDep` not read |

## 14. Optimisation (`theories/Optimization/`)

| Node | State | Sources |
| --- | --- | --- |
| Convex sets and convex functions on the reals; Jensen's inequality for finite convex combinations | present | Quince `Optimization/ConvexSet`, `ConvexFunction`, `Jensen`; convexity on a subset of `R`, combinations over `Reals/Sum`; no `ExcludedMiddle`; original, Boyd and Vandenberghe, *Convex Optimization*, chapters 2 and 3, for the statements |
| Convexity from derivatives: a non-negative second derivative gives convexity; at a stationary point a convex function has its minimum | present | Quince `Optimization/ConvexTangent` (no `ExcludedMiddle`), `SecondDerivative` (the second-order condition under `ExcludedMiddle`, by the mean value theorem); `exp` convex; original, Boyd and Vandenberghe, *Convex Optimization*, sections 3.1.3, 3.1.4 and 4.2.3, for the statements |
| Convex functions on `R`ⁿ and their gradients; least squares is convex | present | Quince `Optimization/ConvexVec`, `LeastSquaresConvex`; convexity on a convex subset of `fvec n`; with gradients, convex exactly when supported by them, by restriction to a segment; minimum at a stationary point; `‖A x - b‖²` supported by its gradient `2 Aᵀ (A x - b)`, so convex and minimised by the normal equations, over `R` without decidable equality; no `ExcludedMiddle`; original, Boyd and Vandenberghe, *Convex Optimization*, sections 3.1.3 and 4.2.3, for the statements |
| Gradient descent (a): `L`-smooth functions on `R`ⁿ and the descent lemma; gradient descent with step `1/L` decreasing the objective; the `O(1/t)` rate for smooth convex functions | present | Quince `Optimization/Smooth`, `GradientDescent`; smoothness as a Lipschitz gradient on squared norms, so no square root; the descent lemma by a non-positive derivative along the segment; the rate by induction on `t (f x_t - f xs) + L/2 \|x_t - xs\|²`; under `ExcludedMiddle`; original, following Garrigos and Gower, arXiv 2301.11235, and Nesterov, *Lectures on Convex Optimization* (2018) |
| Gradient descent (b): linear rates for strongly convex functions and under the Polyak-Łojasiewicz inequality | present | Quince `Optimization/GradientDescentLinear`; strong convexity and PL in gradient form, strong convexity giving PL; the values contract by `1 - μ/L` under PL, and the squared distance to a minimiser for strongly convex functions; under `ExcludedMiddle`; original, following the same and Karimi, Nutini and Schmidt (2016) |
| Stochastic gradient descent (a1): unbiased stochastic gradients of bounded variance; rates in expectation for smooth convex and strongly convex objectives | present | Quince `Optimization/StochasticStep`, `StochasticGradient`; random iterates on a probability space, the noise `G t - g (X t)` unbiased as orthogonal in expectation to the iterate and its gradient; the average gap `O(1/γT) + O(γσ²)` for smooth convex `f`, and `E \|X t - xs\|² ≤ (1 - γμ)^t E \|X 0 - xs\|² + γσ²/μ` for strongly convex `f`; under `ExcludedMiddle`; original, following Garrigos and Gower |
| Stochastic gradient descent (a2): (a1)'s unbiasedness from `E (G t \| F t) = g (X t)` for an iterate adapted to a filtration | present | Quince `Measure/CondExpRealFactor`, `Optimization/StochasticUnbiased`; the conditional expectation in integral form over the sets of `F t`, coordinatewise; an `F t`-measurable factor against a function with integral zero over those sets, by positive and negative parts and `Measure/CondExpPosFactor`, with no bound on the factor; integrability from the second moments of (a1); under `ExcludedMiddle`; original, following the same |
| Stochastic gradient descent (b): almost-sure convergence of SGD with step sizes `Σ γ² < ∞`, through the Robbins-Siegmund lemma | present | Quince `Analysis/RobbinsSiegmundPath`, `Probability/RobbinsSiegmund`, `Optimization/StochasticSets`, `StochasticAlmostSure`; the lemma from martingale convergence; the step bounded on the sets of `F t`; for smooth convex `f`, `\|X t - xs\|²` converging and `Σ γ t (f (X t) - f xs)` finite almost surely; for strongly convex `f` and `Σ γ = ∞`, `X t → xs` almost surely; original, Garrigos and Gower, arXiv 2301.11235, and Robbins and Siegmund (1971) |

## 15. Markov decision processes and reinforcement learning (`theories/MDP/`)

Long-run. Each node is split into sub-nodes before work starts.

| Node | State | Sources |
| --- | --- | --- |
| Finite probability mass functions (a): the monad: finitely supported mass functions on a type as weighted outcome lists; return and bind, the monad laws; map, the functor laws, the product; bind commuting up to permutation | present | Quince `MDP/Pmf`, `PmfFunctor` (re-proved from FormalML `CertRL/pmf_monad`); weights reals with a `for_all` non-negativity proof, equality from the outcome list, so the monad laws are list equations; no `ExcludedMiddle`; needs section 6's finite probability spaces row |
| Finite probability mass functions (b): expectation under a mass function: linear, monotone, bounded, constants fixed; the expectation of return and bind; Fubini for the product; termwise for limits and series; variance | present | Quince `MDP/PmfExpectation`, `PmfSeries`, `PmfVariance` (re-proved from FormalML `CertRL/pmf_monad`); limits as `Un_cv`, sums as `infinite_sum`; the total variance over a list of pairs; no `ExcludedMiddle`; needs (a) |
| Finite probability mass functions (c): a mass function as a discrete probability measure, its expectation the integral | present | Quince `MDP/PmfFinite`, `PmfMeasure` (re-proved from FormalML `CertRL/pmf_prob`); the finite space on the positions of the outcome list, its measure pushed forward to the discrete σ-algebra of any type; the Dirac measure under return; under `ExcludedMiddle` and `Univalence`; needs (b) and section 6's finite Lebesgue row |
| Markov decision processes (a): finite states and actions, decision rules and stationary policies, the discounted long-term value; the Bellman operator of a policy a contraction whose fixed point is its value, by section 12's Banach fixed point | present | Quince `MDP/Mdp`, `BellmanPolicy` (re-proved from FormalML `CertRL/mdp`), over `Analysis/FiniteMax` and `Topology/SupMetric` (the complete sup metric on functions of a finite type); no MDP record, the carriers section variables; no `ExcludedMiddle`; uniqueness and policy evaluation under `Funext`; needs mass functions (b) and section 12's contraction row |
| Markov decision processes (b1): the optimal Bellman operator, a maximum over the finitely many actions, a contraction; its fixed point, the optimal value, bounds the value of every decision rule and is the value of a greedy rule, which merely exists; value iteration converges to it | present | Quince `MDP/BellmanOptimal`, `OptimalPolicy` (re-proved from FormalML `CertRL/mdp`), over `Analysis/FiniteArgmax` (the maximum over a merely inhabited finite type); the optimal rule merely exists, by finite choice; no `ExcludedMiddle`; the fixed points under `Funext`; needs (a) |
| Markov decision processes (b2): policy improvement: a decision rule greedy for another's value is at least as good at every state | present | Quince `MDP/PolicyImprovement` (re-proved from FormalML `CertRL/mdp`); the improved rule merely exists; a rule greedy for its own value optimal, policy iteration's stopping criterion; no `ExcludedMiddle`; needs (b1) |
| Markov decision processes (b3): Q-values of a decision rule, the Bellman operator on Q-functions a contraction, and its fixed point the optimal value through the optimal Bellman operator | present | Quince `MDP/QValues` (re-proved from FormalML `CertRL/qvalues`, section `bellmanQbar`); Q-functions on the state-action pairs under `Topology/SupMetric`; the optimal Q-function's maximum the optimal value, a rule maximal for it optimal; no `ExcludedMiddle`; the fixed point under `Funext`; the stochastic Bellman operator left to the Q-learning row; needs (b1) |
| Markov decision processes (c): finite-horizon optimality by backward induction | present | Quince `MDP/FiniteHorizon`, `BackwardInduction` (re-proved from FormalML `CertRL/finite_time`); the value of a list of rules from a distribution, its sum form, the stationary case converging to the long-term value; the optimal `n`-step value by backward induction the maximum over lists of rules, attained merely; no `ExcludedMiddle`; under `Funext`; needs (b1) |
| Stochastic approximation (a1): finite products of reals over a range: positivity, splitting, monotonicity, factors at most 1; the exponential of a sum and the logarithm of a product; products tending to zero from any start and squared; positive products converging exactly when their log sums do; `∏ (1 - aₙ) → 0` for `aₙ ∈ [0, 1]` with divergent sum; the terms of a convergent series of squares tend to zero | present | Quince `Analysis/InfiniteProduct`, `ProductLogSum`, `ProductDivergent` (re-proved from FormalML `QLearn/infprod` lines 1-722 and 916-1108); over `Hierarchy/RangeSum`'s `prod_range` and section 5's `exp` and `ln`; divergence to `+∞` as `cv_infty`; no `ExcludedMiddle` |
| Stochastic approximation (a2): the deterministic Dvoretzky lemmas: `Vₙ₊₁ ≤ Gₙ Vₙ + σₙ` unrolled from any start; with positive `Gₙ`, `∏ Gₙ → 0`, segment products bounded and `Σ σₙ` finite, `Vₙ → 0`, the squared form an instance; the harmonic series and its generalisation diverge, the squares of the Robbins-Monro step sizes are summable; the Robbins-Monro step factor and the optimal step | present | Quince `Analysis/RecursionBound`, `HarmonicSeries`, `RobbinsMonro` (re-proved from FormalML `QLearn/infprod` lines 724-914 and 1109-2035); no maximum over starting points, the tail and the product made small in turn; the harmonic sums above `ln (n + 1)`; the optimal step a minimum by completing the square; no `ExcludedMiddle`; needs (a1) |
| Stochastic approximation (a3): Dvoretzky's theorem, the first form: `‖Xₙ₊₁ - θ‖² ≤ Fₙ² ‖Xₙ - θ‖² + ‖Yₙ‖²` when the noise has conditional expectation zero, so mean-square convergence to `θ`; the product bounds: `exp (-2y) ≤ 1 - y` on `[0, 1/2]`, `∏ (1 + aₙ)` bounded and `∏ (1 - aₙ)` converging to a positive limit for a convergent sum | present | Quince `Analysis/ProductBounds`, `MDP/DvoretzkyL2` (re-proved from FormalML `QLearn/Dvoretzky` lines 1-736); any sub-σ-algebra measuring `Tₙ (Xₙ)`, the cross term zero by the `L²` projection's defining property; the positive limit through log sums of a tail, merely existing; the product bounds without `ExcludedMiddle`, the mean-square theorem under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (a2) and section 6's conditional expectation (b2) row |
| Stochastic approximation (a4a): the deterministic lemma of Derman and Sacks: `ζₙ₊₁ ≤ max (aₙ, (1 + bₙ) ζₙ + δₙ - cₙ)` from some index on, with `aₙ → 0`, `Σ bₙ` and `Σ δₙ` convergent and `Σ cₙ` divergent, gives `ζₙ → 0`; summation by parts and Abel's inequality | present | Quince `Analysis/AbelSummation` (original), `DermanSacksCore`, `DermanSacks` (re-proved from FormalML `QLearn/Dvoretzky` lines 738-1521); the recursion divided by the products of `1 + bₙ`, the divided `δ` Cauchy by Abel's inequality; one invariant in place of a maximum over restart points; no `ExcludedMiddle`; needs (a3) |
| Stochastic approximation (a4b): Dvoretzky's theorem in the almost-sure form of Derman and Sacks: `Xₙ₊₁ = Tₙ + Yₙ` with `\|Tₙ\| ≤ max (αₙ, (1 + βₙ) \|Xₙ\| - γₙ)`, noise of conditional expectation zero and `Σ E Yₙ²` convergent, gives `Xₙ → 0` almost surely; thresholds for a convergent series; the series of square-integrable martingale differences converges almost surely | present | Quince `Analysis/SeriesThresholds`, `SignClamp`, `Probability/SmallNoise`, `MDP/DvoretzkyAS` (re-proved from FormalML `utils/Sums` and `QLearn/Dvoretzky` lines 1522-1904), `Probability/SquareMartingale` (original, by martingale convergence); the sign of `Tₙ` a clamp of `Tₙ / αₙ`; the conditional expectation the `L²` projection; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (a4a) and section 6's martingales (b) and strong law rows |
| Stochastic approximation (a4c): the extended, `θ`-centred and scaled forms of (a4b): `αₙ`, `βₙ`, `γₙ` random with their hypotheses almost sure; `Xₙ → θ` for bounds on `Tₙ - θ`; `\|Tₙ\| ≤ max (αₙ, (1 + βₙ - γₙ) \|Xₙ\|)` through a factor keeping `Σ γₙ` divergent | present | Quince `Analysis/DivergentScale`, `SignClamp`, `MDP/DvoretzkyExtended` (re-proved from FormalML `QLearn/Dvoretzky` lines 1905-2533 and `utils/Sums`), over `MDP/DvoretzkyAS`; one null set for every form; the scaling factor `1 / (1 + Σ γ)` explicit, so no choice over the sample space; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (a4b) |
| Stochastic approximation (a4d): the simple and history corollaries of (a4c): the process built from `X₀` by `Xₙ₊₁ = Tₙ + Yₙ`, its adaptedness derived, for random maps of `Xₙ` and of the history `X₀, ..., Xₙ` | present | Quince `Measure/SequenceSigma` (original), `MDP/DvoretzkySimple` (re-proved from FormalML `QLearn/Dvoretzky` lines 2529-3291, the history a sequence in place of a vector) |
| Stochastic approximation (a5): Dvoretzky's theorem with step sizes `α` and `β`: `Wₙ₊₁ = (1 - αₙ) Wₙ + βₙ wₙ` with `αₙ, βₙ ∈ [0, 1]`, `Σ αₙ = ∞` and the conditional second moment of `wₙ` at most `c` gives `Wₙ → 0` almost surely when `Σ E βₙ²` converges, when `Σ βₙ²` is bounded almost surely, or when its tails are; a measurable factor out of a non-negative conditional expectation | present | Quince `Measure/CondExpPosFactor`, `Probability/NoiseMoment`, `MDP/DvoretzkyAlphaBeta`, `DvoretzkyAlphaBetaBounds` (re-proved from FormalML `ProbTheory/ConditionalExpectation` and `QLearn/Dvoretzky` lines 3293-4167), through (a4c)'s scaled form with `γₙ = αₙ`; `βₙ` clamped to `[0, 1]` off a null set; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (a4d) |
| Stochastic approximation (b1): Tsitsiklis's lemma 1: (a5) for the process built from `W₀`, its adaptedness derived; the conditional second moments of the noise bounded by an adapted `Bₙ` that is bounded almost surely, by truncating the noise where `Bₙ` passes a level; `βₙ = αₙ` | present | Quince `Probability/BelowLevel`, `MDP/TsitsiklisLemma1`, `TsitsiklisTruncation` (re-proved from FormalML `QLearn/Tsitsiklis` lines 1-983); the truncated noise drives its own process, equal to `W` off the event where a `Bₙ` passes `k`; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (a5) |
| Stochastic approximation (b2): (b1) without `αₙ, βₙ ≤ 1`, the sums of `αₙ²` and `βₙ²` converging uniformly, by starting late | present | Quince `Measure/UniformAE`, `MDP/TsitsiklisShift` (re-proved from FormalML `QLearn/Tsitsiklis` lines 984-1108 and `QLearn/uniform_converge` lines 1-296); uniform convergence almost everywhere with its index given, since `ae` is no proposition; the terms of a uniformly convergent series of squares eventually at most 1; lemma 1 for the filtration shifted by `N`; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b1) |
| Stochastic approximation (b3a): Tsitsiklis's lemma 2: the averaging recursion restarted at `t₀` is uniformly small from late starts once the run from `0` converges, or once `αₜ → 0` and every run converges; the scalar sandwich: `x` between `-Yₜ + Wₜ` and `Yₜ + Wₜ`, the comparison sequence `Y` eventually below `bD + ε`, so `\|xₜ\| ≤ b (1 + 2ε) D` eventually | present | Quince `MDP/TsitsiklisLemma2`, `TsitsiklisSandwich` (re-proved from FormalML `QLearn/Tsitsiklis` lines 1110-2603); one statement for `α` and `β`; eventual bounds in place of `LimSup_seq`, the index merely existing at each point, so no choice over the sample space; over any measure; needs (b1) |
| Stochastic approximation (b3b): Tsitsiklis's lemma 3: the iterates of a vector process within `(1 ± Wₜ) G` while the scale `G` stays fixed; late times at which the running maximum is below the scale | present | Quince `MDP/TsitsiklisStarts`, `TsitsiklisLemma3` (re-proved from FormalML `QLearn/Tsitsiklis` lines 2604-3238); any finite index set in place of vectors; one statement for `α` and `β`; the late start found rather than assumed, so the running maximum does not diverge; late starts by the decidable order of the reals, without `ExcludedMiddle`; needs (b3a) |
| Stochastic approximation (b4a): the scale of Tsitsiklis's theorem 1: the running maximum `M` of a sequence and a scale `G` that moves up to `M` only when `M` passes `(1 + ε) G`, so `M ≤ (1 + ε) G` and `G` nondecreasing, adapted when the sequence is; constants with `β y + D ≤ γ max (y, G₀)` and `γ (1 + ε) ≤ 1`; a bounded factor measurable over the past keeps a noise's conditional expectation zero and comes out of its conditional second moment | present | Quince `MDP/TsitsiklisScale`, `TsitsiklisConstants`, `TsitsiklisNoise` (re-proved from FormalML `QLearn/Tsitsiklis` lines 3239-3740, inside `Tsitsiklis1`), `Measure/CondExpPosFactor` (the product of measurable maps to `[0, ∞]`); `G` rises to `M` itself, not to a power of `1 + ε`, so it is adapted as a maximum with an indicator; `ε = (1 - β)/2` with `γ (1 + ε) ≤ 1`; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b3b) |
| Stochastic approximation (b4b): Tsitsiklis's theorem 1: iterates `xₜ₊₁ = xₜ + αₜ (Fₜ(xₜ) - xₜ + wₜ)` over a finite index set with `‖Fₜ(x)‖ ≤ β ‖x‖ + D`, `β < 1`, noise of conditional expectation zero and conditional second moment at most `A + B maxⱼ≤ₜ ‖xⱼ‖²` are bounded almost surely | present | Quince `MDP/TsitsiklisNorm`, `TsitsiklisRuns`, `TsitsiklisTheorem1` (re-proved from FormalML `QLearn/Tsitsiklis` lines 3239-4217); coordinates `Fin n` in place of vectors; the drift any adapted sequence below `β ‖xₜ‖ + D`; the restarted runs of `wₜ/Gₜ` converge by lemma 1, so lemma 3's running maximum does not diverge and, being nondecreasing, is bounded; the bound merely exists at each point; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b4a) |
| Stochastic approximation (b4c): (b4b) with step sizes `α` and `β`, and with the sums of squares converging uniformly | present | Quince `MDP/TsitsiklisBeta`, `TsitsiklisRuns`, `TsitsiklisNorm` (re-proved from FormalML `QLearn/Tsitsiklis` lines 4218-6254, `Tsitsiklis1_Jaakkola_beta`, `_uniform`); `xₜ₊₁ = (1 - αₜ) xₜ + βₜ (Fₜ + wₜ)` with `0 ≤ β ≤ α ≤ 1` almost surely, bounded when `Σ βₜ²` is bounded and when its tails from some `N` are; lemma 3 applied pointwise off one null set; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b4b) and (b2) |
| Stochastic approximation (b4d): Tsitsiklis's theorem 3: bounded iterates of a pseudo-contraction with factor `β > 0` in the maximum norm converge to its fixed point almost surely, also with step sizes `α` and `β` | present | Quince `MDP/TsitsiklisContract`, `TsitsiklisTheorem3`, `TsitsiklisMomentBound` (re-proved from FormalML `QLearn/Tsitsiklis` lines 6255-7463); the shrinking bounds `c qᵏ` on one realization, deterministic, by lemma 2 and the sandwich of (b3a); the noise runs by lemma 1 with random bounds, `MDP/TsitsiklisTruncation` now taking its bound merely; the form with `α` and a fixed point an instance; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b4c) |
| Stochastic approximation (b4e): (b4d) for `β = 0` and in the form with the maximum norm of the error, and theorem 3 for any `β < 1` | present | Quince `MDP/TsitsiklisTheorem3Any` (re-proved from FormalML `QLearn/Tsitsiklis` lines 7464-8262); any factor `ρ < 1` enlarged to `(1 + ρ)/2`, so `ρ = 0` an instance rather than a separate run of lemma 1; coordinatewise and maximum-norm convergence over `Fin n` agree by finite choice; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b4d) |
| Stochastic approximation (b4f): theorems 1 and 3 together: the iterates of a contraction in the maximum norm with noise as in (b4b) converge almost surely to its fixed point, eventually and with step sizes `α` and `β` as the theorem of Jaakkola, Jordan and Singh uses | present | Quince `MDP/TsitsiklisCombined`, `TsitsiklisEventually` (re-proved from FormalML `QLearn/Tsitsiklis` lines 8263-9206); theorem 1 bounds the iterates, then the moment bound is adapted and bounded and theorem 3 for any factor applies; the eventual forms start the process at a given `N` over the shifted filtration, the moment bound `A + B ‖xₜ‖²` below that of the running maximum; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b4e) |
| Stochastic approximation (c1): the real analysis of Jaakkola, Jordan and Singh's lemma 3: `fₙ₊₁ = (1 - αₙ) fₙ + αₙ C` tends to `C` when `Σ αₙ` diverges; a margin `ε` with `γ ≤ 1/(1 + ε)`; `C/(1 + ε)ⁿ → 0`; `∏ (1 - yᵏ⁺¹)` between exponential bounds and near 1 for every length once `y` is small | present | Quince `Analysis/AveragingLimit`, `PowerProduct` (re-proved from FormalML `QLearn/jaakkola_vector` lines 728-1168 and 1789-1831 and `lim_add`); the products bounded uniformly in their length by the Weierstrass inequality, in place of the limit of the infinite product and of `exp (c y/(1 - y))` at 0; no `ExcludedMiddle`; needs (a1) |
| Stochastic approximation (c2): clipping a vector to the maximum-norm ball of radius `C`, measurably; Jaakkola, Jordan and Singh's lemma 2: for a positively homogeneous update the iterates tend to 0 almost surely when the clipped iterates do | present | Quince `MDP/JaakkolaClip`, `JaakkolaLemma2` (re-proved from FormalML `QLearn/jaakkola_vector` lines 1-727 and 2236-2363, the `_w` copies and `lemma2_almostG` off the path); the clip a scale by `/ max(‖v‖/C, 1)`, measurable by continuity; the clipped run a positive multiple of the run at every step, so no case on a zero iterate and no `ExcludedMiddle` outside the almost-everywhere form; needs (b4f) |
| Stochastic approximation (c3): the probabilistic steps of lemma 3: almost-sure convergence as tails within `ε` with probability at least `1 - ε`; the clipped recursion against (c1)'s averaging recursion; on an event of positive probability, iterated `k` times | present | Quince `MDP/JaakkolaCompare`, `JaakkolaTailProb` (re-proved from FormalML `QLearn/jaakkola_vector` lines 773-846 and 1170-1788 and `vecslln` lines 58-109 and 304-322, the vector strong law not on its path); the comparison pointwise; continuity from below on the event of the tail bound in place of conditioning, so no restricted probability space; `k` steps give the bound `C (1 + ε)⁻ᵏ` with probability `∏ⱼ₍ₖ (1 - εⱼ)`; under `ExcludedMiddle` and `Univalence`; needs (c1) and (c2) |
| Stochastic approximation (c4): lemma 3: the clipped recursion with `β ≤ α` and a factor below 1 tends to 0 almost surely, by continuity from above over the bounds `C/(1 + ε)ᵏ`; lemma 3 without clipping, by lemma 2 | present | Quince `MDP/JaakkolaLemma3`, `JaakkolaLemma3Full` (re-proved from FormalML `QLearn/jaakkola_vector` lines 1832-2235 and 2364-2465, the counterexamples of lines 2519-2839 off the path); continuity from above for each `ε`, then a union over `δ = 1/(m + 1)` of events of probability at least `1 - δ`, in place of limits of the products; under `ExcludedMiddle` and `Univalence`; needs (c3) |
| Stochastic approximation (c5a): the deterministic core of the theorem of Jaakkola, Jordan and Singh: the iterates the sum of a drift run and a noise run; where the noise run stays below `e`, the drift run once below `C e` stays there and above it is dominated by lemma 3's recursion with factor `γ (C + 1)/C`, so it falls below `C e` when that recursion tends to 0 | present | Quince `MDP/JaakkolaSplit`, `JaakkolaAbsorb` (re-proved from FormalML `QLearn/jaakkola_vector` lines 2994-3045, 3306-3411 and 3681-3944), pointwise; the drift and the noise any sequences; one invariant, below `C e` or dominated, by the decidable order of the reals; the noise small from some point on for each `e`, in place of probability at least `1 - e`; no `ExcludedMiddle`; needs (c4)'s recursion |
| Stochastic approximation (c5b): the theorem for almost surely bounded iterates: the noise run tends to 0 by Tsitsiklis's lemma 1 with a random bound, lemma 3's recursion from every start tends to 0, so the drift run falls below `C/(k + 1)` for every `k` | present | Quince `MDP/JaakkolaBounded` (re-proved from FormalML `QLearn/jaakkola_vector` lines 2936-3010, 3046-3305, 3412-3680 and 3945-4137); the drift and the noise given apart; the noise run by `MDP/TsitsiklisTruncation` with the random bound `A (1 + ‖xₜ‖)²`, lemma 3 from every start as countably many almost-sure events, so no events of probability `1 - ε`; with `Σ βₜ²` bounded and with its tails uniformly bounded; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (c5a), (c4) and (b2) |
| Stochastic approximation (c6): the theorem without the bound, by (b4c)'s theorem 1; eventually, and with uniformly converging sums of squares | present | Quince `MDP/JaakkolaUnbounded`, `JaakkolaEventually` (re-proved from FormalML `QLearn/jaakkola_vector` lines 4593-4602 and 4650-5325, lines 4138-4592 off the path); the moment bound `A (1 + ‖xₜ‖)²` below `2A + 2A Mₜ²` for theorem 1; the eventual form from a given `N` over the shifted filtration; uniform convergence of the sums of squares gives `αₜ ≤ 1` and tails of `Σ βₜ²` at most 1 from one `N` for every coordinate; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (c5b) |
| Stochastic approximation (c7): a contraction in a weighted maximum norm; the forms with `α = β` and for any dimension | present | Quince `MDP/JaakkolaWeighted`, `JaakkolaWeightedAlpha` (re-proved from FormalML `QLearn/jaakkola_vector` lines 5326-5996); the process rescaled coordinatewise by the weights, so (c6) applies in the plain maximum norm with variance constant `A (max_j W_j)²`; a constant out of a positive conditional expectation in `Measure/CondExpPosFactor`; coordinates `Fin n`, so one statement for every dimension; `α = β` a specialisation; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (c6) |
| Q-learning (a): the iterates: `Qₜ₊₁(s, a) = (1 - αₜ) Qₜ(s, a) + αₜ (r(s, a, s') + γ max_b Qₜ(s', b))` at a sampled next state `s'`; bounded by any `B` with `\|Q₀\| ≤ B` and `R + γB ≤ B` when `0 ≤ αₜ ≤ 1`; adapted when the samples are measurable one step on; a function of a finitely valued sample measurable | present | Quince `MDP/QLearnIterates`, `Measure/MeasurableSelect` (re-proved from FormalML `QLearn/Tsitsiklis` `qlearn_Q`, `qlearn_Q_rv`, `rv_qmin1`, lines 9207-9300 and 9440-10010) on section 15's MDPs, with the reward a function of the next state, so the sampled next state is the only randomness; needs Markov decision processes (b3) and stochastic approximation (c7) |
| Q-learning (b): the conditional expectation of the sampled target given the past is the Bellman operator on Q-functions applied to `Qₜ`, when each event `{s' = x}` is independent of the past with probability `t(s, a)(x)`; the noise has mean zero | present | Quince `MDP/QLearnNoise`, `MDP/PmfSelect`, `Probability/CondExpIndependent` (re-proved from FormalML `QLearn/jaakkola_vector` lines 6861-7094, the freezing lemma and identical distributions replaced); the sampled target a finite sum over next states of indicators times past-measurable bounded factors, so a factor comes out of the conditional expectation and no product space is needed; needs (a) |
| Q-learning (c): convergence of Q-learning to the fixed point of the Bellman operator on Q-functions, and so to the optimal Q-values, almost surely, when `Σ αₜ(s, a)` diverges and `Σ αₜ(s, a)²` is bounded, has bounded tails or converges uniformly; the conditional second moment of the noise | present | Quince `MDP/QLearnMoment`, `QLearnConverge`, `QLearnOptimal` (re-proved from FormalML `QLearn/jaakkola_vector` lines 6320-6556 and 6606-7582), `Measure/CondExpPosL2` (original); the iterates bounded by (a), so (c5b)'s bounded form with `β = α`, drift factor `(1 + γ)/2`; the noise's second moment exact, by (b)'s sum over next states; the pairs merely equivalent to `Fin n`, so the theorem holds merely; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; needs (b) |
| Temporal differences (a): tabular TD(0) policy evaluation converges almost surely to the policy's value, as a corollary of Jaakkola, Jordan and Singh | present | Quince `MDP/TemporalDifference`; original, following Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*; the iterates are Q-learning's on the MDP whose one action at each state is the rule's, so Q-learning (c)'s theorem applies with the rule's value as the fixed point; a next state sampled at every state; merely, under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat` |
| Temporal differences (b1): the expected update of linear TD under the stationary distribution `d` of a finite chain: the chain non-expansive in the `d`-weighted norm; the update strongly monotone, `(θ - θ')ᵀ (g θ - g θ') ≤ -(1 - γ) ‖Φ(θ - θ')‖²_d`, and `≤ -c ‖θ - θ'‖²` for independent features; the TD fixed point, the projected Bellman equation, unique | present | Quince `MDP/StationaryNorm`, `LinearTDMean`; original, following Tsitsiklis and Van Roy (1997), lemmas 1 and 3; Zhang, arXiv 2511.03618 (Lean), for statement shapes only; on `Pmf` expectations with features `Fin n -> R`, since `MDP/` imports no `LinearAlgebra/`; independence of the features is the hypothesis `c ‖u‖² ≤ ‖Φu‖²_d`; existence of the fixed point not proved, as section 11 lacks that a square matrix with trivial kernel is invertible |
| Temporal differences (b2): linear TD with i.i.d. sampling converges almost surely to the TD fixed point, by the Robbins-Siegmund lemma | present | Quince `MDP/FiniteSelect`, `LinearTDSample`, `LinearTDIterates`, `LinearTDNoise`, `LinearTDConverge`; original, following Tsitsiklis and Van Roy (1997) and Robbins and Siegmund (1971); each event `(sₖ, s'ₖ) = (x, y)` independent of the past with probability `d(x) t(x)(y)`; the noise orthogonal to the past by `Measure/CondExpRealFactor`; deterministic steps with `αₖ K₁ ≤ (1 - γ) c`, as the lemma has no factor `1 + aₖ` |
| Temporal differences (c1): geometric mixing of a chain under Doeblin's condition: the action of `n` steps keeps bounds and stationary expectations; every `m` steps the range of a function shrinks by `1 - δ`, so `\|(Pᵏᵐ⁺ʳ f)(s) - E_d f\| ≤ (1 - δ)ᵏ (b - a)`; for `0 < δ` the stationary expectations unique | present | Quince `MDP/ChainMixing`; original, following Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, theorem 4.9, and Meyn and Tweedie, chapter 16; bounds on functions stand in for the total-variation distance; existence of a stationary distribution, and Doeblin's condition from irreducibility and aperiodicity, not proved |
| Temporal differences (c2): the chain as a process: states `sₖ` adapted to a filtration with `P(sₖ₊₁ = y \| Fₖ) = t(sₖ)(y)`, and `E[f(sₖ₊ₙ) \| Fₖ] = (Pⁿ f)(sₖ)` | present | Quince `MDP/ChainProcess`, `ChainCondExp`; original, following Levin, Peres and Wilmer, section 1.1, and Williams, *Probability with Martingales*, chapter 9; the Markov property assumed in set form, `P(U ∩ {sₖ = x} ∩ {sₖ₊₁ = y}) = P(U ∩ {sₖ = x}) t(x)(y)` for `U` in `Fₖ`, and the conditional form derived; the law of `sₙ₊ₖ` that of `sₖ` moved `n` steps; existence of such a process not proved |
| Temporal differences (c3): the Poisson equation of a mixing chain: for `E_d g = 0`, `h = Σₙ Pⁿ g` converges geometrically, is bounded and solves `h - P h = g` | present | Quince `MDP/ChainPoissonBounds`, `ChainPoisson`; original, following Benveniste, Métivier and Priouret, *Adaptive Algorithms and Stochastic Approximations*, part II, chapter 2; for `g` in `[a, b]` under Doeblin's condition the tail after `k m` terms at most `(1 - δ)ᵏ m (b - a) / δ`; `E_d h = 0`, and bounded solutions unique up to a constant; no `ExcludedMiddle` |
| Temporal differences (c4a): the Markov noise of linear TD and its Poisson solution: on a finite chain under Doeblin's condition the centring `g - E_d g` of every function has a bounded Poisson solution; the update's conditional mean given the state, less its stationary mean, is affine in `θ` with centred coefficients, so its Poisson solution `Ĝ(θ, x)` is affine in `θ` with bounded coefficients | present | Quince `MDP/ChainPoissonFinite`, `LinearTDPoisson`; original, following Tsitsiklis and Van Roy (1997), section VI, and Benveniste, Métivier and Priouret, part II, chapter 2; no `ExcludedMiddle` |
| Temporal differences (c4b1): one step of linear TD at a transition `(x, y)`, pathwise: with `H(θ, x) = (θ - θ*)ᵀ Ĝ(θ, x)`, `‖θ' - θ*‖² + 2α' H(θ', y)` is `‖θ - θ*‖² + 2α H(θ, x)` plus `2α` times two noise terms of mean zero over `y ~ t(x)`, the drift `2α (θ - θ*)ᵀ td_mean θ`, `α² ‖d‖²` and a remainder `2(α' H(θ', y) - α H(θ, y))`; `H` and the remainder bounded by `(1 + ‖θ - θ*‖²)` times `1` and `α' α + (α - α')` | present | Quince `MDP/FiniteSelect` (dot-product bounds), `LinearTDChainStep`, `LinearTDChainBound`; original, following Tsitsiklis and Van Roy (1997), section VI, and Benveniste, Métivier and Priouret, part II, chapter 2; no `ExcludedMiddle` |
| Temporal differences (c4b2): linear TD along the chain, with non-increasing square-summable steps: the perturbed Lyapunov function `‖θₖ - θ*‖² + 2αₖ H(θₖ, sₖ)` satisfies an almost-supermartingale inequality in set form, the noise terms of (c4b1) having integral zero over the sets of `Fₖ` | present | Quince `MDP/ChainStepNoise` (the centred step indicator of a chain), `LinearTDChainIterates`, `LinearTDChainNoise`, `LinearTDChainSets`; for `0 ≤ αₖ₊₁ ≤ αₖ ≤ 1`, coefficients `βₖ (1 + Vₖ)` with `Σ βₖ` bounded by `Σ αₖ²` and `α₀`; `Wₖ` may be negative; original, following the same; under `ExcludedMiddle` |
| Temporal differences (c4c): linear TD along the chain converges almost surely to the TD fixed point, by the Robbins-Siegmund lemma | absent | Original, following Tsitsiklis and Van Roy (1997), theorem 1; needs (c4b) |
| Performance difference and simulation lemmas: the value gap of two policies as the expected advantage under the occupancy measure; value error from model error | absent | Original, following Kakade and Langford (2002) and Agarwal, Jiang, Kakade and Sun |
| Sample complexity (a): with a generative model, the plug-in model's values `ε`-accurate with high probability, by Hoeffding and the union bound | absent | Original, following Agarwal, Jiang, Kakade and Sun; needs section 6's concentration (a) and the simulation lemma |
| Sample complexity (b): the minimax bound of Azar, Munos and Kappen (2013); a far target | absent | Original, following Azar, Munos and Kappen; needs (a) |
| Policy gradient (a): softmax policies; the policy gradient theorem | absent | Original, following Sutton, McAllester, Singh and Mansour (2000); needs section 5's calculus on `R`ⁿ |
| Policy gradient (b): global convergence of exact softmax policy gradient, with rates | absent | Original, following Agarwal, Kakade, Lee and Mahajan (2021) and Mei et al. (2020); needs (a), section 14's gradient descent (a) and the performance difference lemma |

## 16. Multilinear algebra and tensors (`theories/Tensor/`)

Long-run. Each node is split into sub-nodes before work starts. Over a
commutative ring unless a row says otherwise.

| Node | State | Sources |
| --- | --- | --- |
| Tensor products (a): free modules on a set (finitely supported formal combinations), beyond section 9's finite rank; multilinear maps | present | Quince `Tensor/FormalSum`, `FreeModuleOn`, `FreeModuleOnRec`, `Multilinear`, `Algebra/Bilinear` (original; Mathlib `LinearAlgebra.Finsupp`, `LinearAlgebra.Multilinear` for the shapes); the free module on any type the set quotient of formal sums by swapping, merging and dropping terms, so no decidable equality; its universal property; on `Fin n` isomorphic to section 9's `fvec n`; `Topology/BilinearForm`'s `IsBilinear` now `Algebra/Bilinear`'s |
| Tensor products (b): the tensor product of two modules by its universal property, as a quotient of the free module on their product; symmetry, associativity, the unit, functoriality | present | Quince `Tensor/TensorProduct`, `TensorRec`, `TensorFunctor`, `TensorUnit`, `TensorAssoc`; re-proved from Coq-HoTT `Algebra.AbGroups.TensorProduct` (abelian groups extended to modules over a commutative ring); Mathlib `LinearAlgebra.TensorProduct` for the statement shapes |
| Tensor products (c): the tensor product of free modules of finite rank is free with the product rank; the Kronecker product of matrices represents the tensor product of linear maps | present | Quince `Tensor/TensorFree`, `KroneckerProduct` (original; Mathlib `Basis.tensorProduct`, `Matrix.kroneckerMap` for the shapes); `Rᵐ ⊗ Rⁿ ≃ Rᵐⁿ` through `Combinatorics/FinArith`'s `equiv_fin_mul`; the mixed product law from functoriality, with no sum reindexed |
| Tensors as arrays: a tensor of shape `[n₁, ..., nₖ]` as a function on index tuples; outer product, contraction, permutation of indices, reshaping; Einstein summation as contraction; the matrix product and the trace as contractions; agreement with (c) | present | Quince `Tensor/Shape`, `TensorArray`, `Contraction` (original; numpy's `einsum`, `reshape`, `transpose` for the shapes); reshaping and transposition as pullbacks along index maps; transpositions of adjacent indices generate the permutations; the Einstein summations hold by computation |
| The tensor algebra (a): algebras over a commutative ring; the free algebra on the words of a module; the tensor algebra as its quotient by multilinearity in each letter, with its universal property among algebras | present | Quince `Algebra/AlgebraOver`, `Tensor/FreeAlgebra`, `TensorAlgebra`, `TensorAlgebraRec` (original; Mathlib `TensorAlgebra`, `FreeAlgebra` for the shapes); the free algebra the free module on words; `T(M)` its quotient by the generated two-sided ideal, through section 9's quotient ring |
| The tensor algebra (b): the symmetric and exterior algebras as its quotients by the ideals generated by `u ⊗ v - v ⊗ u` and by `u ⊗ u`; their universal properties among commutative algebras and for maps squaring to zero | absent | Original; needs (a) and section 9's generated ideals; Mathlib `LinearAlgebra.SymmetricAlgebra`, `LinearAlgebra.ExteriorAlgebra.Basic` for the shapes |
| The top exterior power of `Fⁿ` is free of rank one, and the determinant is the induced map, agreeing with section 11's Leibniz determinant | absent | Original; needs the tensor algebra row (b) above and section 11's determinant rows |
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

## 19. Categorical logic and proof theory (`theories/Logic/`)

Future work. Each node is split into sub-nodes before work starts.
Intuitionistic logic comes first; a classical result takes
`ExcludedMiddle` as a section hypothesis.

| Node | State | Sources |
| --- | --- | --- |
| Propositional and first-order logic: formulas over a signature with de Bruijn binders; natural deduction and the sequent calculus G3, intuitionistic and classical, proved equivalent; the Lindenbaum-Tarski algebra; intuitionistic propositional logic sound and complete for Heyting algebras, classical for Boolean algebras | absent | Original, following Troelstra and Schwichtenberg, *Basic Proof Theory* (2nd ed., 2000), and Forster, Kirst and Wehr, "Completeness theorems for first-order logic analysed in constructive type theory" (2021), for the binders and the constructive analysis; needs section 1's Heyting and Boolean row |
| Cut elimination: weakening, contraction and cut admissible in G3, propositional then first-order; the subformula property; consistency and the disjunction and existence properties as corollaries; normalisation of natural deduction | absent | Original, following Troelstra and Schwichtenberg, and Negri and von Plato, *Structural Proof Theory* (2001); Herbelin and Lee, "Forcing-based cut-elimination for Gentzen-style intuitionistic sequent calculus" (2009), for a semantic proof through Kripke models; needs the row above, and section 17's abstract rewriting row for normalisation |
| Kripke semantics and translations: intuitionistic logic sound and complete for Kripke models, constructively as far as the analysis allows; the Gödel-Gentzen negative translation and Glivenko's theorem | absent | Original, following Forster, Kirst and Wehr (2021), and Troelstra and van Dalen, *Constructivism in Mathematics*, volume 1 (1988); needs the first row |
| Proofs as morphisms: the ⊤, ∧, → fragment of natural deduction as the simply typed λ-calculus with products; βη-equality of proofs; soundness and completeness for cartesian closed categories through the term model; Heyting algebras as thin cartesian closed categories | absent | Original, following Lambek and Scott, *Introduction to Higher Order Categorical Logic* (1986), part I; needs the first row and section 7's cartesian closed row; the term model is the free cartesian closed category of section 17's gluing row, built once |
| Subobjects and regular logic: subobject posets, pullback as substitution, images; regular categories, the ⊤, ∧, ∃, = fragment sound and complete for them through the syntactic category; coherent categories with ∨, Heyting categories with → and ∀ | absent | UniMath `CategoryTheory.Subobjects`, `RegularAndExact.RegularCategory`, `RegularEpi`; original for the logic, following Butz, "Regular categories and regular logic" (BRICS LS-98-2, 1998), and Johnstone, *Sketches of an Elephant* (2002), A1.3, A1.4 and D1; needs the first row and section 7's limits row; section 7's abelian row (d) has not ported the image factorisation |
| Hyperdoctrines: Heyting algebras indexed over a category with products, quantifiers adjoint to substitution, the Beck-Chevalley condition; intuitionistic first-order logic with equality sound for them; the hyperdoctrine of subobjects of a Heyting category and of a complete Heyting algebra; triposes and the tripos-to-topos construction as the far target | absent | UniMath `CategoryTheory.Hyperdoctrines` (`Hyperdoctrine`, `FirstOrderHyperdoctrine`, `HValuedSets`, `Tripos`, `TriposToTopos`); Lawvere, "Adjointness in foundations" (1969), and Pitts, "Tripos theory in retrospect" (2002), for the statements; needs the row above and section 7's adjunction row |
| Elementary toposes: subobject classifiers, power objects, the internal Heyting algebra of truth values; sets a topos, with propositional resizing as a hypothesis, as `Topology/Hausdorff` takes it | absent | UniMath `CategoryTheory.SubobjectClassifier`, `ElementaryTopos`; Mac Lane and Moerdijk, *Sheaves in Geometry and Logic* (1992), for the statements; needs section 7's cartesian closed row and the subobjects row |
| Incompleteness and ordinal analysis: Robinson arithmetic essentially incomplete and undecidable, through synthetic computability with Church's thesis as a hypothesis; ordinal notations below ε₀, well-founded; Gentzen's consistency proof for Peano arithmetic as the far target | absent | Original, following Kirst and Peters, "Gödel's theorem without tears: essential incompleteness in synthetic computability" (CSL 2023), and O'Connor, "Essential incompleteness of arithmetic verified by Coq" (2005); Castéran et al., *Hydra Battles in Coq* (`coq-hydra-battles`), for the ordinal notations; needs the first two rows and section 18's machine-model row |

## 20. Statistical learning theory (`theories/Learning/`)

Future work. Each node is split into sub-nodes before work starts.
General reference: Shalev-Shwartz and Ben-David, *Understanding Machine
Learning* (2014). Lean and Isabelle developments named here are for
statement shapes only, unless a batch passes them through the license
gate.

| Node | State | Sources |
| --- | --- | --- |
| PAC learning (a): finite hypothesis classes; empirical risk minimisation learns in the realizable case | absent | Original, following Shalev-Shwartz and Ben-David, chapter 2; Tassarotti et al., CPP 2021, for the measurability side; needs section 6's concentration (a) |
| PAC learning (b): the agnostic case, by Hoeffding and the union bound | absent | Original, following Shalev-Shwartz and Ben-David, chapter 4; needs (a) |
| VC dimension (a): shattering, the growth function and the VC dimension; the Sauer-Shelah lemma | absent | Original, following Shalev-Shwartz and Ben-David, chapter 6; needs section 4's finite types |
| VC dimension (b): uniform convergence, and so agnostic PAC learnability, for classes of finite VC dimension | absent | Original, following the same, chapters 6 and 28; needs (a) and section 6's concentration (b) |
| Rademacher complexity (a): empirical and expected Rademacher complexity; symmetrisation; the generalisation bound through McDiarmid's inequality | absent | Original, following Shalev-Shwartz and Ben-David, chapter 26; needs section 6's concentration (b) |
| Rademacher complexity (b): Massart's finite-class lemma; bounded-norm linear predictors | absent | Original, following the same; Sonoda et al., arXiv 2503.19605, for statement shapes; needs (a) |
| Online learning and bandits (a): prediction with expert advice; the regret of Hedge | absent | Original, following Lattimore and Szepesvári, *Bandit Algorithms* (2020) |
| Online learning and bandits (b): stochastic bandits; the regret of explore-then-commit and of UCB | absent | Original, following Lattimore and Szepesvári; LeanBandits for statement shapes; needs section 6's concentration (a) |
| PAC-Bayes bounds: McAllester's bound over a prior and posterior on hypotheses | absent | Original, following McAllester (1999); needs section 6's Kullback-Leibler rows and concentration (a) |

## 21. Theory of deep networks (`theories/DeepLearning/`)

Future work. Each node is split into sub-nodes before work starts.
General references: Telgarsky's deep learning theory lecture notes;
Bach, *Learning Theory from First Principles* (2024). Searches on
2026-10-19 found Lean and Isabelle developments for some rows and none
in Rocq.

| Node | State | Sources |
| --- | --- | --- |
| Feedforward networks: layers, activations and networks as composites of affine maps, over section 16's tensor rows | absent | Original, following Telgarsky's notes; needs section 16's tensors as arrays |
| ReLU networks in one dimension: exactly the continuous piecewise-linear functions; dense in the continuous functions on an interval | absent | Original, following Telgarsky's notes; needs the row above |
| Universal approximation (a): sigmoidal networks on an interval, constructively | absent | Original, following Costarelli and Spigler; the AFP entry Sigmoid_Universal_Approximation (BSD), arXiv 2512.03635, for statement shapes |
| Universal approximation (b): several variables, through the Stone-Weierstrass theorem | absent | Original, following Bach, chapter 9; needs (a) and section 12's Stone-Weierstrass row (b) |
| Depth separation: a function computed by a deep ReLU network that shallow networks of subexponential width cannot approximate | absent | Original, following Telgarsky, COLT 2016; needs the ReLU row |
| Generalisation of norm-bounded networks by Rademacher complexity | absent | Original, following Bartlett and Mendelson (2002) and Golowich, Rakhlin and Shamir (2018); needs section 20's Rademacher complexity (b) |
| Implicit bias: gradient descent on separable logistic regression converges in direction to the maximum-margin separator | absent | Original, following Soudry et al., JMLR 2018; needs section 14's gradient descent (a) |
| Far targets: convergence of gradient descent for over-parametrised networks; the neural tangent kernel | absent | Original, following Du et al., ICLR 2019, and Jacot, Gabriel and Hongler (2018) |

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
import above the line.

Fixed on 2026-10-19: broken table rows in this map. GitHub-flavoured
Markdown splits a row at every unescaped `|`, even inside a code span;
the eight rows that wrote an absolute value with pipes, and 24 rows of
the ledger, now write the pipe as `\|`, and one ledger row lacking its
closing pipe has it. `scripts/check_standards.sh` now fails on a table
row of `docs/` whose unescaped pipes differ in number from its header's.

Fixed on 2026-10-19, from the review of section 1: sixteen lemmas of
`Reals/Axioms`, `Reals/Inequalities` and `Reals/Pow` that re-proved
what `Hierarchy/OrderedRing`, `OrderedField`, `OrderedSquares` and
`Power` prove for every ordered field or commutative monoid
(`Rle_lt_trans`, `Rmult_le_compat_l`, `Rinv_pos`, `pow_mult_distrib`
and twelve more) are now those lemmas at `R`, with names and statements
unchanged.

Fixed on 2026-10-19, from the review of section 1: `Rmax` and `Rmin`,
defined in `Reals/MinMax` by `Rle_lt_dec` beside
`Hierarchy/DecidablePseudoOrder`'s `dec_max` and `dec_min`, are now
those at `R`, and `R`'s lattice order and lattice are instances for
them. The non-strict bounds, commutativity and the comparisons of
`Reals/MinMax` are the lattice-order laws at `R`, with names and
statements unchanged; `Rmax_assoc` moved there from `Analysis/FiniteMax`
and is a lattice law, as is the new `Rmin_assoc`.

Fixed on 2026-10-20, from the review of section 2: nine lemmas of
`Numbers/RationalsMinMax` that re-proved at `Q` what
`Hierarchy/OrderedRing`, `OrderedField` and `OrderedSquares` prove for
every ordered field (`Q_lt_le_trans`, `Q_le_lt_trans`, `Q_lt_sub_pos`,
`Q_le_sub_nonneg`, `Q_plus_le_r`, `Q_plus_le_compat`, `Q_mult_le_l`,
`Q_mult_le_r`, `Q_inv_pos`) are now those lemmas at `Q`, with names,
statements and `Print Assumptions` unchanged.

Fixed on 2026-10-20, from the review of section 2: `Q_min` and
`Q_max`, defined in `Numbers/RationalsMinMax` by `Q_le_lt_dec` beside
the `dec_min` and `dec_max` that `Numbers/RationalsConstructive` took
as the meet and join of `Q`, are now `dec_min` and `dec_max` at `Q`,
and `Q`'s lattice order and lattice are instances for them;
`RationalsConstructive` uses them. The four non-strict bounds are the
lattice-order laws at `Q`, with names and statements unchanged.

Fixed on 2026-10-20, from the review of section 2: `for_all_app`,
proved in both `Numbers/FourierMotzkin` and `MDP/Pmf`, is proved once
in `Combinatorics/ListConcat` and used by both.

Fixed on 2026-10-20, from the review of section 3: monotonicity of
maps between DCPOs. `OrderTheory/ScottContinuous`'s `is_monotone` is
`MonotoneMaps`' `is_monotone_po` at `dcpo_partial_order`, and
`DepProductDCPO`'s `MonotoneMapDCPO` is `MonotoneMap` there, with its
constructor and projections kept by name; `Pataraia`'s copies of
`id_monotone_map` and `comp_monotone_map` are `MonotoneMaps`' at
`dcpo_partial_order X`. Every other statement is unchanged. The
injections of sums of DCPOs (`inl_is_monotone`, `sigma_in_is_monotone`)
have no partial-order counterpart and stay.

Fixed on 2026-10-20, from the review of section 3: upper bounds of a
family. `OrderTheory/DCPOs`' `is_upperbound R D` is
`Hierarchy/CompleteLattice`'s `is_upper_bound` at `Le := R`, with
`is_least_upperbound` and its statements unchanged; the `sup` of a
complete lattice is a least upper bound in its order, so every complete
lattice is a DCPO (`OrderTheory/CompleteLatticeDCPO`). `HPropDCPO`'s `hprop_exists` is `sup` at
`HProp`; its least-upper-bound proof stays, as its order is
implication, not the lattice order.

Fixed on 2026-10-20, from the review of section 4: monoid laws of
finite sums proved twice. `Algebra/PairSums`' `sum_fin_zero` and
`sum_fin_plus`, `Algebra/FreeModule`'s `sum_fin_single` and
`LinearAlgebra/PermSum`'s `fsum_single` are deleted; their callers use
`Combinatorics/FiniteSum`'s lemmas of the same names, whose statements
are the same but whose explicit arguments come in the order function,
then point, so fourteen call sites swap two arguments.

Fixed on 2026-10-20, from the review of section 4: ring laws of
finite sums restated at each layer. `Combinatorics/FiniteSumRing`
states once, over `Hierarchy/Ring`'s `IsRing`, that a constant factor
comes out of `sum_fin` and `fsum` on either side and that sums commute
with negation and difference, and `Combinatorics/FiniteSum` now has the
swap laws `sum_fin_swap` and `fsum_swap`. The copies of the same names
in `Algebra/Matrix`, `Algebra/PairSums`, `LinearAlgebra/FunSum`,
`LinearAlgebra/PermSum`, `Analysis/Taylor2` and `MDP/FiniteSelect` are
deleted, their callers importing the new file; `Probability/FiniteSpace`'s
`sum_fin_scal` and `fsum_scal`, `PermSum`'s `fsum_scale` and `FunSum`'s
`fsum_scale_r`, which state a law in the other direction, are now one
line from it, with names and statements unchanged.

Fixed on 2026-10-20, from the review of section 4: order laws of
finite sums restated at each layer. `Combinatorics/FiniteSumRing`
states once, over `Hierarchy/OrderedRing`'s `IsOrderedRing`, that
`sum_fin` and `fsum` are monotone (`sum_fin_le`, `fsum_le`), non-negative
on non-negative terms (`sum_fin_nonneg`, `fsum_nonneg`) and bound each
such term (`sum_fin_term_le`, `fsum_term_le`). The copies of the same
names and statements in `Analysis/VectorBounds`,
`LinearAlgebra/EuclideanNorm`, `Probability/FiniteSpace` and
`MDP/FiniteSelect` are deleted; two pairs of them, `sum_fin_le` and
`fsum_le`, had clashed in the files importing both.

None is open from the review of section 4.

Fixed on 2026-10-20, from the review of section 5: series and limit
lemmas proved twice. `Analysis/SquareSums`' `Rabs_sum_range_le` and
`Analysis/SignClamp`'s `Un_cv_abs_0` are deleted for the copies in
`AbsoluteSeries` and `PowLimit`. `ProductBounds`' tails of series
(`sum_range_split_tail`, `infinite_sum_tail`, `sum_range_le_lim`) moved
to `AbsoluteSeries`, since `ProductBounds` imports the `exp` and `ln`
stubs; `UniformConvergence`'s `sum_le_limit` is one line from
`sum_range_le_lim`, and `MDP/Mdp`'s `infinite_sum_tail`, which clashed
with it by name, is deleted, `ltv_corec` using the general tail at
`N = 1`. Names and statements of the kept lemmas are unchanged.

Fixed on 2026-10-20, from the review of section 5: the tangent line of
`exp` proved twice. `exp_tangent` (`exp m * (1 + (x - m)) ≤ exp x`) is
proved once, in `Analysis/Exp`; `Analysis/Young`'s copy and
`Optimization/SecondDerivative`'s `exp_tangent`
(`exp x + exp x * (y - x) ≤ exp y`, used only by `convex_exp`) are
deleted.

Fixed on 2026-10-20, from the review of section 5:
`Analysis/HoeffdingBound` over the line guideline. Its
`increasing_of_deriv` moved to `Analysis/MeanValue`, beside
`derive_increasing_interv`; the file has 234 lines.

None is open from the review of section 5.

Fixed on 2026-10-20, from the review of section 6: section 6's rows
lagging its files. Row (b3) no longer says scaling and the pull-out law
are unproved, and row (b5) names `Measure/CondExpPosFactor`,
`CondExpRealFactor`, `CondExpPosL2` and `Probability/CondExpIndependent`;
the backlog's `HasTrChoice 0 nat` line names the files that take the
hypothesis now that conditional expectation has landed.

Fixed on 2026-10-20, from the review of section 6: indicator algebra
proved in several files. `rind A x * rind B x = rind (A ⊓ B) x`
(`rind_meet`), `rind A x * rind A x = rind A x` (`rind_square`),
`Rabs (rind A x) ≤ 1` (`rind_abs`) and `rind A x ≤ 1` (`rind_le_one`)
are proved once, in `Measure/IndicatorReal`; the copies in
`Probability/IndependentSimple`, `CondExpIndependent`, `BelowLevel`,
`Measure/CondExpSets`, `Optimization/StochasticSets`, `MDP/LinearTDNoise`
and `ChainStepNoise` are deleted, the last three's `rind_mult_self`,
`rind_meet_mult` and `rind_abs_le` renamed at their uses, and
`StoppedProcess`, `UpcrossingStates` and `Truncation` no longer import
`IndependentSimple`.

Fixed on 2026-10-20, from the review of section 6: lemmas of
`Probability/` proved twice. `MarkovIntegral`'s `integrable_bounded`
and `StrongLaw`'s `prob_join_le` are deleted for `LebesgueExpectation`'s
and `ProbabilityMeasure`'s; `measurable_sum_range` is proved once, in
`LebesgueExpectation`, which `Hoeffding` and `StrongLawBounds` import;
`of_real_ne_infty` moved to `Measure/ExtendedSeries`, beside `of_real`
(below which `ExtendedReal` lies), and `MartingaleConvergence`'s
`of_real_finite` is deleted, its uses renamed.

Fixed on 2026-10-20, from the review of section 6: real inequalities
proved in several layers. `Rabs (a * b) ≤ a * a + b * b`
(`abs_mult_le_squares`) and `0 ≤ a ≤ Rabs d -> a * a ≤ d * d`
(`sqr_le_of_abs`) are proved once, in `Reals/AbsTriangle` beside
`Rabs_mult`, and `INR (n + m) = INR n + INR m` (`INR_add`) once, in
`Reals/Axioms` beside `INR_of_nat`. The copies in `Measure/L2Inner`,
`Probability/VarianceSum`, `Probability/Markov`, `StrongLawBounds`,
`Optimization/StochasticUnbiased`, `StatsBook/StatsLibBin`,
`Analysis/ExpBinomial` and `Analysis/SquareSums` are deleted, and the
names `Rabs_mult_le_squares`, `square_ge`, `INR_plus` and `INR_add_nat`
renamed at their uses.

Fixed on 2026-10-20, from the review of section 6:
`Probability/MartingaleDifference`'s `orthogonal_of_sets` is
`Measure/CondExpRealFactor`'s `integral_factor_of_sets` at the
probability measure, `D` being integrable since it is in `L²`, in place
of a proof through the `L²` conditional expectation; its local
`measurable_of_sub` is deleted for `Measure/CondExpPos`'. Statements are
unchanged, and `Print Assumptions orthogonal_of_sets` lost `exp_0` and
`exp_ineq1_le`.

Fixed on 2026-10-20, from the review of section 6: `StatsBook/`'s
copies of order lemmas. `BernVarrange`, `BoolIneq`, `CorrRange` and
`VarNonneg` import `Reals/Inequalities` and `Hierarchy/OrderedSquares`
and use their `Ropp_lt_0`, `Rlt_0_2`, `Rlt_not_le`, `Rle_0_sqr`,
`Rmult_lt_0_compat` and `sub_nonneg_of_le`; the fourteen helpers are
deleted. `0 ≤ y -> a - y ≤ a`, which two of them called
`Rle_sub_nonneg`, is `Reals/Inequalities`' `Rminus_le_self`. The
theorems' statements are unchanged.

Fixed on 2026-10-20, from the review of section 6: `StatsBook/`
stating one thing twice. `cond_prob`, `bayes_factor` and `rsq` are
defined once, in the new `StatsBook/StatsLibRatios`, for `BayesRule` and
`ProbInd` (whose `cond_prob_ind` is gone), `BfTrans` and `LbfDer`, and
`FstatRsq` and `RsqResvar` (whose `rsq_rss` is gone); `variance` is
`StatsLibCov`'s in `VarMean`, and the centred form is `StatsLibCov`'s
`var_centered`, `MomcentSecond`'s `momcent2` being gone. `VarMean`'s
`var_mean`, `ProbExh2`'s `prob_exh2` and the `Dmi*` theorems are one
line from `MomcentSecond`, `ProbExh` and the `Cmi*` files, as `BinMean`
and `BinVar` already were from `StatsLibBin`. `BernVarrange`'s
definition `bern_var` is gone: `bern_var_range` is stated of
`StatsLibBern`'s `Var_bern` and rewrites by `BernVar`'s `bern_var`, and
`BinVarrange` follows. Statements changed only by these names.

Fixed on 2026-10-20, from the review of section 6: `StatsBook/StatsLibRange`
restating `StatsLibList` over index ranges. `range_mean f n` and
`range_sse c f n` are `StatsLibList`'s `mean` and `sse` of
`range_list f n`, the list `list_map f (seq n)`, read as a range sum
through `Combinatorics/ListSum`'s `fold_range_list`
(`range_mean_sum`, `range_sse_sum`); `sum_range_sub_const`,
`range_centered_zero`, `range_sse_shift` and `range_sse_decomp_mean`
are derived from the list lemmas, with statements unchanged.
`sum_range2_swap` is deleted for `Hierarchy/RangeSum`'s
`fold_range_swap`, which `Anova2Pss` and `Anova2Means` use.

Fixed on 2026-10-20, from the review of section 6: `StatsBook/`
ending proofs of propositions in `Defined`. The 58 such proofs, in 52
files, end in `Qed`, as the proof standard asks; nothing computed with
them.

Fixed on 2026-10-20, from the review of section 6: `a ≤ b -> 0 ≤ b - a`
proved twice. `Measure/IntervalLength`'s `Rle_minus_nonneg` and
`Optimization/ConvexSet`'s `Rle_sub_nonneg` are deleted; the six files
of `Measure/` and five of `Optimization/` that used them use
`Hierarchy/OrderedSquares`' `sub_nonneg_of_le` at `R`, with statements
unchanged.

None is open from the review of section 6.

Open from the review of section 7 (2026-10-20), in the order the
process takes them:

1. Equalizers and pullbacks that need not commute.
   `Categories/Equalizer`'s `IsEqualizer f g e` asks only that every `h`
   with `h · f = h · g` factor uniquely through `e`, not that
   `e · f = e · g`, and `IsPullback f g p1 p2` likewise omits
   `p1 · f = p2 · g`; UniMath's `isEqualizer` and `isPullback` take the
   commuting square as an argument. So in sets the identity of the
   one-point set is an "equalizer" of the two distinct points of `Bool`
   (only the empty set maps into where they agree), and nothing about
   an equalizer can be proved from the definition. The header promises
   `e f = e g`. The only use outside the file is
   `AbelianPullback`'s `ispullback_pb`, which has `pb_comm` at hand.
   Fix: make each a pair of the commuting equation and the universal
   property, as `Kernel`'s `IsKernel` is, and give the two `hset`
   lemmas and `ispullback_pb` their first components.
2. Duals proved twice where the opposite gives them by definition.
   `IsInitial i` is `IsTerminal (C := opposite C) i`, `IsEpi f` is
   `IsMonic (C := opposite C) f` (`MonicEpi`'s `ismonic_opposite` states
   the converse by `idpath`), and `Cokernel`'s `IsCokernel Z f` is
   `Kernel`'s `IsKernel` in the opposite at `Additive`'s `opposite_zero Z`,
   as `Abelian`'s `opposite_kernel` builds by `coker_is` alone. Yet
   `Terminal` proves `ishprop_isinitial` and `iso_initial`, `MonicEpi`
   proves `isepi_id`, `isepi_comp`, `isepi_cancel` and `isepi_iso`, and
   `Cokernel` proves `coker_beta`, `coker_unique`, `coker_vanish`,
   `isepi_coker_arrow`, `coker_out_arrow`, `coker_out_comp` and
   `iso_cokernel`, each by repeating its dual's proof. `Abelian`,
   `AbelianKernel`, `Exact` and the four and five lemmas build on them.
   Fix: an isomorphism of the opposite is one of `C` read backwards (a
   definition in `Iso`); move `opposite_zero` to `ZeroObject` and
   `opposite_kernel` and `opposite_cokernel` to `Cokernel`; prove each
   dual lemma in one line from the other at the opposite, with names and
   statements unchanged.
3. `Categories/Coreflection` repeating `Reflection`. `IsCoreflection F
   eps` is `IsReflection (functor_opp F) eps` by definition, since
   `Functor`'s `functor_opp` keeps `fmor`. `coref_beta`,
   `coref_unique`, `coref_map_arrow`, `coref_map_natural` and
   `iso_coreflection` repeat the proofs of `refl_beta`, `refl_unique`,
   `refl_map_arrow`, `refl_map_natural` and `iso_reflection`. Fix: derive
   the five from `Reflection`'s at `functor_opp F`, using finding 2's
   isomorphisms of the opposite; the adjunction half of the file, which
   would need adjunctions of the opposite, stays.
