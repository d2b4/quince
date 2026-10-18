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

Last revised 2026-10-17. Revise the map when a node changes state, not
on a schedule: update this date and the node's row, and record what
changed in the batch log in `GOAL.md`, not here.

## 0. Kernel (imported, not built)

Coq-HoTT `Basics`, `Types`, `Truncations`, `HIT`, `Colimits`,
`Modalities`, `Universes`, `Spaces`. The line is
[standards/kernel.md](standards/kernel.md). Nothing to fill.

## 1. Hierarchy (`theories/Hierarchy/`)

| Node | State | Sources |
| --- | --- | --- |
| Operation classes and notations: `Le`, `Lt`, `Meet`, `Join`, `Top`, `Bot`, `Plus`, `Mult`, `Zero`, `One`, `Neg`, `Inv`, `Apart` | present | Quince `Hierarchy/Operations`, `Notations` (`hierarchy_scope`); re-proved from Coq-HoTT `Classes.interfaces.canonical_names`, with Mathlib's `Order` and `Algebra` names where they differ |
| Order predicates: `IsPreOrder`, `IsPartialOrder`, `IsTotalOrder`, `IsStrictOrder`, apartness | present | Quince `Hierarchy/Orders` (with `IsEquivRel`), `Apartness`; re-proved from Coq-HoTT `Classes.interfaces.orders`, `abstract_algebra` (`IsApart`). `OrderTheory/PartialOrder` refounded on `IsPartialOrder` since 2026-10-17 |
| Semilattice and lattice predicates through Boolean and Heyting | present | Quince `Hierarchy/Lattice`, `LatticeOrder`, `BoundedLattice`, `Complement`, `DistributiveLattice`, `BooleanAlgebra`, `Exponential`, `Heyting`, with `HPropLattice` as the second instance; from UniMath `OrderTheory.Lattice.*` in the shape of Coq-HoTT `Classes.interfaces.abstract_algebra` |
| Algebra predicates: semigroup, monoid, group, abelian group, semiring, ring, commutative ring, integral domain, field, decidable field | present | Quince `Hierarchy/Monoid` (over explicit operations), `Ring`, `Field`; re-proved from Coq-HoTT `Classes.interfaces.abstract_algebra`, with Mathlib's noncommutative semiring and ring and its zero-product law; `Classes.theory.*` and UniMath `Algebra.*` remain sources for the theory of each |
| Ordered algebra: ordered ring, ordered field, Archimedean field | present | Quince `Hierarchy/OrderedRing` (`IsOrderedRing`, `IsStrictOrderedRing`, `IsOrderedField` with decidable trichotomy, `IsArchimedeanField`), with `Reals/Axioms` as the instance; re-proved from Coq-HoTT `Classes.interfaces.orders` in Mathlib's shape. The constructive ordered field of HoTT book chapter 11 (Coq-HoTT `OrderedField` over an apartness) is a later refinement |
| Structure records derived from the predicates, one per structure | present | Quince `Hierarchy/OrderStructures` (`Preorder`, `Poset`, ..., `HeytingAlgebra`), `AlgebraStructures` (`SemiGroup`, ..., `ArchimedeanField`); mechanical from the rows above |

## 2. Numbers (`theories/Numbers/`)

| Node | State | Sources |
| --- | --- | --- |
| Natural numbers as the initial semiring; order, distance, bounded search | present | Quince `Numbers/Nat` (instances on the kernel's `Spaces.Nat`, initiality of `of_nat`, distance), `Combinatorics/BoundedSearch`; re-proved from Coq-HoTT `Classes.implementations.peano_naturals`, `Classes.theory.naturals` |
| Integers; ring and order | present | Quince `Numbers/Int` (the kernel's `Spaces.Int` as a commutative ring and integral domain), `IntOrder` (strictly ordered ring, total order, trichotomy); statement list from Coq-HoTT `Classes.implementations.natpair_integers`, whose quotient of pairs the kernel's type replaces |
| Rationals (a): a ring tactic for the integers, so the quotient-respect proofs of (b) and (c) are mechanical | present | Quince `Numbers/IntRing` (`int_ring`, through a Prop-valued equality decided by cases, axiom-free; `Reals/Ring` made axiom-free the same way); Rocq Stdlib `Ring` through the allow-list |
| Rationals (b): Q as a quotient of pairs of integers; ring and decidable field | present | Quince `Numbers/Rationals` (fractions with a positive denominator, `Q` as the kernel's `Colimits.Quotient`, operations by `Quotient_rec2`), `RationalsRing` (`iscommutativering_Q`, each law one `int_ring` call), `RationalsField` (decidable paths without univalence, the inverse by sign, `isdecfield_Q`; a field and integral domain under Funext); re-proved from Coq-HoTT `Classes.implementations.field_of_fractions` |
| Rationals (c): the order on Q, total and compatible with the field; retire `Reals/Construction/` | present | Quince `Numbers/RationalsOrder` (comparison tests descended to the quotient, `Le` and `Lt` decidable by computation, total order, ordered ring), `RationalsOrderedField` (`isorderedfield_Q` with trichotomy, apartness), `IntSign`; no axiom, no Funext. `Reals/Construction/` retired 2026-10-17; nothing in `theories/` imports above the kernel line |
| Reals, axiomatic: Archimedean ordered field | present | Quince `Reals/Axioms` (one structure axiom `IsArchimedeanField R` over section 1, the laws of Rocq Stdlib's `Raxioms` projected from it), `Ring`, `Order` |
| Reals, constructed (a): two-sided Dedekind cuts over `Numbers/Rationals` and their equality; the cuts live one universe above their predicates, with no resizing | present | Quince `Numbers/RationalsTactic` (`q_ring`, `q_field`, density), `Numbers/Cuts` (`Cut`, `path_cut`, `IsHSet Cut`, `Q_cut`); HoTT Book section 11.2, statements only, proofs written fresh; decided 2026-10-17: a model of `Reals/Axioms`, not a replacement, so `R` stays an axiom and nothing downstream changes; no Cauchy higher inductive-inductive type, no private inductive, no UniMath port |
| Reals, constructed (b1): the additive group of cuts: addition, negation, zero, commutativity, associativity, unit, inverses | present | Quince `Numbers/RationalsArchimedean`, `CutsApprox` (the approximation lemma), `CutsAdd`, `CutsAddLaws`; HoTT Book section 11.2, statements only |
| Reals, constructed (b2a): multiplication of cuts is a cut and is commutative | present | Quince `Numbers/RationalsMinMax`, `QIntervals` (interval arithmetic on Q), `CutsBox`, `CutsBoxDecide` (locatedness through narrow boxes), `CutsMult` (`cut_mult`, `cut_mult_comm`, `cut_one`); HoTT Book section 11.2, statements only |
| Reals, constructed (b2b): the unit, associativity and distributivity of multiplication | present | Quince `Numbers/CutsSep` (equality by separation, products at points of a box), `CutsMultLaws`; HoTT Book section 11.2, statements only |
| Reals, constructed (c): the order on cuts and the Archimedean property | present | Quince `Numbers/CutsOrder`, `CutsOrderAlg`; HoTT Book section 11.2, statements only |
| Reals, constructed (d1): the reciprocal of a positive cut, and the product with it is one | present | Quince `Numbers/CutsInv`, `CutsInvLaw` (constructive); HoTT Book section 11.2, statements only |
| Reals, constructed (d2): the field, and the cuts an `IsArchimedeanField` instance under a section hypothesis `ExcludedMiddle` (`Reals/Axioms` is classical: `IsOrderedField` carries decidable trichotomy) | present | Quince `Numbers/CutsRing` (instances, the commutative ring), `CutsField` (`isarchimedeanfield_cut` under `ExcludedMiddle` and `Univalence` as section hypotheses); HoTT Book section 11.2; the kernel's `ExcludedMiddle`, never a global axiom; needs (d1). The constructive ordered field over an apartness stays a later refinement |
| Reals, constructed (e): completeness of the cuts, discharging the axiom of `Reals/Completeness` in the model | present | Quince `Numbers/CutsComplete` (`cut_completeness` under `ExcludedMiddle`); HoTT Book section 11.2; needs (d) |
| Ring and field tactic bridge | present | Quince `Reals/Ring` (axiom-free since 2026-10-17: the Prop-valued equality has its carrier as a parameter, so it eliminates into paths); Stdlib `Ring`, `Field` through the allow-list |
| Linear arithmetic decision procedure for the ordered field | absent | Stdlib `Lra`, `Psatz` for the algorithm; nothing to port directly |

## 3. Order theory and domains (`theories/OrderTheory/`)

| Node | State | Sources |
| --- | --- | --- |
| Preorders, partial orders, monotone maps, lifts, quotients, sums | present | UniMath `OrderTheory.Preorders`, `OrderTheory.Posets.*`; the `PartialOrder` record carries section 1's `IsPartialOrder` |
| Directed sets, DCPOs, pointed DCPOs, Scott-continuous maps | present | UniMath `OrderTheory.DCPOs.Core.*`; TypeTopology `DomainTheory` is the origin of this material; the `DCPO` record carries section 1's `IsPartialOrder` |
| DCPO constructions: products, sums, exponentials, equalizers, sub-DCPOs, lifts | present | UniMath `OrderTheory.DCPOs.Examples.*` |
| Scott topology, way-below, bases, continuous and algebraic DCPOs | present | UniMath `OrderTheory.DCPOs.Core.*`, `Basis.*` |
| Fixpoint theorems: least fixpoint, Pataraia | present | UniMath `OrderTheory.DCPOs.FixpointTheorems.*` |
| Sharp and maximal elements, Hausdorff separation, intrinsic apartness | present | UniMath `OrderTheory.DCPOs.Elements.*` |
| Galois connections, closure operators | present | Quince `OrderTheory/GaloisConnection` (over `IsPartialOrder`; monotonicity, triple identities, uniqueness, composition, the opposite order), `ClosureOperator` (closure and kernel operators, closed elements, from and to a Galois connection); original, shapes from Mathlib `Order.GaloisConnection`, `Order.Closure`; UniMath `OrderTheory.Posets` has neither |
| Complete lattices, Knaster-Tarski | present | Quince `Hierarchy/CompleteLattice` (`IsCompleteLattice` refining `IsLattice` by the operation class `Sup`; `inf`, top, bottom derived; `HProp` under Univalence), `OrderTheory/KnasterTarski` (`lfp`, `gfp` of a monotone endomap); re-proved from UniMath `OrderTheory.Lattice.CompleteHeyting`, fixpoints original with Mathlib `Order.FixedPoints` shapes |
| Well-founded relations; ordinals as a set: extensionality, order isomorphisms, simulations | present | Quince `OrderTheory/WellFounded` (`IsWellFounded`, induction, recursion, pullback, subrelations, `nat`), `Ordinal` (`IsExtensional`, `IsOrdinal` over `Lt`, the record `Ordinal`, `OrderIso`, paths under Univalence), `Simulation` (`IsSimulation`, injectivity, uniqueness, `Ordinal` an hSet under Univalence, ordinals by an injective simulation); re-proved from Coq-HoTT `Sets.Ordinals`; HoTT Book section 10.3 |
| The ordinal of ordinals: initial segments, `<` on `Ordinal`, successor, limit | present | Quince `OrderTheory/InitialSegment` (the segment below an element, its inclusion a simulation, injectivity, the isomorphism along a simulation), `OrdinalOfOrdinals` (`<` on `Ordinal`, `Ordinal` an ordinal under Univalence, an ordinal is its own initial segment in `Ordinal`), `OrdinalSuccessor`, `OrdinalLimit` (the limit as the kernel's set quotient, `≤` on `Ordinal`, upper bound); re-proved from Coq-HoTT `Sets.Ordinals` without its `PropResizing`, the relation of an ordinal constrained to its carrier's universe; HoTT Book section 10.3 |

## 4. Combinatorics (`theories/Combinatorics/`)

| Node | State | Sources |
| --- | --- | --- |
| Graph paths, equivalence-relation closure | present | UniMath `Combinatorics.GraphPaths`, `Equivalence_Relations` |
| Option type, decidable sets, bounded search | present | UniMath `Combinatorics.Maybe`, `DecSet`, `BoundedSearch` |
| Lists: induction, maps, folds, membership, permutations | present | Kernel `Spaces.List` (induction, `list_map`, `fold_right`, `InList`, `for_all`, `nth`, `take`, `drop`, `seq`, truncation level; imported, not re-proved), Quince `Combinatorics/Permutation` (the inductive `Permutation` relation, an equivalence; invariance of length, membership, `for_all`, maps, concatenation, reversal and of a commutative-monoid fold, hence of `list_sum` and `list_prod`); original, statement list of Rocq Stdlib `Lists.Permutation`; UniMath `Combinatorics.Lists` is vector-encoded and has no permutations, not followed |
| Finite sums and products over lists and finite types | present | Quince `Hierarchy/RangeSum` (`fold_range`, `sum_range`, `prod_range`; laws under the monoid, semiring, ring and ordered-ring classes), `Combinatorics/ListSum` (`list_sum`, `list_prod`, range folds as list folds, `sum_fin` over the kernel's `Fin`), `Reals/Sum` (Stdlib `PartSum` names for the StatProofBook route); shapes from Mathlib `Algebra.BigOperators`; UniMath `Combinatorics.FiniteSequences` builds on `stn` and was not followed |
| Finite types, cardinality, counting | present | Kernel `Spaces.Finite` (`Finite`, `fcard`, closure under sums, products, sigmas, function types, detachable subsets, quotients, the pigeonhole inequalities), `Spaces.Nat.Factorial`, `Spaces.Nat.Binomial` (`nat_choose`; imported, not re-proved); Quince `Hierarchy/Power` (`npow` and its laws under the monoid, semiring and ordered-ring classes; `Reals/Pow` its facade at `R`), `Combinatorics/Binomial` (the binomial theorem in a commutative semiring, the row sum of Pascal's triangle), `Combinatorics/Counting` (`fcard` of a sigma over `Fin n` and the kernel's `finadd` as `sum_fin`, decidable subsets counted by their `indicator`); original, shapes from Mathlib; UniMath `Combinatorics.StandardFiniteSets` is covered by the kernel's `Fin` and not followed |

## 5. Analysis (`theories/Analysis/`)

| Node | State | Sources |
| --- | --- | --- |
| Transcendental functions as axiomatic stubs: `exp`, `ln`, `sqrt`, `pow`, with the identities the statistics line needs | present | Quince `Analysis/Exp` (four axioms), `Ln` (two), `Rpower` and `Sqrt` (defined from them), `Reals/Pow` and `Reals/Inequalities`; Rocq Stdlib `Exp_prop`, `Rpower`, `R_sqrt` gave the statement list |
| Absolute value, maximum and minimum on the reals; the distance | present | Quince `Reals/MinMax` (`Rmax`, `Rmin` by the decidable order, bound and selection laws, opposites), `Abs` (`Rabs` by the sign, its value on each sign, `Rle_abs`, `Rabs_Ropp`, the two-sided bounds, positivity off zero), `AbsTriangle` (`Rabs_mult`, the triangle inequality and its inverse forms), `Dist` (`Rdist`, a metric); original over `Reals/Axioms`, Rocq Stdlib `Rbasic_fun`, `Rfunctions` for the statement list only, as `Reals/Inequalities` uses `RIneq` |
| Sequences and limits: convergence, uniqueness, the algebra of limits, order and squeeze, the Archimedean limit of 1/n | present | Quince `Analysis/Sequences` (`Un_cv` with a truncated existential, constants, shifts, `cond_eq`, `UL_sequence`), `LimitAlgebra` (`CV_plus`, `CV_opp`, `CV_minus`, `CV_scal`, `cv_cvabs`, boundedness, `CV_mult`), `LimitOrder` (`Un_cv_le`, squeeze, `Un_cv_inv_INR`), `Reals/Archimedean` (`INR` monotone, inverses reverse the order, the Archimedean bounds); original, Rocq Stdlib `Rseries`, `SeqProp`, `Rlimit` for the statement list only |
| Series: convergence of partial sums over `Reals/Sum`, linearity, the geometric series, comparison | present | Quince `Analysis/Series` (`infinite_sum`, uniqueness, linearity, non-negativity, termwise comparison of the sums, the terms tend to zero), `PowLimit` (`pow_lt_1_zero`), `GeometricSeries` (`GP_finite`, `GP_sum`, `GP_infinite`); original, Rocq Stdlib `Rfunctions`, `PartSum`, `Rseries` for the statement list only. The comparison test for convergence belongs to the completeness row below |
| Completeness: least upper bounds, monotone and Cauchy convergence | present | Quince `Reals/Completeness` (the tenth axiom of `R`, Stdlib `Raxioms.completeness` in shape), `Analysis/CauchyComplete` (constructive), `MonotoneConvergence` (under `ExcludedMiddle`) |
| Limits of functions at a point and continuity: punctured neighbourhoods, the algebra of limits, uniqueness, continuity, composition, sequential continuity | present | Quince `Analysis/FunctionLimits`, `Continuity` (original; Stdlib `Rlimit`, `Ranalysis1` statement lists, the truncated existential in place of `exists`) |
| Derivatives: the difference-quotient limit and the algebra of derivatives (constants, identity, sums, scalars, products, the chain rule, powers) | present | Quince `Analysis/Derivatives`, `ChainRule` (original; Stdlib `Ranalysis1`, `Ranalysis2`, `Rderiv` statement lists; the chain rule through the Caratheodory slope) |
| Extreme values: a function continuous on [a, b] is bounded there and attains its maximum and minimum | present | Quince `Analysis/IntervalCover`, `ExtremeValue` (under `ExcludedMiddle`); Stdlib `Rtopology`, `Ranalysis1` statement lists |
| Rolle, the mean value theorem, monotonicity from the sign of the derivative | present | Quince `Analysis/Rolle`, `MeanValue` (under `ExcludedMiddle`); Stdlib `Rolle`, `MVT` statement lists |
| Derivatives of `exp` and `ln` from the stub axioms: continuity of `exp`, `exp' = exp` by squeezing `exp h - 1` between `h` and `h / (1 - h)` (from `exp_ineq1_le` at `h` and `-h`), continuity of `ln` and `ln' x = 1 / x` for `x > 0` | present | Quince `Analysis/ExpDerivative`, `LnDerivative` (a quadratic error bound through `derivable_pt_lim_quadratic` in `Derivatives`; for `ln`, `t - ln (1 + t)` squeezed the same way from `ln_le_sub1` at `1 + t` and `/ (1 + t)`), over `Exp`, `Ln`, `ChainRule`; original, Rocq Stdlib `Exp_prop`, `Rpower` for the statement list only; no new axiom |
| Integration (a): uniform continuity on [a, b] (Heine-Cantor) | present | Quince `Analysis/UniformContinuity` (`uniform_continuity_ab`, `Heine_cor2` under `ExcludedMiddle`: `IntervalCover`'s supremum argument with moduli of continuity in place of bounds), over `ExtremeValue` (`continuous_on`); original, Rocq Stdlib `Rtopology`, `RiemannInt` for the statement list only |
| Integration (b): Darboux sums over partitions of [a, b], the integral by `Reals/Completeness` where lower and upper sums come together; continuous functions are integrable | present | Quince `Analysis/DarbouxSums` (lower and upper sums as inductive derivations with any bounding constant on each piece; every lower sum below every upper sum by splitting at a point, without common refinements), `Integral` (`Riemann_integrable` as the Darboux criterion, `RiemannInt` the least upper bound of the lower sums and the greatest lower bound of the upper sums, unique, independent of the proof), `IntegralContinuous` (`continuity_implies_RiemannInt` under `ExcludedMiddle`, equal pieces and `Heine_cor2`); original, Rocq Stdlib `RiemannInt` for the statement list only (Stdlib integrates by step functions); `[a, b]` with `a ≤ b` only |
| Integration (c): linearity, monotonicity, bounds by the minimum and maximum, additivity over adjacent intervals | present | Quince `Analysis/DarbouxAlgebra` (order, negation, non-negative scalars, concatenation, splitting of sums), `DarbouxPlus` (sums of two functions over different partitions), `IntegralLinear` (`squeezed`, `RiemannInt_plus`, `RiemannInt_scal`, `RiemannInt_opp`, `RiemannInt_minus`, `RiemannInt_le`, `RiemannInt_bounds`), `IntegralAdditive` (`Riemann_integrable_concat`, `Riemann_integrable_sub_l`, `_sub_r`, `RiemannInt_Chasles`); original, Rocq Stdlib `RiemannInt` for the statement list only |
| Integration (d): the fundamental theorem of calculus in both forms: `fun x => integral a x f` has derivative `f x` for continuous `f`, and the integral of `f'` over [a, b] is `f b - f a` | present | Quince `Analysis/IntegralDerivative` (`derivable_pt_lim_of_increments`: increments that are integrals of `f`, continuous at `x`, give derivative `f x`), `Primitive` (under `ExcludedMiddle`, `primitive` for `f` continuous everywhere, `derivable_pt_lim_primitive`), `FTC` (under `ExcludedMiddle`, `FTC_Riemann` for integrable `f` with `F' = f` on [a, b], every Darboux sum compared with `F b - F a` by monotonicity from the derivative; `RiemannInt_exp`); original, Rocq Stdlib `RiemannInt` (`RiemannInt_P28`, `FTC_Riemann`) for the statement list only |
| Integration (e): improper integrals over [a, ∞) and over the whole line as limits of integrals over [a, b]; comparison; the integral of `exp (- λ x)` over [0, ∞) | present | Quince `Analysis/Improper` (`is_improper_from`; uniqueness, sums, scalars, order), `ImproperComparison` (under `ExcludedMiddle`, `improper_from_comparison` for `0 ≤ f ≤ g` by completeness), `ImproperLine` (`is_improper_to`, `is_improper` as the joint limit, uniqueness, `improper_of_halves`), `ImproperExp` (under `ExcludedMiddle`, `improper_exp_decay`: `exp (- λ x)` integrates to `/ λ` over [0, ∞) by `FTC_Riemann`); original; Rocq Stdlib has no improper integral |

## 6. Probability and statistics (`theories/StatsBook/`)

| Node | State | Sources |
| --- | --- | --- |
| Probability axioms and elementary theorems (27 files) | present | StatProofBook, through Rocq Stdlib proofs kept outside the repository |
| Expectation, variance, covariance and correlation identities, and the model-comparison identities that need only the real field (60 files) | present | Same route; the ledger's StatProofBook table lists them |
| Model evidence: log Bayes factors, log model and family evidences, posterior model probabilities under `exp` and `ln`, Bayesian model averaging; logistic regression log-odds | present | Quince `StatsBook/BmaLme`, `LbfDer`, `LbfLme`, `LfeLme`, `PmpLbf`, `PmpLme`, `LogregLonp`, `LogregPnlo`; StatProofBook P67, P137, P64, P65, P73, P66, P72, P105 through the same route, over section 5's `exp` and `ln` stubs |
| Goodness of fit and maximum log-likelihood, standard scores, the mean as the minimiser of mean squared error, method of moments for the Beta, Gamma and Wald distributions, the corrected AIC limit | present | Quince `StatsBook/FstatMll`, `RsqMll`, `SnrMll`, `CorrZ`, `MeanMse`, `BetaMome`, `GammaMome` (original, no page), `WaldMome`, `AiccAic` (as `Un_cv`); StatProofBook P443, P14, P444, P299, P469, P28, P423, P316 through the same route |
| Sample statistics over lists: sums, means and sums of squared errors over the kernel's lists; the sample mean minimises the sum of squares; Bayes' theorem over a finite partition; one-way ANOVA (OLS estimates, the partition of the sum of squares, the F-statistic in terms of OLS estimates); the variance of the OLS estimators in simple linear regression | present | Quince `Combinatorics/ListConcat`, `ListSumMap`, `ListMap2` (original list laws), `StatsBook/StatsLibList` (shared), `MeanMinimizesSse` (original, no page), `BayesTh`, `Anova1Ols`, `Anova1F`, `Anova1Fols`, `SlrOlsvar`; StatProofBook P4, P369, P370, P377, P273 through the same route; `StatsBook/` may import `Combinatorics/` since 2026-10-17 |
| Two-way ANOVA over balanced three-level data: factor, cell and grand means, the F-test for main effects, the partition of the total sum of squares | present | Quince `StatsBook/StatsLibRange` (shared), `Anova2Means` (the means and their identities), `Anova2Pss` (`anova2_sum_of_squares`), `Anova2Fme` (mean squares, `F_a`, `F_b`); StatProofBook P379, P372 through the same route, reproved over data indexed by `nat -> nat -> nat -> R` with `Hierarchy/RangeSum` |
| Discrete expectation over a probability mass function on {0, ..., n}; the Bernoulli and discrete uniform distributions | present | Quince `StatsBook/StatsLibPMF` (shared: `E_disc`, `Var_disc`, linearity, the centred variance and its non-negativity), `StatsLibBern` (shared: `bern_pmf`, `E_bern`, `Var_bern`, `H_bern`), `BernPmf`, `BernMean`, `BernVar`, `DuniPmf` (with `duni_mean`); StatProofBook P96, P22, P301, P140 through the same route |
| Binomial distribution: probability mass function, mean, variance and its range | present | Quince `StatsBook/StatsLibBin` (shared: `C` as `INR` of the kernel's `nat_choose`, `bin_pmf`, absorption, `bin_mean`, `bin_EXX1`, `bin_var`), `BinPmf`, `BinMean`, `BinVar`, `BinVarrange`; StatProofBook P97, P23, P302, P304 through the same route, the sum by `Combinatorics/Binomial`'s `binomial_theorem` |
| Shannon entropy, cross-entropy and Kullback-Leibler divergence of distributions on {0, ..., n}: KL as cross-entropy minus entropy, non-negativity of entropy, Gibbs' inequality, the Bernoulli entropy and divergence, the uniform's entropy and its maximality | present | Quince `StatsBook/StatsLibEntropy` (shared: `H_disc`, `KL_disc`, `H_cross_disc`), `BernEnt`, `BernKl`, `EntNonneg`, `KlEnt`, `KlNonneg`, `DuniEnt`, `DuniMaxent`; StatProofBook P334, P419, P57, P113, P117, P410, P411 through the same route; the mutual-information identities `CmiJcde`, `CmiMcde`, `CmiMjde`, `DmiJce`, `DmiMce`, `DmiMje` were already present over abstract reals |
| Differential entropy and continuous information measures | absent | StatProofBook; needs section 5's integration rows (a) to (e) and the derivatives of `exp` and `ln` |
| Measure-theoretic probability | absent | Long-run; MathComp Analysis for reference only |

## 7. Category theory (`theories/Categories/`)

| Node | State | Sources |
| --- | --- | --- |
| Precategories, functors, natural transformations, the functor precategory | present | Quince `Categories/Category` (operation classes `Hom`, `CatId`, `CatComp`; `IsPreCategory`; the record `PreCategory`; opposites, preorders, sets), `Functor`, `NaturalTransformation`, `FunctorCategory`; UniMath `CategoryTheory.Core.*`, `opp_precat`, `whiskering`, `FunctorCategory`, reproved onto classes |
| Isomorphisms and univalent categories: isomorphisms as a proposition, `idtoiso`, univalence, the category of sets univalent under Univalence | present | Quince `Categories/Iso`, `Univalent` (posets and, under Univalence, sets univalent); UniMath `CategoryTheory.Core.Isos`, `Univalence`, `PosetCat`, `Categories.HSET.Univalence`, reproved onto records |
| The Yoneda lemma and the Yoneda embedding fully faithful | present | Quince `Categories/Yoneda` (under Funext); UniMath `CategoryTheory.yoneda` |
| Adjunctions | present | Quince `Categories/Adjunction` (unit, counit, triangle identities, the hom-set equivalence, the identity adjunction); UniMath `CategoryTheory.Adjunctions.Core` |
| Terminal and initial objects, binary products and coproducts | present | Quince `Categories/Terminal`, `BinProduct` (sets as examples); UniMath `CategoryTheory.Limits.Terminal`, `Initial`, `BinProducts`, `BinCoproducts` |
| Limits and colimits of diagrams: graphs, diagrams, cones, limits and colimits, equalizers and pullbacks | present | Quince `Categories/Diagram`, `Equalizer` (equalizers and pullbacks of sets); UniMath `CategoryTheory.Limits.Graphs`, `Equalizers`, `Pullbacks` |

## 8. Experiments (`theories/Experiments/`)

Theorem transport between equivalent specifications: present. A leaf;
nothing imports it.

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
