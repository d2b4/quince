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

Last revised 2026-10-18. Revise the map when a node changes state, not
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
| Linear arithmetic (a): the rationals into any ordered field: `of_Q` an injective, order-preserving and order-reflecting ring map, agreeing with `of_nat` and `of_int` | present | Quince `Numbers/OfInt` (`of_int` into any ring), `OfQ` (`of_Q`, the ring-map laws), `OfQOrder` (`of_Q_lt`, `of_Q_le`, their reflections, `of_Q_inj`, `of_Q_id`), over `Hierarchy/OrderedField` and the generic `dec_ring`, `dec_field` of `Numbers/DecFieldTactic`; original, Coq-HoTT `Classes.theory.rationals`, `Classes.orders.fields` for the statement list only |
| Linear arithmetic (b): linear forms: a reified syntax of linear terms with rational coefficients, its denotation in an ordered field, normalisation to a coefficient list, and soundness of normalisation | present | Quince `Numbers/LinearForm` (`LinForm`, `lf_add`, `lf_scale`, `lf_den` and its laws), `LinearTerm` (`LinTerm`, `lin_den`, `lin_normalise`, `lin_normalise_sound`); original, Rocq Stdlib `micromega/RingMicromega`, `EnvRing` for the shape only |
| Linear arithmetic (c): Fourier-Motzkin elimination on systems of linear forms, computed in Gallina over `Q`, sound: a refutation it finds is a non-negative combination of the hypotheses that denotes `0 < 0` | present | Quince `Numbers/LinearConstraint` (`Constraint`, `cst_holds`, `cst_combine`, `cst_contra` and their soundness), `FourierMotzkin` (`fm_step`, `fm_elim`, `fm_refute`, `fm_refute_sound`): every derived constraint is a positive combination of the hypotheses, and a refutation is a false constant one; soundness only, no completeness; original, Rocq Stdlib `micromega/Fourier`, `RingMicromega` (`checker`) for the certificate idea only |
| Linear arithmetic (d): the tactic: Ltac reification of the goal and hypotheses over any `IsOrderedField`, negation of the goal, a call to (c); tested by re-proving ten lemmas of `Reals/Order` and `Reals/Inequalities` with it | present | Quince `Numbers/LinarithSound` (`linarith_sound`), `Linarith` (`linarith`), `LinarithTests` (eighteen lemmas of `Reals/Inequalities` restated over any ordered field, one `linarith` each, since `Numbers/` may not import `Reals/`); original, Rocq Stdlib `Lra` for the user interface only; no plugin |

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
| Graphs: graphs as types of vertices and edges, morphisms of graphs, metric trees | present | Quince `Combinatorics/Graph` (`PreGraph`, `IsGraph`, `GraphMor`), `MetricTree` (`IsMetricTree`, `tree_induction`), `Numbers/NatTree` (`nat_tree`); UniMath `Combinatorics.Graph`, `MetricTree` (the latter over `Numbers/Nat`'s distance) |
| Kuratowski-finite types and subtypes, and their closure properties | present | Quince `Combinatorics/FinArith` (`equiv_fin_add`, `equiv_fin_mul`, `equiv_fin_sigma`), `KFiniteTypes` (`KFinStruct`, `IsKFinite`, closure under surjections, sums, products, sigmas over `Fin n`), `KFiniteDecidable` (`finite_iskfinite_dec`), `KFiniteSubtypes` (`iskfinite_union`, `iskfinite_binary_union`, `KFiniteSubtype`); UniMath `Combinatorics.KFiniteTypes`, `KFiniteSubtypes` |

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
| The intermediate value theorem; a continuous strictly monotone function on an interval has a continuous inverse | present | Quince `Analysis/IntermediateValue` (`ivt_zero`, `ivt_value`, `ivt_value_rev`), `MonotoneInverse` (`finv`, `f_finv`, `finv_f`, `finv_incr`, `finv_continuous` at interior points); original, without `ExcludedMiddle` (completeness gives the point, the order is decidable); Rocq Stdlib `Rsqrt_def` (`IVT`), `Ranalysis5` for the statement list only |
| Integration (f): integration by parts and substitution, for continuous integrands and continuously differentiable maps on [a, b] | present | Quince `Analysis/IntegrationRules` (under `ExcludedMiddle`: `RiemannInt_by_parts`, `RiemannInt_by_parts_continuous`, `RiemannInt_substitution` to the oriented `primitive`, `RiemannInt_substitution_le`); original, Rocq Stdlib `RiemannInt`, `NewtonInt` for the statement list only |
| Higher derivatives and Taylor's theorem with the Lagrange remainder | present | Quince `Analysis/TaylorPoly` (`derivs_upto`, `Rfact`, `taylor`, `taylor_centre`, `derivable_pt_lim_taylor` in the centre), `Taylor` (`taylor_lagrange` for `a < x` under `ExcludedMiddle`, by Rolle on the auxiliary function); original; Spivak, *Calculus*, the chapter on Taylor polynomials, for the statement list |
| Power series (a): absolute convergence, the ratio test, the radius of convergence, the Cauchy product | present | Quince `Analysis/AbsoluteSeries` (`cv_cauchy`, `sum_cv_compare`, `sum_cv_abs`, `sum_abs_le`), `RatioTest` (`ratio_test_bound`, `ratio_test`), `Radius` (`abel_lemma`, `ps_cv_bounded`, `is_radius`, `radius_exists`, `radius_outside`, `radius_inside` under `ExcludedMiddle`), `CauchyProduct` (`cauchy_reindex`, Mertens' `cauchy_product` for an absolutely convergent and a convergent series); original; Rocq Stdlib `Alembert`, `Cauchy_prod`, `PSeries_reg` for the statement list only |
| Power series (b): continuity and termwise differentiation inside the radius of convergence | present | Quince `Analysis/UniformConvergence` (`cvu`, `cvu_continuity`, `weierstrass_m`), `UniformDerivative` (`derivable_pt_lim_cvu` under `ExcludedMiddle`, by the mean value theorem), `PowerSeriesTerms` (`ps_partial`, `ps_deriv`, `derivable_pt_lim_ps_partial`, `sum_n_geometric`, termwise bounds), `PowerSeries` (`ps_continuity`, `ps_deriv_cv`, `ps_derivative` for `|x| < r` with `|a k| r^k` bounded); original, Rocq Stdlib `PSeries_reg` for the statement list only |
| The exponential as a power series: the series satisfies the four `Analysis/Exp` axioms, stated as one record matching them field by field. A model, as the cuts are for `Reals/Axioms`; retiring the axioms is a separate decision, recorded in the backlog when this lands | present | Quince `Analysis/ExpSeries` (`exp_term`, `exp_bounded`, `exps` by Abel's lemma, `exps_0`), `ExpBinomial` (`exp_cauchy_coef`: the Cauchy coefficient is `(x + y)^n / n!`), `ExpModel` (`exps_plus` by Mertens' theorem, `exps_ineq1_le` by pairing terms, the record `ExpModel` and `exp_series_model`); no `ExcludedMiddle`; original, Rocq Stdlib `Exp_prop` for the statement list only; retiring the axioms is a backlog line |
| The logarithm as the inverse of the series exponential satisfies the two `Analysis/Ln` axioms, as one record | present | Quince `Analysis/LnModel` (`exps_pos`, `exps_increasing`, `exps_inj`, `exps_continuity` from the power-series row; `lns` by the intermediate value theorem on `[- / x, x]`, `exps_lns`, `lns_exps`; the record `LnModel` over an `ExpModel` and `ln_series_model`); no `ExcludedMiddle`; original, Rocq Stdlib `Rpower` for the statement list only |
| Parametric integrals: uniform continuity on a rectangle; continuity and differentiation under the integral sign | present | Quince `Analysis/ParamCover` (`tube_cover`, the tube lemma on [a, b] under `ExcludedMiddle`), `ParamContinuity` (`cont2_at`, `box_close`, `slice_uniform`, `uniform_continuity_rect` and `Heine_rect`, `param_continuity`), `ParamDerivative` (`slice_quotient`, `integral_quotient`, Leibniz's `param_derivative` by the increment bound of `UniformDerivative`); all under `ExcludedMiddle`; original, Spivak, *Calculus*, for the statement list |
| π and the Gaussian integral: `π` defined as `4 ∫₀¹ 1 / (1 + x²)`, and `∫ exp (- x²)` over the line equal to `sqrt π`, by differentiating `(∫₀ᵗ exp (- x²))² + ∫₀¹ exp (- t² (1 + x²)) / (1 + x²)` in `t` | present | Quince `Analysis/LipschitzIntegrable` (`uniform_continuity_integrable`, `lipschitz_integrable`, without `ExcludedMiddle`), `Pi` (`atan_density`, `pi` without `ExcludedMiddle`, `pi_bounds`, `continuity_atan_density`), `JointContinuity` (`near2`, `cont2_plus`, `cont2_mult`, `cont2_comp`), `GaussianDerivative` (`gauss`, `gauss_G`, `gauss_B`, `RiemannInt_gauss_dt` by the substitution `x ↦ t x`, `derivable_gauss_sum`), `Gaussian` (`gauss_sum_const`, `gauss_G_limit`, `improper_gauss_from`, `improper_gauss_to`, `gaussian_integral : is_improper gauss (sqrt pi)`); the last two under `ExcludedMiddle`, over the `Exp` stub; original, K. Conrad, "The Gaussian integral", for the proof by differentiation under the integral sign |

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
| Finite probability spaces: a mass function on a finite type, events as decidable subsets, conditional probability, independence, random variables and expectation, agreeing with `StatsLibPMF` on {0, ..., n} | present | Quince `Combinatorics/FinSumPermute` (`sum_fin_equiv`, `sum_fin_equiv'`: sums over `Fin n` invariant under equivalences, through the kernel's `fin_equiv_hfiber`), `FiniteSum` (`fsum` over a `Finite` type by `merely_rec_hset`, `fsum_enum`, `fsum_plus`), `Probability/FiniteSpace` (`FinProbSpace`, events as `Bool`-valued predicates, `prob`, `prob_not`, `prob_or_and`, `prob_disjoint`, `uniform_space`), `Conditional` (`cond_prob`, `total_probability`, `bayes`, `independent`, `independent_not`), `Expectation` (`expect` linear and monotone, `expect_indicator`, `pmf_space` and `expect_pmf_space`: the expectation is the formula of `StatsLibPMF`'s `E_disc`, the layer table keeping `Probability/` from importing `StatsBook/`); no `ExcludedMiddle`; original, Mathlib `Probability.ProbabilityMassFunction` for the statement shapes |
| Markov's and Chebyshev's inequalities; the weak law of large numbers for Bernoulli trials, through the binomial variance | present | Quince `Probability/Markov` (`variance`, `ev_ge`, `markov`, `chebyshev`), `BinomialMoments` (`binp` by its recursion in the number of trials, `bin_expect_succ`, `bin_total`, `bin_mean`, `bin_second`, `bin_variance`, `binomial_space`), `WeakLaw` (`proportion_mean`, `proportion_variance`, `weak_law`: `P (|k / n - p| ≥ eps) ≤ p (1 - p) / (n eps²)`); no `ExcludedMiddle`; original, standard statements. The binomial moments are re-proved by the recursion rather than taken from `StatsLibBin`, which the layer table keeps `Probability/` from importing |
| Densities on the line: a non-negative function whose improper integral is 1, its distribution function, the expectation of a function under it; the continuous uniform and exponential densities, their means and variances | present | Quince `Analysis/IntegralPiecewise` (`RiemannInt_agree_open`: changing a function at the ends of an interval leaves its integral), `ExpPolyDecay` (`poly_exp_decay`: `x^k exp (- λ x)` tends to `0`), `ImproperPiecewise` (`improper_to_shift`, `improper_from_primitive`, `improper_compact`), `Probability/Density` (`Density`, `is_cdf`, `cdf_increment`, `cdf_mono`, `is_expectation`, `is_mean`, `is_variance`), `UniformDensity` (`uniform`, `uniform_cdf`, `uniform_mean`, `uniform_variance`: `(b - a)² / 12`), `ExponentialDensity` (`exponential`, `exponential_cdf`: `1 - exp (- λ x)`, `exponential_mean`: `1 / λ`, `exponential_variance`: `1 / λ²`); means and variances and the exponential's mass under `ExcludedMiddle`; original, textbook statements; the StatProofBook route has no continuous proofs |
| Differential entropy (a): the continuous uniform, `ln (b - a)`, and the exponential, `1 - ln λ` | present | Quince `Analysis/ImproperAlgebra` (`improper_ext`, `improper_plus`, `improper_scal` over the whole line), `Probability/DiffEntropy` (`xlogx` with `0 ln 0 = 0`, `is_diff_entropy`, `uniform_entropy`, `exponential_entropy`, the latter from the exponential's mean and total mass under `ExcludedMiddle`), over section 5's `ln` stub; original, Cover and Thomas, *Elements of Information Theory*, chapter 8, for the statements |
| Differential entropy (b): the normal density, its integral, mean and variance, and its entropy `ln (2 π e σ²) / 2` | present | Quince `Analysis/Sqrt` (`ln_sqrt`, `sqrt_mult`), `ImproperSubstitution` (`vanishes`, `improper_affine`: the change of variables `x ↦ (x - m) / s` over the line, `improper_derivative_vanishing`), `GaussianTail` (`gauss_vanishes`, `id_gauss_vanishes`), `Probability/NormalDensity` (`normal`, `normal_formula`: `exp (- (x - μ)² / (2 σ²)) / (σ √(2 π))`, `normal_total`, `normal_mean`, `normal_variance`), `NormalEntropy` (`normal_entropy`: `ln (2 π e σ²) / 2` with `e = exp 1`); under `ExcludedMiddle`; original, Cover and Thomas, chapter 8, for the statements |
| Kullback-Leibler divergence between densities and its non-negativity | present | Quince `Analysis/ImproperAlgebra` (`improper_le`), `Probability/DensityKL` (`kl_integrand` with `0 ln 0 = 0`, `is_kl`, `kl_self`, `kl_nonneg`: Gibbs' inequality for a positive second density, from `ln_le_sub1`; `exponential_kl`: `ln (λ / μ) + μ / λ - 1`, under `ExcludedMiddle`); original, Cover and Thomas, chapter 8, for the statements |
| Multiple linear regression in matrix form: the normal equations, the least-squares estimate minimises the residual sum of squares, the hat matrix symmetric and idempotent | absent | Original, in `theories/Statistics/`; textbook statements; needs section 11's least-squares row |
| Measure-theoretic probability: probability spaces as measure spaces, random variables as measurable maps | absent | Long-run; needs section 13; MathComp Analysis for reference only |

## 7. Category theory (`theories/Categories/`)

| Node | State | Sources |
| --- | --- | --- |
| Precategories, functors, natural transformations, the functor precategory | present | Quince `Categories/Category` (operation classes `Hom`, `CatId`, `CatComp`; `IsPreCategory`; the record `PreCategory`; opposites, preorders, sets), `Functor`, `NaturalTransformation`, `FunctorCategory`; UniMath `CategoryTheory.Core.*`, `opp_precat`, `whiskering`, `FunctorCategory`, reproved onto classes |
| Isomorphisms and univalent categories: isomorphisms as a proposition, `idtoiso`, univalence, the category of sets univalent under Univalence | present | Quince `Categories/Iso`, `Univalent` (posets and, under Univalence, sets univalent); UniMath `CategoryTheory.Core.Isos`, `Univalence`, `PosetCat`, `Categories.HSET.Univalence`, reproved onto records |
| The Yoneda lemma and the Yoneda embedding fully faithful | present | Quince `Categories/Yoneda` (under Funext); UniMath `CategoryTheory.yoneda` |
| Adjunctions | present | Quince `Categories/Adjunction` (unit, counit, triangle identities, the hom-set equivalence, the identity adjunction); UniMath `CategoryTheory.Adjunctions.Core` |
| Terminal and initial objects, binary products and coproducts | present | Quince `Categories/Terminal`, `BinProduct` (sets as examples); UniMath `CategoryTheory.Limits.Terminal`, `Initial`, `BinProducts`, `BinCoproducts` |
| Limits and colimits of diagrams: graphs, diagrams, cones, limits and colimits, equalizers and pullbacks | present | Quince `Categories/Diagram`, `Equalizer` (equalizers and pullbacks of sets); UniMath `CategoryTheory.Limits.Graphs`, `Equalizers`, `Pullbacks` |
| Equivalences of categories (a): fully faithful and essentially surjective functors, adjoint equivalences; a fully faithful, essentially surjective functor out of a univalent category is an adjoint equivalence | present | Quince `Categories/FullyFaithful` (`functor_on_iso`, `fully_faithful`, `ff_inv`, `ff_reflect_iso`, `essentially_surjective`, `split_essentially_surjective`), `Equivalence` (`AdjEquivalence`, `identity_adj_equivalence`, `ae_fully_faithful`, `ae_split_essentially_surjective`), `EquivalenceFromFF` (`ishprop_preimage`, `rad`, `rad_adj_equivalence`, `ff_essentially_surjective_adj_equivalence`); UniMath `CategoryTheory.Core.Functors`, `Equivalences.Core`, `Equivalences.FullyFaithful`, reproved onto records; split from the equivalences node 2026-10-18 |
| Equivalences of categories (b): isomorphisms of precategories; under Univalence, paths between precategories are isomorphisms, and between univalent categories adjoint equivalences are paths | present | Quince `Categories/CategoryIso` (`Catiso`, `catiso_adj_equivalence`, `isequiv_fobj_adj_equivalence`, `adj_equivalence_catiso`), `CategoryEquality` (`contr_catiso_data`, `equiv_path_catiso`, `equiv_univalent_path_catiso`, `adj_equivalence_path` with `adj_equivalence_path_functor`, `path_adj_equivalence`); UniMath `CategoryTheory.catiso`, `CategoryEquality`, `Equivalences.Core`, reproved by contractibility of the total space |
| Slice, coslice and comma categories | present | Quince `Categories/Slice` (`slice`, `slice_forget`, `equiv_iso_slice`, `isunivalent_slice`), `Coslice` (`coslice`, `coslice_forget`), `Comma` (`comma`, `comma_pr1`, `comma_pr2`, `comma_square`, `arrow_category`); UniMath `CategoryTheory.slicecat`, `coslicecat`, `CommaCategories`, reproved onto the operation classes |
| Monads, their algebras, the Kleisli category, and the monad of an adjunction | present | Quince `Categories/Monad` (`Monad`, `bind`, `bind_bind`, `adjunction_monad`), `MonadAlgebra` (`algebra_precategory`, `free_forget_adjunction`), `Kleisli` (`kleisli`, `kleisli_adjunction`, `kleisli_monad_mult`); UniMath `CategoryTheory.Monads.Monads`, `MonadAlgebras`, `KleisliCategory`, reproved onto records |
| Exponentials and cartesian closed categories; sets cartesian closed | present | Quince `Categories/Exponential` (`BinProducts`, `bp_map`, `prod_functor`, `IsExponential`, `Exponential`, `exp_lam`, `exp_beta`, `exp_eta`, `exp_lam_natural`, `iso_exponential`), `CartesianClosed` (`exp_functor`, `exp_adjunction`, `exponential_of_adjunction`, `CartesianClosed`, `cartesian_closed_hset`); UniMath `CategoryTheory.Exponentials`, `Categories.HSET.Structures`, reproved from the universal property |
| Presheaves, the category of elements, representable functors | present | Quince `Categories/Presheaf` (`presheaf_precategory`, `constant_presheaf`, `isterminal_presheaf`, `binproduct_presheaf`, `iso_functor_hset_pointwise`), `Elements` (`elements`, `elements_forget`, `elements_reflect_iso`, `elements_on_nattrans`), `Representable` (`IsUniversal`, `Representation`, `rep_map`, `universal_initial`, `representation_iso`, `iso_representation`, `yoneda_representation`); UniMath `CategoryTheory.Presheaf`, `Elements`, `RepresentableFunctors.Representation`, reproved onto records |
| Kan extensions; pointwise extensions of set-valued functors | present | Quince `Categories/Reflection` (`Reflection`, `iso_reflection`, `reflection_of_adjunction`, `reflections_adjunction`), `Coreflection` (the duals), `KanExtension` (`precompose`, `LeftKan`, `RightKan`, `lan_map`, `ran_map`, `iso_lan`, `iso_ran`, `global_lan_adjunction`, `global_ran_adjunction`), `LanSets` (`lan_sets`), `RanSets` (`ran_sets`); UniMath `CategoryTheory.Adjunctions.Reflections`, `Coreflections`, `LeftKanExtension`, `RightKanExtension`, reproved through universal arrows |
| Monoidal categories and monoidal functors; split into sub-nodes before work starts | absent | UniMath `CategoryTheory.Monoidal.Categories`, `Functors` |
| Additive and abelian categories, the five lemma; split into sub-nodes before work starts | absent | UniMath `CategoryTheory.PreAdditive`, `Additive`, `Abelian`, `FiveLemma`; needs section 9's abelian groups |

## 8. Experiments (`theories/Experiments/`)

Theorem transport between equivalent specifications: present. A leaf;
nothing imports it.

## 9. Algebra (`theories/Algebra/`)

The theory of the structures whose predicates section 1 defines.

| Node | State | Sources |
| --- | --- | --- |
| Group homomorphisms, subgroups, kernels and images; the subgroup generated by a subset, by words, without resizing | absent | Coq-HoTT `Algebra.Groups.Group`, `Subgroup`; UniMath `Algebra.Groups`, `Groups2` |
| Normal subgroups, quotient groups, and the first, second and third isomorphism theorems | absent | Coq-HoTT `Algebra.Groups.QuotientGroup`; `Classes.theory.ua_first_isomorphism`, `ua_second_isomorphism`, `ua_third_isomorphism` |
| Finite groups: cosets and Lagrange's theorem; group actions, orbits, stabilisers, the orbit-stabiliser theorem | absent | Coq-HoTT `Algebra.Groups.Finite`; UniMath `Algebra.GroupAction` |
| The symmetric group on `Fin n`: transpositions generate it, and the sign homomorphism | absent | Original; Mathlib `GroupTheory.Perm.Sign` for the statement shapes; the kernel's `Fin` |
| Abelian groups: groups of homomorphisms, biproducts, finite sums, cyclic groups and the integers | absent | Coq-HoTT `Algebra.AbGroups.AbHom`, `Biproduct`, `FiniteSum`, `Cyclic`, `Z` |
| Free monoids and free groups; presentations | absent | UniMath `Algebra.Free_Monoids_and_Groups`; Coq-HoTT `Algebra.Groups.FreeGroup`, `Presentation` |
| Ring homomorphisms, ideals, quotient rings | absent | Coq-HoTT `Algebra.Rings.Ring`, `CRing`, `Ideal`, `QuotientRing`; UniMath `Algebra.RigsAndRings` |
| The Chinese remainder theorem for commutative rings; localisation | absent | Coq-HoTT `Algebra.Rings.ChineseRemainder`, `Localization` |
| Modules over a ring: submodules, quotient modules, homomorphisms, free modules of finite rank | absent | Coq-HoTT `Algebra.Rings.Module`; UniMath `Algebra.Modules.*` |
| Matrices over a ring: the matrix ring, transpose, the Kronecker delta | absent | Coq-HoTT `Algebra.Rings.Matrix`, `KroneckerDelta`, `Vector`; UniMath `Algebra.Matrix` |
| Polynomials over a commutative ring: the polynomial ring, evaluation, degree, division by a monic polynomial | absent | Original; Mathlib `Polynomial` for the statement shapes |
| Universal algebra: signatures, algebras, homomorphisms, term algebras, the isomorphism theorems | absent | Coq-HoTT `Algebra.Universal.*`, `Classes.theory.ua_*`; UniMath `Algebra.Universal.*` |
| Constructive algebra: apartness rings and constructive fields; the ordered field over an apartness of HoTT Book chapter 11, the refinement named in section 1 | absent | UniMath `Algebra.Apartness`, `ConstructiveStructures`; Coq-HoTT `Classes.orders.fields` |

## 10. Number theory (`theories/NumberTheory/`)

| Node | State | Sources |
| --- | --- | --- |
| Divisibility, gcd and Bézout on the integers, from the kernel's natural-number versions | absent | Kernel `Spaces.Nat.Division` (`nat_gcd`, `nat_bezout`; imported, not re-proved); Rocq Stdlib `ZArith.Znumtheory` for the statement list only |
| Primes: Euclid's lemma, infinitely many primes, uniqueness of prime factorisation (the kernel proves existence) | absent | Kernel `Spaces.Nat.Division` (`IsPrime`, `prime_factorization`); Rocq Stdlib `Znumtheory` for the statement list only |
| The integers modulo `n` as a quotient ring; its units are the residues coprime to `n`; modulo a prime it is a field | absent | Original; needs section 9's quotient rings |
| Fermat's little theorem, Euler's theorem and the totient, Wilson's theorem | absent | Original; through section 9's Lagrange row |
| The Chinese remainder theorem for the integers | absent | Original; section 9's Chinese remainder row specialised |

## 11. Linear algebra (`theories/LinearAlgebra/`)

| Node | State | Sources |
| --- | --- | --- |
| Vectors over a field as `Fin n → F`: the vector space, linear maps, matrices as linear maps | absent | Coq-HoTT `Algebra.Rings.Vector`, `Matrix`; UniMath `Algebra.Matrix`; needs section 9's matrices |
| Gaussian elimination over a decidable field: row operations, echelon form, solving linear systems, invertibility; split into sub-nodes before work starts | absent | UniMath `Algebra.GaussianElimination.*` |
| Determinants: the Leibniz formula, multiplicativity, a matrix invertible exactly when its determinant is non-zero | absent | Original; Mathlib `LinearAlgebra.Matrix.Determinant` for the statement shapes; needs section 9's sign row |
| Inner products on `R`ⁿ: the dot product, Cauchy-Schwarz, the Euclidean norm, orthogonal projection onto the span of finitely many vectors | absent | Original; textbook statements |
| Least squares: the normal equations, the projection characterisation of the minimiser | absent | Original; needs the inner-product and elimination rows |
| Symmetric and positive semidefinite matrices; a covariance matrix is positive semidefinite | absent | Original; textbook statements |

## 12. Topology and metric spaces (`theories/Topology/`)

| Node | State | Sources |
| --- | --- | --- |
| Topological spaces: open sets as a predicate on subsets, continuous maps, bases, the order topology | absent | UniMath `Topology.Topology`, `Prelim` |
| Filters and limits along filters | absent | UniMath `Topology.Filters` |
| Metric spaces and their topology; `R` a metric space; section 5's continuity agrees with topological continuity | absent | Original; Mathlib `Topology.MetricSpace` for the statement shapes |
| Compactness by open covers; closed bounded intervals compact under `ExcludedMiddle`, from `Analysis/IntervalCover` | absent | Original; textbook statements |
| Complete metric spaces and the Banach fixed-point theorem | absent | Original; textbook statements |
| The category of topological spaces | absent | UniMath `Topology.CategoryTop`; needs section 7 |

## 13. Measure theory (`theories/Measure/`)

Long-run. Each node is split into sub-nodes before work starts.

| Node | State | Sources |
| --- | --- | --- |
| σ-algebras on a type as predicates on its subsets, one universe up; the σ-algebra generated by a family, without resizing | absent | Original; MathComp Analysis `measure` for reference only |
| Measures: finite and countable additivity, monotonicity, continuity from below and above | absent | Original; needs the row above |
| Lebesgue outer measure on `R`, and the measure of an interval | absent | Original; needs the row above and section 12 |

## 14. Optimisation (`theories/Optimization/`)

| Node | State | Sources |
| --- | --- | --- |
| Convex sets and convex functions on the reals; Jensen's inequality for finite convex combinations | absent | Original; Boyd and Vandenberghe, *Convex Optimization*, chapters 2 and 3, for the statements |
| Convexity from derivatives: a non-negative second derivative gives convexity; at a stationary point a convex function has its minimum | absent | Original; needs section 5's Taylor row |
| Convex functions on `R`ⁿ and their gradients; least squares is convex | absent | Original; needs section 11's least-squares row |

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
