# Goal

The standing `/goal` for this repository, kept in the tree so any
contributor or agent can start a session on it. Run the session from
the repository root, replace `N` with a turn budget, and paste the block
under "Standing goal" after `/goal`. The sections below it are working
state the goal maintains: the batch in progress and the log of batches
landed. Edit them only through a cycle of the goal.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/concept-map.md until no gap can be started. One cycle is: (1) Plan. Following docs/process/selecting-sources.md, take the highest unblocked item: a coherence defect listed in the map, then a foundation gap that blocks several nodes, then the next absent node in map order whose prerequisites are present. Read its sources from read-only checkouts outside the repository; a new source first passes the license gate in docs/standards/licensing.md and has its license and commit recorded in docs/sources/ledger.md. Write the plan into GOAL.md under "Current batch" before building: the node, its current state, the files under theories/ it becomes, the sources with their pinned commits, and one line on why. (2) Build. Define onto the existing hierarchy per docs/standards/hierarchy.md, never naming a declaration above the kernel line in docs/standards/kernel.md, following docs/process/porting-workflow.md: header with source and License line, _CoqProject line, ledger row with upstream line count, Quince line count, and port kind, and a computing Example for each new definition. At most one file per batch has Admitted; it keeps the TODO: stuck marker and a backlog line naming what was tried. Remove any backlog line the batch resolves. (3) Land. make clean && make verify exits 0; update the node's state in docs/concept-map.md; commit the batch on main with the plan in the commit message; push; move the plan from "Current batch" to one line in "Batch log". Then start the next cycle. Stopping is allowed only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case the reason is recorded as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case any partial batch is committed with stuck markers and its state left in "Current batch".
```

## Current batch

- Node: section 11 "Gaussian elimination (d): linear systems: the
  solutions of `A v = b` are one solution plus the kernel, decided by
  elimination; an invertible matrix gives exactly one solution",
  absent.
- Files: LinearAlgebra/Solutions.v (`solutions`, `kernel`,
  `equiv_solutions_kernel`, `contr_solutions_invertible`,
  `equiv_solutions_mult`), LinearAlgebra/LinearSystem.v (a pivoted
  system is solvable exactly when the right side vanishes on the zero
  rows, the solution built by induction on the columns peeling the
  last; `solutions_dec` through `elimination_pivoted`).
- Sources: original; textbook statements (Mathlib `Matrix.mulVec`,
  `LinearMap.ker` for the shapes).
- Why: the next absent node of section 11 in map order; (c) landed in
  the previous batch.

## Batch log

One line per landed batch: date, source, files, commit.

- 2026-10-16: bring-up. All 41 initial files verified under the pinned
  toolchain, docs linked, pushed. Commit `ff402c3`.
- 2026-10-16: UniMath, 7 files (BoundedLattice, HPropLattice,
  Complement, DistributiveLattice, BooleanAlgebra, WayBelow,
  BoundedSearch), no stuck proofs. Commit `b62c0d3`.
- 2026-10-16: UniMath, 8 files (ScottContinuous, ScottContinuousMaps,
  UnitDCPO, HPropDCPO, SubDCPO, FixpointDCPO, LeastFixpoint, Heyting),
  no stuck proofs. Commit `b35f37c`.
- 2026-10-16: UniMath, 8 files (ProductDCPO, DiscreteDCPO, EqualizerDCPO,
  DepProductDCPO, Fubini, CoordinateContinuity, ScottTopology,
  ScottOpenSets), no stuck proofs. Commit `aca0616`.
- 2026-10-16: UniMath, 5 files (ExponentialDCPO, IntrinsicApartness,
  LeastFixpointMap, Combinatorics/Maybe, Combinatorics/DecSet), no stuck
  proofs. Commit `ba35dc1`.
- 2026-10-16: UniMath, 7 new files (ContinuousDCPO,
  ContinuousInterpolation, DCPOBasis, DCPOBasisMaps, AlgebraicDCPO,
  CompactBasis, ProductDCPOBasis) and basis or continuity sections
  added to ScottTopology, IntrinsicApartness, UnitDCPO, DiscreteDCPO,
  no stuck proofs. Commit `800111a`.
- 2026-10-16: UniMath, 10 files (SharpElements, HausdorffSeparated,
  MaximalElements, ProductScottOpen, ProductMaximal, SumPreorder,
  BinarySumDirected, BinarySumDCPO, SumDCPO, Pataraia), no stuck
  proofs. Commit `e507bfd`.
- 2026-10-16: UniMath, 8 files (PartialOrder, MonotoneMaps,
  MonotoneMapOrder, PointedPartialOrder, PointedPartialOrderMaps,
  LiftPartialOrder, QuotientPartialOrder, SmashLowerSet), no stuck
  proofs. Commit `b6373e6`.
- 2026-10-16: coherence defect 2 (section 3): directed sets, lubs,
  downward closed subtypes, the monotone-map DCPO carrier and
  progressive maps refounded as records with named projections
  (DirectedSets, DCPOs, Preorders, SubDCPO with `equiv_dcpo`,
  DepProductDCPO, Pataraia; 31 files touched by the rename), no stuck
  proofs. Commit `c1088bb`.
- 2026-10-17: section 1 node "Operation classes and notations" (kernel
  migration step 1). Coq-HoTT `canonical_names` re-proved as
  `Hierarchy/Operations` and `Hierarchy/Notations`; 31 files switched
  off `HoTT.Classes` (27 StatsBook, Reals/Axioms, Ring, Order,
  Experiments/SpecEquiv), 4 remain (Reals/Construction x3,
  EquivRelClosure); kernel-line warning added to the standards script;
  no stuck proofs. Commit `6c55b19`.
- 2026-10-17: coherence defect 1 (section 1): the seven lattice files
  refounded as `IsX` classes over `Meet`, `Join`, `Top`, `Bot` and
  moved to `Hierarchy/` (Lattice, LatticeOrder, BoundedLattice,
  HPropLattice, Complement, DistributiveLattice, BooleanAlgebra,
  Exponential, Heyting), Bool and HProp instances, no stuck proofs.
  Commit `747db3f`.
- 2026-10-17: section 5 transcendental stubs, original, 6 files
  (Reals/Inequalities, Reals/Pow, Analysis/Exp, Ln, Rpower, Sqrt): exp
  and ln stubbed with six axioms, the identities the statistics line
  uses derived, sqrt, pow and Rpower defined; no stuck proofs. Commit
  `179dff1`.
- 2026-10-17: section 1 node 2, order predicates and apartness, 2 new
  files (Hierarchy/Orders, Apartness), the lattice order an
  `IsPartialOrder`, EquivRelClosure off `HoTT.Classes`; no stuck
  proofs. New defect: `OrderTheory/PartialOrder` restates the laws.
  Commit `20c8e5b`.
- 2026-10-17: section 3 defect, the `PartialOrder` record refounded
  on `IsPartialOrder` (OrderTheory/PartialOrder, `make_partial_order`;
  `ispartialorder_of_laws` in Hierarchy/Orders; five consumers
  touched); no stuck proofs. New defect: the `DCPO` record restates
  the laws. Commit `8ca71ca`.
- 2026-10-17: section 3 defect, the `DCPO` record refounded on
  `IsPartialOrder` (OrderTheory/DCPOs, `make_dcpo`, `dcpo_rel`
  typeclass-opaque; ten constructor sites in nine files renamed); no
  stuck proofs. Commit `9e00549`.
- 2026-10-17: section 1 node 4, algebra predicates, 3 new files
  (Hierarchy/Monoid, Ring, Field): semigroup through decidable field
  as propositions, the two-element ring and field as examples; no
  stuck proofs. Commit `beaeb46`.
- 2026-10-17: section 1 node 5, ordered algebra, 1 new file
  (Hierarchy/OrderedRing) and Reals/Axioms refounded on one structure
  axiom `IsArchimedeanField R` (nine axioms, from twenty-seven); the
  Stdlib-named laws projected; no stuck proofs. Commit `41c8924`,
  with `91cd615` bringing Axioms.v under the line limit.
- 2026-10-17: section 1 node 6, structure records, 2 new files
  (Hierarchy/OrderStructures, AlgebraStructures), twenty-nine records
  with Bool and Unit examples; no stuck proofs. Commit `5d08099`.
- 2026-10-17: section 2 node 1, the naturals on the hierarchy, 1 new
  file (Numbers/Nat) and the `Numbers/` layer; semiring, orders,
  apartness, initiality of `of_nat`, distance; no stuck proofs.
  Commit `a79d544`.
- 2026-10-17: section 2 node 2, the integers on the hierarchy, 2 new
  files (Numbers/Int, IntOrder): commutative ring, integral domain,
  strictly ordered ring with trichotomy; no stuck proofs. Commit
  `4a991a4`.
- 2026-10-17: section 2 rationals (a), 1 new file (Numbers/IntRing):
  Stdlib `ring` for `Int` through a decidable Prop equality, and
  `Reals/Ring` freed of its `Req_paths` axiom the same way; no stuck
  proofs. Commit `a8f022a`.
- 2026-10-17: section 2 rationals (b), 3 new files (Numbers/Rationals,
  RationalsRing, RationalsField): Q as the kernel's set quotient of
  fractions with positive denominators, commutative ring by `int_ring`,
  decidable paths without univalence, decidable field with no axiom;
  `intdom_mult_cancel_l` added to Hierarchy/Ring; no stuck proofs.
  Commit `92027cf`.
- 2026-10-17: section 2 rationals (c) and coherence defect 1, 3 new
  files (Numbers/IntSign, RationalsOrder, RationalsOrderedField): the
  order of Q decidable by computation, total order, strictly ordered
  ring, `isorderedfield_Q` with no axiom and no Funext;
  `Reals/Construction/` (3 files, 2 axioms) retired, the kernel-line
  check an error, no file above the line; no stuck proofs. Commit
  `b2c0469`.
- 2026-10-17: section 4 finite sums, original, 3 new files
  (Hierarchy/RangeSum, Combinatorics/ListSum, Reals/Sum): range folds
  with laws under the monoid, semiring, ring and ordered-ring classes,
  list sums and products, sums over `Fin`, and the Stdlib `PartSum`
  names for the StatProofBook route; no stuck proofs. Commit `6bb41cb`.
- 2026-10-17: section 3 Galois connections and closure operators,
  original, 2 new files (OrderTheory/GaloisConnection, ClosureOperator)
  over `IsPartialOrder`; section 2's constructed reals and linear
  arithmetic recorded as blocked in the backlog; no stuck proofs.
  Commit `86c99b8`.
- 2026-10-17: section 3 complete lattices and Knaster-Tarski, 2 new
  files (Hierarchy/CompleteLattice from UniMath CompleteHeyting,
  OrderTheory/KnasterTarski original) and the operation class `Sup`;
  `HProp` a complete lattice for small families under Univalence; no
  stuck proofs. Commit `980153e`.
- 2026-10-17: Coq-HoTT Sets.Ordinals re-proved, 3 files
  (OrderTheory/WellFounded, Ordinal, Simulation), node split into
  "ordinals as a set" (present) and "the ordinal of ordinals" (absent,
  needs PropResizing), no stuck proofs. Commit `18d6ef8`.
- 2026-10-17: Coq-HoTT Sets.Ordinals re-proved, 4 files
  (OrderTheory/InitialSegment, OrdinalOfOrdinals, OrdinalSuccessor,
  OrdinalLimit) and a section in Simulation; upstream's PropResizing
  replaced by a universe constraint and the kernel's set quotient; no
  stuck proofs. Commit `2a31369`.
- 2026-10-17: section 4 lists, original, 1 new file
  (Combinatorics/Permutation): the inductive permutation relation on
  the kernel's lists, an equivalence, invariant length, membership,
  for_all, maps, append, reverse and commutative-monoid folds, hence
  list_sum and list_prod; the rest of the node present by import from
  the kernel's Spaces.List; no stuck proofs. Commit `cc23730`.
- 2026-10-17: section 4 finite types, original, 3 new files
  (Hierarchy/Power, Combinatorics/Binomial, Counting): npow and its
  laws, the binomial theorem in a commutative semiring with the row
  sum of Pascal's triangle, fcard of a sigma over Fin n and finadd as
  sum_fin, decidable subsets counted by indicator; Reals/Pow a facade
  over Power, of_nat's laws moved to Hierarchy/OrderedRing; the rest
  of the node present by import from the kernel's Spaces.Finite and
  Spaces.Nat.Binomial; no stuck proofs. Commit `0c6970b`.
- 2026-10-17: section 5 absolute value, original, 4 new files
  (Reals/MinMax, Abs, AbsTriangle, Dist): Rmax and Rmin by the
  decidable order, Rabs by the sign with its bounds and triangle
  inequalities, Rdist a metric; opposites and two-sided addition
  added to Inequalities; the sequences node split into four map rows,
  completeness recorded as blocked; no stuck proofs. Commit `45ea2ce`.
- 2026-10-17: section 5 sequences and limits, original, 4 new files
  (Reals/Archimedean, Analysis/Sequences, LimitAlgebra, LimitOrder):
  Un_cv with a truncated existential, uniqueness, sums, opposites,
  scalars, absolute values, boundedness and products, order and
  squeeze, 1/n to 0; bound lemmas added to Dist and MinMax; no stuck
  proofs. Commit `25c190f`.
- 2026-10-17: original (Stdlib `Rfunctions`, `PartSum`, `Rseries`
  statement lists), 3 new files (Analysis/Series, PowLimit,
  GeometricSeries) and additions to Reals/Pow and Analysis/Sequences,
  concept-map section 5 series row present, no stuck proofs. Commit
  `af8a784`.
- 2026-10-17: StatProofBook, 8 new files (BmaLme, LbfDer, LbfLme,
  LfeLme, PmpLbf, PmpLme, LogregLonp, LogregPnlo), the model-evidence
  and logistic-regression identities under `exp` and `ln`; concept-map
  section 6 expectation node split into four rows, second row present;
  no stuck proofs. Commit `2ed4cba`.
- 2026-10-17: StatProofBook, 9 new files (FstatMll, RsqMll, SnrMll,
  CorrZ, MeanMse, BetaMome, GammaMome, WaldMome, AiccAic as `Un_cv`),
  `Rle_0_sqr` in Reals/Inequalities; concept-map section 6 third row
  present; no stuck proofs. Commit `9a3893f`.
- 2026-10-17: StatProofBook, 10 new files (Combinatorics/ListConcat,
  ListSumMap, ListMap2; StatsBook/StatsLibList, MeanMinimizesSse,
  BayesTh, Anova1Ols, Anova1F, Anova1Fols, SlrOlsvar); StatsBook may
  import Combinatorics; concept-map section 6 fourth row present; no
  stuck proofs. Commit `9a1c518`.
- 2026-10-17: StatProofBook, 4 new files (StatsBook/StatsLibRange,
  Anova2Means, Anova2Pss, Anova2Fme) over data indexed by three
  naturals, `fold_range_swap` in Hierarchy/RangeSum; concept-map
  section 6 expectation node complete (all five rows present); no
  stuck proofs. Commit `d6a2fcd`.
- 2026-10-17: StatProofBook, 6 new files (StatsBook/StatsLibPMF,
  StatsLibBern, BernPmf, BernMean, BernVar, DuniPmf): discrete
  expectation and variance over a mass function on {0, ..., n}, the
  Bernoulli and discrete uniform distributions; concept-map section 6
  discrete row present; no stuck proofs. Commit `d1d0a60`.
- 2026-10-17: StatProofBook, 5 new files (StatsBook/StatsLibBin,
  BinPmf, BinMean, BinVar, BinVarrange): `C` as the kernel's
  `nat_choose` in the reals, absorption by Pascal's rule, the sum by
  the binomial theorem, mean, variance and its range; concept-map
  section 6 discrete-distributions rows complete, section 1's stale
  defect note cleared; no stuck proofs. Commit `90b8409`.
- 2026-10-17: StatProofBook, 8 new files (StatsBook/StatsLibEntropy,
  BernEnt, BernKl, EntNonneg, KlEnt, KlNonneg, DuniEnt, DuniMaxent):
  entropy, cross-entropy and KL divergence on {0, ..., n}, Gibbs'
  inequality, the uniform maximises entropy; concept-map section 6
  entropy node split into two, first row present; no stuck proofs.
  Commit `342619d`.
- 2026-10-17: original (Stdlib `Rlimit`, `Ranalysis1` statement
  lists), 2 new files (Analysis/FunctionLimits, Continuity): punctured
  neighbourhoods, limits of functions and their algebra, uniqueness,
  continuity, composition, sequential continuity; section 5
  derivatives node split into three, first row present; no stuck
  proofs. Commit `05ab22c`.
- 2026-10-17: original (Stdlib `Ranalysis1`, `Ranalysis2`, `Rderiv`
  statement lists), 2 new files (Analysis/Derivatives, ChainRule):
  `derivable_pt_lim`, the sum, scalar and product rules, continuity
  from derivability, the chain rule through the Caratheodory slope,
  powers; section 5 second derivatives row present; no stuck proofs.
  Commit `b0fb500`.
- 2026-10-17: UniMath, 4 new files and the `Categories/` layer
  (Categories/Category, Functor, NaturalTransformation,
  FunctorCategory): operation classes `Hom`, `CatId`, `CatComp`,
  `IsPreCategory`, the record `PreCategory`, functors, natural
  transformations with `path_nattrans`, whiskering, the functor
  precategory; section 7 first node split into two, first row present;
  no stuck proofs. Commit `b5a067f`.
- 2026-10-17: original (HoTT Book 11.2 statements), 2 new files
  (Numbers/RationalsTactic, Cuts): `q_ring`, `q_field` and density
  for Q; the record `Cut`, closure and order of its predicates,
  `path_cut` under Univalence, `IsHSet Cut`, rational cuts; section 2
  constructed reals row (a) present; no stuck proofs. Commit `72cc6d4`.
- 2026-10-17: original (HoTT Book 11.2 statements), 4 new files
  (Numbers/RationalsArchimedean, CutsApprox, CutsAdd, CutsAddLaws):
  Q Archimedean, the approximation lemma, addition and negation of
  cuts and the group laws; section 2 row (b) split, (b1) present; no
  stuck proofs. Commit `44430b5`.
- 2026-10-17: original (HoTT Book 11.2 statements), 5 new files
  (Numbers/RationalsMinMax, QIntervals, CutsBox, CutsBoxDecide,
  CutsMult): order and min/max on Q, corner and box-width bounds,
  `cut_mult` with locatedness through narrow boxes, commutativity,
  `cut_one`; section 2 row (b2) split, (b2a) present; no stuck proofs.
  Commit `90d4076`.
- 2026-10-17: original (HoTT Book 11.2 statements), 2 new files
  (Numbers/CutsSep, CutsMultLaws): `cut_eq_sep`, products at points
  of a box, one, associativity and distributivity of multiplication;
  section 2 row (b2b) present, so cuts form a commutative ring; no
  stuck proofs. Commit `dc150ab`.
- 2026-10-17: original (HoTT Book 11.2 statements), 2 new files
  (Numbers/CutsOrder, CutsOrderAlg): strict and non-strict order on
  cuts, cotransitivity, monotone addition, positive and non-negative
  products, the Archimedean property; section 2 row (c) present; no
  stuck proofs. Commit `65cfe70`.
- 2026-10-17: original (HoTT Book 11.2 statements), 2 new files
  (Numbers/CutsInv, CutsInvLaw): `cut_inv_pos` and the product with
  it is one, constructively; section 2 row (d) split, (d1) present;
  no stuck proofs. Commit `d1caed6`.
- 2026-10-17: original (HoTT Book 11.2 statements), 2 new files
  (Numbers/CutsRing, CutsField): the commutative ring of cuts and
  `isarchimedeanfield_cut` under `ExcludedMiddle` and `Univalence` as
  section hypotheses; section 2 row (d2) present; no stuck proofs.
  Commit `cb65075`.
- 2026-10-17: original (HoTT Book 11.2 statement), 1 new file
  (Numbers/CutsComplete): `cut_completeness` under `ExcludedMiddle`,
  predicates decided into the cuts' universe without resizing; section
  2 constructed reals complete (rows (a) to (e)); no stuck proofs.
  Commit `70383f4`.
- 2026-10-17: original (Stdlib `Rseries`, `SeqProp`, `Rcomplete`
  statement lists), 2 new files (Analysis/CauchyComplete,
  MonotoneConvergence): `R_complete` constructively, `growing_cv`
  under `ExcludedMiddle`; section 5 completeness row present; no stuck
  proofs. Commit `b6ec763`.
- 2026-10-17: original (Stdlib `Rtopology`, `Ranalysis1` statement
  lists), 2 new files (Analysis/IntervalCover, ExtremeValue): under
  `ExcludedMiddle`, `interval_cover` and the extreme value theorem;
  section 5 mean-value row split, extreme values present; no stuck
  proofs. Commit `83b076b`.
- 2026-10-17: original (Stdlib `Rolle`, `MVT` statement lists), 2 new
  files (Analysis/Rolle, MeanValue): derivatives at local extrema,
  Rolle, the mean value theorem, monotonicity and constancy from the
  derivative, under `ExcludedMiddle`; section 5 complete; no stuck
  proofs. Commit `7e651f7`.
- 2026-10-17: UniMath, 2 new files (Categories/Iso, Univalent):
  isomorphisms as a proposition, `idtoiso`, univalence, posets and
  (under Univalence) sets univalent; section 7 second row present;
  section 6 differential entropy recorded blocked (no integration
  node); no stuck proofs. Commit `4331074`.
- 2026-10-17: UniMath, 1 new file (Categories/Yoneda): representable
  presheaves, `yoneda_lemma`, `yoneda_fully_faithful`; section 7 last
  node split into three, Yoneda present; no stuck proofs. Commit
  `21361c5`.
- 2026-10-17: UniMath, 1 new file (Categories/Adjunction): unit,
  counit, triangle identities, `adj_hom_equiv`, the identity
  adjunction; section 7 adjunctions row present; no stuck proofs.
  Commit `5dabf1e`.
- 2026-10-17: UniMath, 2 new files (Categories/Terminal, BinProduct):
  terminal and initial objects, binary products and coproducts as
  propositions, uniqueness up to isomorphism, the instances in sets;
  section 7 limits node split, first row present; no stuck proofs.
  Commit `753d051`.
- 2026-10-17: UniMath, 2 new files (Categories/Diagram, Equalizer):
  graphs, diagrams, cones, limits and colimits, uniqueness of limits,
  equalizers and pullbacks with the set instances; section 7 complete;
  no stuck proofs. Commit `aea2fc8`.
- 2026-10-17: original (Stdlib `Exp_prop`, `Rpower` statement lists),
  2 new files (Analysis/ExpDerivative, LnDerivative) and
  `derivable_pt_lim_quadratic` in Derivatives: `exp' = exp`, `ln' x =
  / x` for `x > 0`, continuity, the chain-rule forms, from the stub
  axioms alone; section 5 row present; no stuck proofs. Commit
  `72fa691`.
- 2026-10-17: original (Stdlib `Rtopology`, `RiemannInt` statement
  lists), 1 new file (Analysis/UniformContinuity): `Heine_cor2` under
  `ExcludedMiddle` by `IntervalCover`'s supremum argument with moduli;
  section 5 integration (a) present; no stuck proofs. Commit `af7c855`.
- 2026-10-17: original (Stdlib `RiemannInt` statement list), 3 new
  files (Analysis/DarbouxSums, Integral, IntegralContinuous): Darboux
  sums as inductive derivations, `lower_le_upper` without common
  refinements, `RiemannInt` by completeness, `continuity_implies_RiemannInt`
  under `ExcludedMiddle`; section 5 integration (b) present; no stuck
  proofs. Commit `50a2126`.
- 2026-10-17: original (Stdlib `RiemannInt` statement list), 4 new
  files (Analysis/DarbouxAlgebra, DarbouxPlus, IntegralLinear,
  IntegralAdditive): linearity, monotonicity, min/max bounds,
  integrability on adjacent and sub-intervals, Chasles; section 5
  integration (c) present; no stuck proofs. Commit `57a6ee8`.
- 2026-10-17: original (Stdlib `RiemannInt` statement list), 3 new
  files (Analysis/IntegralDerivative, Primitive, FTC): the derivative
  of the primitive of a continuous function, `FTC_Riemann` without
  continuity of `f`, `RiemannInt_exp`; section 5 integration (d)
  present; no stuck proofs. Commit `0d0f15c`.
- 2026-10-17: original, 4 new files (Analysis/Improper,
  ImproperComparison, ImproperLine, ImproperExp): improper integrals
  over half-lines and the line, comparison by completeness,
  `improper_exp_decay`; section 5 integration (e) present, section 5
  complete; no stuck proofs. Commit `88e7be8`.
- 2026-10-17: original (Coq-HoTT `Classes.interfaces.rationals`,
  Mathlib `Rat.cast` statement lists), 5 new files
  (Hierarchy/OrderedField, Numbers/DecFieldTactic, OfInt, OfQ,
  OfQOrder): `of_int` into any ring, `of_Q` into any ordered field, an
  injective ring map preserving and reflecting both orders, and generic
  `dec_ring`, `dec_field`; section 2 linear arithmetic (a) present; no
  stuck proofs. Commit `a69bbee`.
- 2026-10-17: original (Rocq Stdlib `micromega/RingMicromega`, `EnvRing`
  for the shape), 2 new files (Numbers/LinearForm, LinearTerm): linear
  forms over `Q` and their denotation through `of_Q`, the syntax
  `LinTerm`, `lin_normalise` and its soundness; section 2 linear
  arithmetic (b) present; no stuck proofs. Commit `4c2fb7a`.
- 2026-10-17: original (Rocq Stdlib `micromega/Fourier`,
  `RingMicromega` for the certificate idea), 2 new files
  (Numbers/LinearConstraint, FourierMotzkin) and lemmas in
  Hierarchy/OrderedField: constraints and their positive combinations,
  Fourier-Motzkin elimination over `Q`, `fm_refute_sound` in any
  ordered field; section 2 linear arithmetic (c) present; no stuck
  proofs. Commit `10bee6b`.
- 2026-10-17: original (Rocq Stdlib `Lra` for the interface), 3 new
  files (Numbers/LinarithSound, Linarith, LinarithTests) and numerals
  and constant products in LinearForm and LinearTerm: the tactic
  `linarith` over any ordered field by reflection to Fourier-Motzkin,
  eighteen `Reals/Inequalities` lemmas re-proved with it; section 2
  linear arithmetic complete; no stuck proofs. Commit `43c42ab`.
- 2026-10-18: UniMath, 3 new files (Combinatorics/Graph, MetricTree,
  Numbers/NatTree): pregraphs, `IsGraph`, graph morphisms with laws by
  computation, `IsMetricTree` with tree induction, the naturals as a
  metric tree; section 4 graphs present; no stuck proofs. Commit
  `60c8bcd`.
- 2026-10-18: Kuratowski-finite types and subtypes (Combinatorics/FinArith,
  KFiniteTypes, KFiniteDecidable, KFiniteSubtypes): the Fin sum, product
  and sigma equivalences, `KFinStruct` and `IsKFinite` with their
  closure, K-finite with decidable paths is `Finite` (its `fcard`
  computes), finite choice over `Fin n`, K-finite singletons and unions;
  section 4 K-finite node present; no stuck proofs. Commit `08e41c4`.
- 2026-10-18: Original, 2 new files (Analysis/IntermediateValue,
  MonotoneInverse): `ivt_zero` by the least upper bound, `ivt_value`,
  `ivt_value_rev`; the inverse `finv` of a continuous strictly
  increasing function, its laws, monotonicity and continuity at interior
  points; no `ExcludedMiddle`; section 5 IVT node present; no stuck
  proofs. Commit `91aa114`.
- 2026-10-18: Original, 1 new file (Analysis/IntegrationRules):
  `RiemannInt_by_parts` and its continuous-derivative form,
  `RiemannInt_substitution` into the oriented primitive and its form
  over `[phi a, phi b]`, under `ExcludedMiddle`; section 5 integration
  (f) present; no stuck proofs. Commit `68dd47c`.
- 2026-10-18: Original, 2 new files (Analysis/TaylorPoly, Taylor):
  towers of derivatives, `Rfact`, the Taylor polynomial, its value and
  derivative in the centre; `taylor_lagrange` by Rolle under
  `ExcludedMiddle`; section 5 Taylor node present; no stuck proofs.
  Commit `159d78f`.
- 2026-10-18: Original, 4 new files (Analysis/AbsoluteSeries, RatioTest,
  Radius, CauchyProduct): the comparison test and absolute convergence
  through the Cauchy criterion, the ratio test in both forms, Abel's
  lemma and the radius with convergence inside (under `ExcludedMiddle`)
  and divergence outside, Mertens' theorem; section 5 power series (a)
  present; no stuck proofs. Commit `4df47d2`.
- 2026-10-18: Original, 4 new files (Analysis/UniformConvergence,
  UniformDerivative, PowerSeriesTerms, PowerSeries): uniform convergence,
  continuity of uniform limits, the M-test, the derivative of a uniform
  limit by the mean value theorem, and the continuity and termwise
  derivative of a power series inside a radius; section 5 power series
  (b) present; no stuck proofs. Commit `dff4cd4`.
- 2026-10-18: the exponential. Analysis/ExpSeries, ExpBinomial and
  ExpModel: the series `exps` converges absolutely everywhere by the
  ratio test and Abel's lemma, `exps (x + y) = exps x * exps y` by
  Mertens' theorem and the binomial recursion of its Cauchy
  coefficients, `1 + x ≤ exps x` by pairing terms; the record
  `ExpModel` of the four Analysis/Exp axioms is inhabited by
  `exp_series_model`; section 5 exponential present; no stuck proofs.
  Commit `56a13a1`.
- 2026-10-18: the logarithm. Analysis/LnModel: the series exponential
  is positive, strictly increasing and continuous, `lns` is its inverse
  on the positive reals by the intermediate value theorem
  (`exps_lns`, `lns_exps`), and the record `LnModel` of the two
  Analysis/Ln axioms is inhabited over `exp_series_model`; section 5
  logarithm present; no stuck proofs. Commit `e7eedd3`.
- 2026-10-18: parametric integrals. Analysis/ParamCover,
  ParamContinuity and ParamDerivative: the tube lemma on [a, b], uniform
  closeness along a segment, `Heine_rect` on [a, b] x [c, d],
  `param_continuity` and Leibniz's `param_derivative`, all under
  ExcludedMiddle; section 5 parametric integrals present; no stuck
  proofs. Commit `6a43f82`.
- 2026-10-18: π and the Gaussian integral. Analysis/LipschitzIntegrable,
  Pi, JointContinuity, GaussianDerivative and Gaussian: integrability
  from a uniform modulus without ExcludedMiddle, `pi := 4 ∫₀¹ 1 / (1 +
  x²)` with `2 ≤ pi ≤ 4`, the algebra of joint continuity, and under
  ExcludedMiddle `(∫₀ᵗ exp (- x²))² + ∫₀¹ exp (- t² (1 + x²)) / (1 + x²)`
  constant by Leibniz's rule, so `gaussian_integral : is_improper gauss
  (sqrt pi)`; section 5 π and the Gaussian present; no stuck proofs.
  Commit `c253980`.
- 2026-10-18: finite probability spaces. Combinatorics/FinSumPermute and
  FiniteSum (sums over Fin n invariant under equivalences; `fsum` over a
  Finite type with no chosen enumeration), Probability/FiniteSpace,
  Conditional and Expectation (`FinProbSpace`, events, `prob`, `bayes`,
  `independent_not`, `expect`, `expect_indicator`, `expect_pmf_space`
  agreeing with the formula of `E_disc`); section 6 finite probability
  spaces present; no stuck proofs. Commit `bfdda3b`.
- 2026-10-18: the weak law. Probability/Markov, BinomialMoments and
  WeakLaw: Markov's and Chebyshev's inequalities, the binomial mass by
  its recursion with mean n p and variance n p (1 - p), and `weak_law`
  for the proportion of successes; re-proved without StatsLibBin, which
  the layers keep out of reach; section 6 weak law present; no stuck
  proofs. Commit `0a39337`.
- 2026-10-18: densities. Analysis/IntegralPiecewise, ExpPolyDecay and
  ImproperPiecewise (integrals unchanged at the ends of an interval,
  `x^k exp (- λ x)` tending to 0, improper integrals of piecewise
  functions and by primitives), Probability/Density, UniformDensity and
  ExponentialDensity (`Density`, `is_cdf`, `cdf_increment`, `cdf_mono`,
  expectations; uniform mean (a + b) / 2 and variance (b - a)² / 12;
  exponential cdf 1 - exp (- λ x), mean 1 / λ, variance 1 / λ²);
  section 6 densities present; no stuck proofs. Commit `dc888c4`.
- 2026-10-18: differential entropy (a). Analysis/ImproperAlgebra
  (whole-line improper integrals under pointwise equality, sums and
  scalars) and Probability/DiffEntropy (`xlogx`, `is_diff_entropy`;
  `uniform_entropy`: ln (b - a); `exponential_entropy`: 1 - ln λ);
  Cover and Thomas chapter 8 for the statements; section 6
  differential entropy (a) present; no stuck proofs. Commit `52f7bac`.
- 2026-10-18: differential entropy (b). Analysis/Sqrt (`ln_sqrt`,
  `sqrt_mult`), ImproperSubstitution (vanishing at infinity, the affine
  change of variables over the line, derivatives of vanishing
  functions), GaussianTail, Probability/NormalDensity (`normal`,
  `normal_formula`, total mass 1, mean μ, variance σ²) and
  NormalEntropy (`normal_entropy`: ln (2 π e σ²) / 2); Cover and Thomas
  chapter 8 for the statements; section 6 differential entropy (b)
  present; no stuck proofs. Commit `5922e1b`.
- 2026-10-18: KL between densities. Analysis/ImproperAlgebra gains
  `improper_le`; Probability/DensityKL (`kl_integrand`, `is_kl`,
  `kl_self`, `kl_nonneg` by Gibbs' inequality, `exponential_kl`:
  ln (λ / μ) + μ / λ - 1); Cover and Thomas chapter 8 for the
  statements; section 6 KL row present; no stuck proofs. Commit `43d1614`.
- 2026-10-18: equivalences of categories (a), the node split in two.
  UniMath Core.Functors, Equivalences.Core and Equivalences.FullyFaithful
  at 5ed6c6b: Categories/FullyFaithful (`fully_faithful`, `ff_inv`,
  `ff_reflect_iso`, essential surjectivity), Equivalence
  (`AdjEquivalence`, its functor fully faithful and split essentially
  surjective) and EquivalenceFromFF (`ishprop_preimage`, `rad`,
  `ff_essentially_surjective_adj_equivalence`); section 7 equivalences
  (a) present, (b) absent; no stuck proofs. Commit `5f32009`.
- 2026-10-18: equivalences of categories (b). UniMath catiso and
  CategoryEquality at 5ed6c6b: Categories/CategoryIso (`Catiso`, an
  isomorphism an adjoint equivalence, the converse between univalent
  categories) and CategoryEquality (under Univalence, the total space
  of isomorphisms contractible, `equiv_path_catiso`,
  `equiv_univalent_path_catiso`, `adj_equivalence_path`); section 7
  equivalences present; no stuck proofs. Commit `fe5ddfd`.
- 2026-10-18: slice, coslice and comma categories. UniMath slicecat,
  coslicecat and CommaCategories at 5ed6c6b: Categories/Slice (`slice`,
  `equiv_iso_slice`, `isunivalent_slice`), Coslice and Comma (`comma`,
  its projections, `comma_square`, `arrow_category`); section 7 slice
  row present; no stuck proofs. Commit `c1b4d6a`.
- 2026-10-18: monads. Monad (record `Monad`, `bind`, `unit_bind`,
  `bind_unit`, `bind_bind`, `identity_monad`, `adjunction_monad`),
  MonadAlgebra (`Algebra`, `algebra_precategory`, `free_algebra`,
  `forget_algebra`, `free_algebra_functor`, `free_forget_adjunction`),
  Kleisli (`kleisli`, `kleisli_left`, `kleisli_right`,
  `kleisli_adjunction`, `kleisli_monad_mult`); section 7 monads row
  present; no stuck proofs. Commit `dc90846`.
- 2026-10-18: exponentials. Exponential (`BinProducts`, `bp_map`,
  `prod_functor`, `IsExponential`, `Exponential`, `exp_lam`, `exp_beta`,
  `exp_eta`, `exp_lam_natural`, `iso_exponential`), CartesianClosed
  (`exp_functor`, `exp_adjunction`, `exponential_of_adjunction`,
  `CartesianClosed`, `cartesian_closed_hset`); section 7 exponentials
  row present; no stuck proofs. Commit `c0d699e`.
- 2026-10-18: presheaves. Presheaf (`presheaf_precategory`,
  `constant_presheaf`, `isterminal_presheaf`, `binproduct_presheaf`,
  `iso_functor_hset_pointwise`), Elements (`elements`, `elements_forget`,
  `elements_reflect_iso`, `elements_on_nattrans`), Representable
  (`IsUniversal`, `Representation`, `rep_map`, `universal_initial`,
  `representation_iso`, `iso_representation`, `yoneda_representation`);
  section 7 presheaves row present; no stuck proofs. Commit `be02b1b`.
- 2026-10-18: Kan extensions. Reflection (`Reflection`, `refl_map`,
  `iso_reflection`, `reflection_of_adjunction`, `reflections_adjunction`),
  Coreflection (the duals), KanExtension (`precompose`, `LeftKan`,
  `RightKan`, `lan_map`, `ran_map`, `iso_lan`, `iso_ran`,
  `global_lan_adjunction`, `global_ran_adjunction`), LanSets
  (`lan_sets`, by a set quotient), RanSets (`ran_sets`, by compatible
  families); section 7 Kan extensions row present; no stuck proofs.
  Commit `0b412df`.
- 2026-10-18: monoidal categories (a); the monoidal node split into
  (a), (b), (c) first. Monoidal (record `Monoidal`, `tensor_mor`,
  `tensor_mor_id`, `tensor_mor_comp`, the structure isomorphisms,
  `lunitor_inv_nat`, `runitor_inv_nat`), CartesianMonoidal
  (`cartesian_monoidal` by a projection-splitting tactic,
  `set_cartesian_monoidal`); section 7 monoidal (a) row present; no
  stuck proofs. Commit `a5ca567`.
- 2026-10-18: monoidal categories (b). MonoidalFunctor (`LaxMonoidal`,
  `StrongMonoidal`, `identity_strong_monoidal`, `comp_lax_monoidal`,
  `comp_strong_monoidal`), MonoidalNat (`IsMonoidalNat`,
  `ismonoidalnat_id`, `ismonoidalnat_comp`); section 7 monoidal (b) row
  present; no stuck proofs. Commit `fb811be`.
- 2026-10-18: monoidal categories (c). MonoidalCoherence
  (`lwhisker_unit_faithful`, `rwhisker_unit_faithful`,
  `triangle_lunitor`, `triangle_runitor`, `lunitor_unit_tensor`,
  Kelly's `unitors_coincide` and `unitors_inv_coincide`, `triangle_inv`,
  `triangle_lunitor_inv`, `pentagon_inv`); section 7 monoidal (c) row
  present; no stuck proofs. Commit `bc11b97`.
- 2026-10-18: groups (section 9, first node; opens `theories/Algebra/`).
  GroupHom (`IsGroupHom`, `grouphom_unit`, `grouphom_inv`, identity,
  composites, `isgrouphom_inverse`), Subgroup (`IsSubgroup`,
  `issubgroup_criterion`, `subgroup_group`, trivial, whole,
  intersection, preimage), KernelImage (`kernel`, `image`,
  `injective_kernel_trivial`), SubgroupGenerated (`word`, `generated`,
  `generated_rec`, `generated_functor`); section 9 groups row present;
  no stuck proofs. Commit `65b12f2`.
- 2026-10-18: normal subgroups and the isomorphism theorems (section 9,
  second node). NormalSubgroup (`IsNormalSubgroup`, trivial, whole,
  abelian, `isnormal_kernel_hom`, `coset` with its relation instances,
  `coset_op_l`/`_r`, `coset_inv`, the `group_paths` tactic),
  QuotientGroup (`quotient_group`, `isgrouphom_qclass`,
  `issurj_qclass`, `quotient_rec`, `quotient_rec_unique`, under
  Univalence `kernel_qclass`), FirstIsomorphism (`first_isomorphism`
  onto the image, `first_isomorphism_surj`; Funext), SecondIsomorphism
  (`products`, `isnormal_restrict`, `second_isomorphism`; Univalence),
  ThirdIsomorphism (`quotient_sub`, `third_isomorphism`; Univalence);
  KernelImage header and ledger row corrected to the upstream names;
  section 9 row present; no stuck proofs. Commit `e96b661`.
- 2026-10-18: finite groups and actions (section 9, third node).
  LeftCoset (`left_cosets`, `lcoset`, `equiv_coset_subgroup`, under
  Univalence `finite_left_cosets`, `index`), Lagrange (`lagrange`,
  `divides_fcard_subgroup`, `fcard_quotient_group`), GroupAction
  (`IsAction`, `action_equiv`, `isaction_left_mult`,
  `isaction_trivial`, `isaction_cosets`, `IsEquivariant`), and the
  original OrbitStabiliser (`orbit`, `stabiliser`, `orbit_stabiliser`,
  `orbit_stabiliser_card`); section 9 row present; no stuck proofs.
  Commit `eacf0c6`.
- 2026-10-18: the symmetric group and the sign (section 9, fourth
  node; original). SymmetricGroup (`perm`, `symmetric_group`, `swap`,
  `swap_comm`, `swap_mul_self`, `swap_conj`), Transpositions
  (`perm_extend`, `transpositions_generate`), PairSums (`nat_ltb`,
  `fin_to_nat_inj`, `sum_fin_plus`, `sum_fin_swap`, `fold_pairs`), Sign
  (`inversion`, `sign`, `sign_compose`, `isgrouphom_sign`,
  `sign_last_two`, `sign_swap`); section 9 row present; no stuck
  proofs. Commit `28e84e9`.
- 2026-10-18: abelian groups (section 9, fifth node). AbHom (`hom_add`,
  `isabgroup_hom`, `ab_hom`, pre- and postcomposition homomorphisms),
  Biproduct (`ab_biprod`, `biprod_rec`, `biprod_rec_eta`,
  `isequiv_biprod_rec`, `biprod_corec`, diagonal, codiagonal), IntPower
  (`pow`, `pow_add`, `pow_unique`, `pow_op`, `sum_fin_const`,
  `grouphom_sum_fin`), Cyclic (`multiples`, `cyclic`, `cyclic_in`,
  `cyclic_generated`, `cyclic_rec`); section 9 row present; no stuck
  proofs. Commit `6abcdfc`.
- 2026-10-18: zero objects, monics and epis, kernels and cokernels
  (section 7, additive and abelian (a); the node split into (a)-(e)).
  ZeroObject (`IsZero`, `ZeroObject`, `zero_arrow`, its composition
  laws, `zero_arrows_agree`, `iso_zero`, `unit_zero`), MonicEpi
  (`IsMonic`, `IsEpi`, composites, cancellation, isomorphisms,
  `ismonic_hset`), Kernel (`IsKernel`, `Kernel`, `ker_in`,
  `ismonic_ker_arrow`, `iso_kernel`, `kernel_id`), Cokernel (the duals);
  section 7 row (a) present; no stuck proofs. Commit `6e3cb69`.
- 2026-10-18: preadditive categories (section 7, additive and abelian
  (b)). Preadditive (`IsPreadditive`, `Preadditive`, composition with
  zero and negatives, `ispreadditive_opposite`, `unit_preadditive`),
  PreadditiveKernel (`zero_arrow_unit`, `ismonic_vanish`,
  `isepi_vanish`, `ismonic_neg`, `isepi_neg`, `ker_in_add`,
  `coker_out_add`); row (b) present; no stuck proofs. Commit `a912a65`.
- 2026-10-18: additive categories (section 7, additive and abelian
  (c)). DirectSum (`IsDirectSum`, `DirectSum`, `ds_pair`, `ds_copair`,
  the splitting and extensionality lemmas, `isbinproduct_ds`,
  `isbincoproduct_ds`, injections monic, projections epi), Additive
  (`Additive`, `ad_binproduct`, `ds_map` with its identity and
  composition laws, `opposite_additive`, `unit_additive`); row (c)
  present; no stuck proofs. Commit `b17c40e`.
- 2026-10-18: abelian categories (section 7, additive and abelian
  (d)). Abelian (`Abelian`, `monic_kernel`, `epi_cokernel`,
  `monic_epi_isiso`, `monic_epi_iso`, `opposite_kernel`,
  `opposite_cokernel`, `opposite_abelian`, `unit_abelian`),
  AbelianKernel (`iszero_iso`, `zero_kernel`, `zero_cokernel`,
  `ismonic_iskernel_zero`, `isepi_iscokernel_zero`,
  `ismonic_ker_zero`, `isepi_coker_zero`); row (d) present; no stuck
  proofs. Commit `71e8412`.
- 2026-10-18: exact sequences and the five lemma (section 7, additive
  and abelian (e)). AbelianPullback (`pb_ob`, `ispullback_pb`,
  `isepi_pb_pr2`, `Cover`, `epi_cover`, `isepi_cover_id`), Exact
  (`IsExact`, `exact_cover`, `exact_of_covers`, `ismonic_exact`,
  `isepi_exact`, `exact_kernel`), ShortExact (`ShortExact`,
  `iskernel_exact_monic`, `iscokernel_exact_epi`,
  `short_exact_kernel`), FourLemma (`four_lemma_monic`,
  `four_lemma_epi`), FiveLemma (`five_lemma_isiso`,
  `short_five_lemma`); row (e) present; no stuck proofs. Commit
  `56c90af`.
- 2026-10-18: free monoids and free groups, presentations (section 9).
  FreeMonoid (`IsMonoidHom`, `free_monoid`, `free_monoid_rec`,
  `free_monoid_rec_unique`, `equiv_free_monoid_rec`), FreeGroupWords
  (`word_inv`, `reduce`, `fg_carrier`, `fg_mul`, `fg_inv`), FreeGroup
  (`free_group`, `fg_gen`, `fg_rec`, `fg_rec_unique`, `equiv_fg_rec`),
  NormalClosure (original: `normal_closure`, `isnormal_normal_closure`,
  `normal_closure_rec`), Presentation (`Presentation`,
  `presented_group`, `pres_rec`, `pres_rec_unique`); row present; no
  stuck proofs. Commit `2e7d050`.
- 2026-10-18: ring homomorphisms, ideals, quotient rings (section 9).
  RingHom (`IsRingHom`, `ringhom_zero`, `ringhom_neg`,
  `isringhom_inverse`), Ideal (`IsLeftIdeal`, `IsRightIdeal`,
  `IsIdeal`, `isideal_sum`, `isideal_kernel`, `isideal_preimage`,
  `isideal_multiples`), IdealGenerated (`ideal_generated`,
  `ideal_generated_rec`, `ideal_principal_multiples`), QuotientRing
  (`quotient_ring`, `kernel_qr_class`, `qr_rec`,
  `iscommutativering_qr`), RingFirstIsomorphism
  (`isinjective_ring_first_iso_map`, `ring_first_isomorphism`); row
  present; no stuck proofs. Commit `ea6a436`.
- 2026-10-18: the Chinese remainder theorem and localisation
  (section 9). CRingNormal (`cexpr`, `cnormalize`), CRingTactic
  (`cnorm_sound`, the reflective `cring_paths` tactic for commutative
  ring identities), ProductRing (`product_ring`, `ring_pair`),
  ChineseRemainder (`ideal_coprime`, `issurj_crt_map`,
  `chinese_remainder`, `crt_equiv`), Localization (`IsMultiplicative`,
  `Fraction`, `fraction_eq`, `frac_plus_wd`), LocalizationRing
  (`iscommutativering_loc`, `loc_in`, `loc_in_recip`,
  `loc_ind_hprop`), LocalizationRec (`loc_rec`, `isringhom_loc_rec`,
  `loc_rec_unique`); row present; no stuck proofs. Commit `46444dc`.
- 2026-10-18: modules over a ring (section 9). Module (`Scalar`,
  `IsLeftModule`, `scalar_zero_l`, `scalar_neg_l`, `scalar_sum_fin`,
  `isleftmodule_self`), ModuleHom (`IsModuleHom`,
  `ismodulehom_compose`, `ismodulehom_inverse`), Submodule
  (`IsSubmodule`, `isleftmodule_submodule`, `issubmodule_sum`,
  `issubmodule_kernel`, `issubmodule_image`), QuotientModule
  (`isleftmodule_qm`, `qm_rec`, `module_first_isomorphism`),
  FreeModule (`fvec`, `kronecker`, `sum_fin_single`,
  `fvec_decompose`), FreeModuleRec (`fvec_rec`, `fvec_rec_basis`,
  `fvec_rec_unique`); row present; no stuck proofs. Commit `52978c0`.
- 2026-10-18: matrices over a ring (section 9). Matrix (`matrix`,
  `isleftmodule_matrix`, `matrix_mult`, `identity_matrix`,
  `matrix_mult_assoc`, `matrix_mult_identity_l`), MatrixRing
  (`isring_matrix`, `matrix_ring`, `matrix_apply`, `matrix_apply_mult`,
  `matrix_of_hom_apply`, `matrix_apply_of_hom`), MatrixTranspose
  (`matrix_transpose`, `matrix_transpose_mult`, `matrix_trace_mult`,
  `matrix_diag_mult`); row present; no stuck proofs. Commit `a576854`.
- 2026-10-18: polynomials over a commutative ring (section 9),
  original. PolyList (`coeff`, `padd`, `pmul`), PolyCongruence
  (`peq`, `peq_pmul_l`), Polynomial (`poly`, `pcoeff`, `const`, `var`,
  `horner`), PolyRing (`iscommutativering_poly`, `var_mult`), PolyEval
  (`peval`, `isringhom_peval`, `peval_unique`, `eval`), PolyDegree
  (`deg_lt`, `pcoeff_mult_top`, `IsMonicDeg`), PolyDivision
  (`division_unique`, `division`, `pdiv_pmod`, `deg_lt_pmod`); row
  present; no stuck proofs. Commit `f9c6808`.
- 2026-10-18: universal algebra, first half (section 9; row split),
  Coq-HoTT `Algebra.Universal`, restated to finite arities. UAlgebra
  (`Signature`, `UAlgebra`, `path_ualgebra`), UAHom (`IsUAHom`,
  `UAHom`, `path_uahom`, `uahom_compose`, `isuahom_inverse`), UATerm
  (`Term`, `extend_drel`, `isequivrel_extend_rel`), UATermSet
  (`ishset_term`, `term_algebra`, `isinj_tops`), UATermRec
  (`term_rec`, `term_algebra_ump`, `term_rec_unique`); row present; no
  stuck proofs. Commit `4f7a335`.
- 2026-10-18: universal algebra, second half (section 9), Coq-HoTT
  `Algebra.Universal.Congruence` and `Classes.theory.ua_*`, restated to
  finite arities. FinQuotient (original: `fin_quotient_ind_hprop`,
  `fin_quotient_rec`, `fin_merely_choice`), UACongruence
  (`IsCongruence`, `cong_ker`), UAQuotient (`quotient_algebra`,
  `qa_rec`, `quotient_algebra_ump`), UASubalgebra (`subalgebra`,
  `in_image`, `IsUAIso`), UAFirstIso (`first_isomorphism`,
  `first_isomorphism_surj`, `first_isomorphism_inj`), UASecondIso
  (`second_isomorphism`), UAThirdIso (`cong_quotient_class`,
  `third_isomorphism`); row present; no stuck proofs. Commit `de2fe25`.
- 2026-10-18: constructive algebra, first half (section 9; row split),
  UniMath `Algebra.Apartness`, `ConstructiveStructures` and Coq-HoTT
  `Classes.theory.apartness`, `fields`. ApartRing (`IsApartRing`,
  `apart_plus_r`, `apart_neg`, `apart_minus_zero`, `mult_apart_zero_l`,
  `isapartring_decidable`), Field refounded on `IsApartRing`,
  ConstructiveField (`field_inv_unique`, `field_mult_apart_zero`,
  `field_inv_mult`, `field_equal_quotients`); row present; no stuck
  proofs. Commit `87c0899`.
- 2026-10-18: constructive algebra, second half (section 9), Coq-HoTT
  `Classes.interfaces.orders`, `Classes.orders.*`, HoTT Book 11.2.
  PseudoOrder (`IsPseudoOrder`, `IsFullPseudoOrder`), PseudoOrderedRing
  (`IsPseudoOrderedRing`, `pseudo_mult_nonneg`, `pseudo_zero_lt_one`),
  LatticeOfOrder (`IsLatticeOrder`, `islattice_latticeorder`),
  ConstructiveOrderedField (`IsConstructiveOrderedField`, `cof_inv_pos`,
  `cof_inv_lt`), DecidablePseudoOrder
  (`isconstructiveorderedfield_decidable`), Numbers/RationalsConstructive
  (`isconstructiveorderedfield_Q`); row present; no stuck proofs.
  Commit `12d9547`.
- 2026-10-18: divisibility, gcd and Bézout on the integers (section 10),
  over the kernel's `Spaces.Nat.Division`, Stdlib `Znumtheory` for the
  statement list. Algebra/Divisibility (`multiples_of_trans`,
  `multiples_of_neg_l`, `multiples_of_ringhom`), IntAbs (`int_abs`,
  `int_abs_mul`, `int_abs_eq`), IntDivides (`multiples_of_iff_nat`,
  `decidable_multiples_of_int`, `multiples_of_antisym_int`), IntGcd
  (`int_gcd`, `multiples_of_gcd`, `int_gcd_unique`), IntBezout
  (`int_bezout`, `int_coprime_iff_bezout`, `int_gauss`,
  `int_coprime_mult_divides`); row present; no stuck proofs. Commit
  `2922317`.
- 2026-10-18: primes (section 10), over the kernel's
  `Spaces.Nat.Division`. PermutationCons (`perm_select`), PrimeDivides
  (`prime_divides_prime`, `prime_divides_list_prod`,
  `int_prime_divides_mult`, `int_coprime_prime`), InfinitePrimes
  (`prime_gt`, `primes_unbounded`), PrimeFactorization
  (`prime_factorization_list`, `prime_factorization_unique`); row
  present; no stuck proofs. Commit `549abd3`.
- 2026-10-18: the integers modulo `n` (section 10), original over
  `QuotientRing`. IntMod (`zmod`, `zmod_eqb`, `zmod_path_iff` without
  Univalence, `decidablepaths_zmod`), IntModUnits
  (`zmod_unit_iff_coprime`), IntModField (`inv_zmod`,
  `isdecfield_zmod`, `isfield_zmod`); row present; no stuck proofs.
  Commit `1298d0f`.
- 2026-10-18: Euler's and Fermat's theorems with the totient (section 10,
  row (a) of a split row), original. FiniteAbelianPower
  (`abgroup_pow_card`), IntResidue (`int_residue`,
  `int_residue_unique`), IntModFinite (`equiv_zmod_finnat`,
  `finite_zmod_units`), Totient (`totient`, `fcard_zmod_units`,
  `totient_prime`), Euler (`euler`, `fermat`, `fermat_little`); row
  present; no stuck proofs. Commit `c651821`.
- 2026-10-18: Wilson's theorem (section 10, row (b)), original. ListNoDup
  (`list_nodup`, `perm_nodup`), InversePairs (`inverse_pairs_prod`),
  WilsonResidues (`residues`, `residues_prod`, `residues_full`,
  `residues_nodup`), Wilson (`zmod_square_one`, `wilson_zmod`,
  `wilson`); IntMod names its operations on `zmod n`; row present; no
  stuck proofs. Commit `11466f1`.
- 2026-10-18: The Chinese remainder theorem for the integers (section
  10), original. IntCRT (`int_ideal_coprime`, `int_crt_solution`,
  `int_chinese_remainder`, `int_chinese_remainder_unique`), IntModCRT
  (`zmod_crt_map`, `zmod_crt_inv`, `zmod_crt_equiv`, ring
  homomorphisms both ways, no Univalence); row present; section 10
  complete; no stuck proofs. Commit `f86b45d`.
- 2026-10-18: Vectors and linear maps (section 11, row 1), original
  over section 9's free modules and matrices. VectorSpace (`span`,
  `span_least`, `lin_indep`, `span_fbasis`, `lin_indep_fbasis`,
  `scalar_cancel`, `matrix_apply_columns`), LinearMap
  (`modulehom_injective`, `matrix_of_hom_compose`, `equiv_matrix_hom`,
  `matrix_invertible_iff`); row present; no stuck proofs. Commit
  `6f35383`.
- 2026-10-18: Gaussian elimination (a), row operations (section 11),
  from UniMath RowOps; the elimination row split into (a)-(d). RowOps
  (`add_row_mult`, `scale_row`, their elementary matrices and
  inverses), RowSwitch (`switch_row`, `matrix_inverse_solutions`); row
  (a) present; no stuck proofs. Commit `8713661`.
- 2026-10-18: Gaussian elimination (b), row echelon form (section 11),
  from UniMath Elimination. Echelon (`is_leading`, `is_row_echelon`,
  `IsPivoted`, `pivoted_echelon`, `pivoted_extend`), ClearColumn
  (`clear_matrix`, `clear_matrix_inverse`, `matrix_inverse_mult`),
  Elimination (`search_nonzero`, `elimination_found`,
  `gaussian_elimination`, computing); row (b) present; no stuck
  proofs. Commit `00164eb`.
- 2026-10-18: Gaussian elimination (c), back substitution and
  invertibility (section 11), from UniMath Corollaries.
  BackSubstitution (`back_sub`, `back_sub_spec`, `back_sub_unique`,
  `upper_triangular_inverse`), Invertible (`pivoted_full_upper`,
  `matrix_invertible_dec` computing over the two-element field,
  `right_inverse_invertible`, `left_inverse_invertible`); row (c)
  present; no stuck proofs. Commit `a91183b`.
