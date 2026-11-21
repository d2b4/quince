# Backlog

Open work, dated when added. Remove a line when it lands or is
answered; do not maintain status columns. Search this file for the row
or file in hand; it is not read whole.

Not here: a trap met while proving goes to the
[pitfalls](pitfalls.md); what a batch did goes in its commit message;
owner-approved work placed ahead of new rows goes under "Open
foundation gaps" in the concept map, where selection finds it.

## Questions for the owner

One line per question, with the options and what each costs. A session
that writes one takes the next item of the selection order and does not
wait. The answer arrives relayed and is recorded by
[decisions.md](decisions.md), "When a decision arrives"; the batch that
folds it removes the line.

- 2026-11-20: "The source ledger generated from the headers" (concept
  map, open foundation gaps) waits on the owner. The trial found 3,331
  files under `theories/`, all of them in a ledger row. A header has no
  place for a row's upstream line count, port kind or pinned commit,
  nor for its note: about 1.6 MB of text across 3,325 rows, a median
  of 527 characters a file, much of it repeating the header's prose. A
  check now in `scripts/check_standards.py` compares the ledger with
  the tree and the headers, so a rename fails `make verify` until its
  row's path is edited. Options: (a) stop at the check: no header
  changes, and a rename costs that one-line ledger edit; (b) add a
  short provenance line (source, module, commit, upstream lines, kind)
  to each of the 3,331 headers and generate the ledger's tables from
  them, leaving the notes in the ledger keyed by file: one full rebuild
  (about 20 minutes), and a rename still moves a note's key; (c) as
  (b), and also move each note into its header: header text grows by
  about 1.6 MB, and the per-source files keep only URL, licence, route
  and commit. (b) and (c) are mechanical changes of more than twenty
  files that alter only source text (`entry/mechanical-change.md`,
  guard rails 1 and 3), so they need the owner's go-ahead with this
  file count.
- 2026-11-20: one definition of a chart. Section 23's (h1b) landed
  `Differential/ModelChart.IsModelChart`, charts onto any space `E`,
  and section 24's `Chart.IsChart` is its case `E = fvec n`
  (`ischart_modelchart`, `modelchart_ischart`, a definitional round
  trip). Section 24's 67 files that import `Chart` or `Atlas` still use
  `IsChart`, its field names and `IsSmoothAtlas` (smoothness by
  partials). Options: (a) keep both, with the agreement pair as now: no
  further cost, two classes with the same fields; (b) make `IsChart` a
  notation or definition for `IsModelChart (openE := open_fvec n)` and
  rename its fields' uses: a mechanical change over those 67 files
  that alters only source text, one full rebuild; (c) as (b), and also
  state `IsSmoothAtlas` as `Differential/BanachAtlas.IsBanachAtlas` at
  `R`ⁿ: needs smoothness by partials to give a Fréchet tower (the
  converse of section 23's (c5)), a proof batch before the sweep.
- 2026-10-23: section 32's row "Excluded middle" is blocked. Coq-HoTT's
  `ExcludedMiddle` declares `Monomorphic Axiom ExcludedMiddle : Type0`
  and `Axiom LEM`; re-proving the module in a Quince file declares an
  `Axiom` outside `AXIOM_FILES` (scripts/check_standards.py) and moves
  two names of audit/allowed-axioms.txt, and every file that imports
  the kernel's module would switch to it. Either the owner allows that file (and the audit
  names), or the row becomes a class with a `LEM` field and no
  axiom, which changes the interface; until then the selection rule
  passes over it.
- 2026-10-23: section 32's Suspensions (b4b2) is blocked by the layer
  table: files of `Hierarchy/` and `Algebra/` (`git grep -lE
  'Homotopy.ExactSequence|Modalities.Identity' theories/Hierarchy
  theories/Algebra`) still import the kernel's `Homotopy/ExactSequence`
  or `Modalities/Identity`, for `FiberSeq`, `classify_fiberseq`,
  `IsComplex`, `cxfib`, `IsExact` and `purely`, and neither
  `Hierarchy/` nor `Algebra/` may import `SyntheticHomotopy/`, where
  Quince's re-proofs live. A fix moves the loop-free part
  (`IdentityModality`, `IsComplex`, `cxfib`, `pfib_cxfib`, `IsExact`
  and its equivalence lemmas, `FiberSeq`, `classify_fiberseq`) into
  `Hierarchy/` beside `PointedFiber` and `ObjectClassifier`, leaving
  the loop and truncation lemmas in `SyntheticHomotopy/`; it needs a
  plan of its own (or an owner decision on the layer table).

## Open work

- 2026-11-20: `Functional/McShane`'s header and ledger note 189 name
  the formula `Φ v = sup_{w ∈ W} (φ w − c ‖w − v‖)` after McShane from
  memory; no work of McShane's was read. Find his paper on extending
  Lipschitz functions (from memory: *Extension of range of functions*,
  Bull. Amer. Math. Soc. 40, 1934), check the formula there, and cite
  it with its page, or drop the attribution.
- 2026-11-20: section 21's "Over-parametrised gradient descent (b)" and
  "The neural tangent kernel" are blocked: (b) needs Gaussian vectors
  in `R`ᵈ and matrix concentration for the Gram matrix at
  initialisation, the kernel row needs Gaussian process limits, and no
  map row holds either. Split them, or add the probability rows first.
- 2026-11-20: after S15-18, some of the about 200 places in the map's
  sections, the ledger and `theories/` headers that say a result is
  "under `Funext`" may describe a file whose declarations now take
  `Univalence` instead (S15-19 fixed sections 5 and 15 and the ledgers
  of `Analysis/MultiIdentity` and `StirlingError`). Check one against
  `About` when a batch touches its file; `grep -rn 'under .Funext'`
  lists them.
- 2026-11-18: optional (owner, 2026-11-18, the split request, item 6):
  the out-of-memory instance searches of `Statistics/MLENormal`,
  `BetaLaw` and `GammaLaw` may come from search unfolding the
  transparent `Rinv`; `#[export] Typeclasses Opaque Rinv` in
  `Reals/Structure`, beside the `Hint Cut` list, may stop them. Try it
  when a batch touches them.
- 2026-10-22: the rocq MCP server's `rocq_start` by theorem fails for a
  theorem inside a `Section` whose `Context` it uses ("The reference X
  was not found"), and by position returned no goals in
  `Algebra/PGroup` and timed out (120 s) in
  `Combinatorics/ClassCount`, both of which build in seconds; that
  batch fell back to `dune build` and its error messages. Find whether
  the server replays the section context, and note the workaround in
  AGENTS.md.
- 2026-10-22: `Combinatorics/Forests` defines `IsAcyclic` as every
  edge a bridge, Mathlib's `isAcyclic_iff_forall_isBridge` form. Prove
  it equivalent to having no cycle, as Mathlib defines it, over the
  list walks of `Combinatorics/GraphWalks` (since 2026-10-22; a cycle
  is a closed trail of `GraphTrails` with no repeated vertex but its
  ends).
- 2026-10-22: Coq-HoTT's `WildCat/SetoidRewrite` (rewriting with
  2-cells through `Proper` instances) needs `CMorphisms` and
  `CRelationClasses`, Stdlib modules, and no file may import Stdlib
  (`docs/standards/imports-and-layers.md`, since 2026-11-18): rewrite
  it on the kernel's own classes.
- 2026-10-21: measure and probability universes, two traps still
  worked around (known defect S6-16, fixed 2026-10-21, left them). The
  product σ-algebra's `swap_pair` puts the source's σ-algebra a
  universe above the target's, so `Measure/Tonelli` and `Fubini` take
  both orders from `IteratedIntegral` along a pairing with no swap; and
  `Probability/IndependentProduct` keeps `Rabs_Rmax_pos_le` and
  `Rabs_Rmax_neg_le` (`Reals/Parts`' `pos_part_abs` and `neg_part_abs`
  through `Rmax`), since citing `Parts` made `independent_product`'s
  universe constraints stricter; removing them needs the file written
  with `pos_part`/`neg_part` throughout, or the constraint's cause
  found. `Probability/IndependentSelection`, and `IndependentLeaveOut`
  over it, still take `HasTrChoice 0 nat` for Dynkin's theorem at every
  universe; a leave-one-out product by `IndependentBlock`'s route (an
  induction over the maps `h k`, not over new sequences) might remove
  it from `IndependentLeaveOut`.
- 2026-10-18: design note on countable choice (owner decision,
  2026-10-21: no batch). `Topology/NearestExists` takes `HasTrChoice 0
  nat` to choose a minimising sequence; since the nearest point is
  unique, completeness for Cauchy filters or nested closed sets of
  shrinking diameter might give it without choice. The `Lp` classes
  (`Measure/LpSpaceComplete`, `L2Sub`, `CondExpL2` and everything built
  on them) pick representatives and need choice by design.
- 2026-10-21: sections 22 to 30 of the concept map, their reading lists
  under `docs/literature/` and seven layers (`Complex/`, `Functional/`,
  `Differential/`, `Fourier/`, `PDE/`, `Synthetic/`,
  `AnalyticCombinatorics/`) were added at the owner's request, with
  rows appended to sections 5, 6, 7, 11, 12 and 13. Their chapter and
  section numbers not marked † in `docs/literature/` are from memory:
  check each against the work before a file header cites it.
- 2026-10-23: `SyntheticHomotopy/QuasiIdempotent`'s header cites
  Lurie's Higher Algebra, Lemma 7.3.5.14, from Coq-HoTT's comment in
  `Idempotents`; the work was not in the library, so neither the
  lemma's number nor its edition was checked. Read it in a dated
  version of Higher Algebra and give the edition, or correct the number.
  The citation sweep (2026-11-07) read the author's version of
  September 18, 2017: its section 7.3.5 ends at Lemma 7.3.5.13, and no
  lemma there on idempotents with one extra datum was found; the number
  is likely from an earlier version.
- 2026-11-07: the third column of `docs/sources/ledger/Coq-HoTT.md`
  mixes conventions: rows for whole modules of section 32's first rows
  (`Diagrams/*`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`,
  `Idempotents`) give total lines, where section 32's map counts
  non-blank lines and most later rows count the range's non-blank lines.
  Fix one convention in `docs/sources/ledger.md` and recount.
- 2026-10-23: a module of a kernel directory outside the closed core
  may itself import `WildCat` or `Categories`, above the kernel line
  (`Colimits/CoeqUnivProp` imports nine `WildCat` modules), and
  `scripts/check_standards.py` rejects a Quince file that copies the
  import. Before planning a section 32 row, grep its upstream modules
  for `WildCat` and `Categories`; such a module is re-proved onto
  Categories' `Wild*` files, whose classes (`Hom`, `CatId`,
  `CatComp`) differ from upstream's `IsGraph` and `Is01Cat`, and is
  better its own row, as Colimits of diagrams (d) is.
- 2026-10-23: a kernel seed may declare axioms of its own, beyond its
  path constructors: `Spaces/No/Core` has `No_Empty_admitted`, an
  element of an empty type, behind its order eliminators. The
  assumption audit fails on the first theorem that reaches one until
  `audit/allowed-axioms.txt` lists it with why; before porting over a
  seed, `Print Assumptions` one of its eliminators.
- 2026-10-23: `SyntheticHomotopy/HatcherAcyclic` proves an initial
  Hatcher algebra acyclic but, like agda-unimath, does not construct
  one. The presentation complex (the bouquet of two circles,
  `SyntheticHomotopy/Bouquet`, with two discs attached along
  `a⁵ b⁻³` and `b³ (ab)⁻²`, as pushouts of the kernel) and its
  initiality would make the result unconditional.
- 2026-10-23: `scripts/check_standards.py`'s duplicate-name check reads
  a comment line that begins with a declaration keyword as a
  declaration: `Lemma A.2, printed p. 172` in a header and `Theorem
  A.1.5` in `Measure/MeasureUnique` both declared `A`. Skip text inside
  `(* ... *)` before matching keywords; until then, reflow such a
  comment so the keyword does not start its line.
- 2026-10-28: MDP's Sample complexity (b5c3b), theorem 3's `ln N`
  factor for adaptive algorithms, is blocked: no source read proves it
  (docs/hints/15-mdp.md, "Next, (b5c3b)"), and the missing step, a
  high-probability lower bound on `Σ_z min(post_z, 1 - post_z)` under
  adaptive sampling, is research rather than a port. A candidate to
  read, named from memory and unchecked: Simchowitz, Jamieson and
  Recht, "The Simulator" (COLT 2017), on lower bounds for adaptive
  sampling with a `log n` factor. Row (b), the far target over it,
  waits for it.
- 2026-11-20: Dependence on initial data (g3b4c), section 23, is blocked,
  and with it (g3b4) and section 24's Vector fields (d). The hint's route
  globalizes the local flow with `PicardBox.box_field` and applies
  `UniformDerivAlong.differentiable_dependence_continuous`, but that theorem
  (like `LinearizeAlong.differentiable_dependence_deriv`) asks `f t`
  differentiable at every `z`, with `IsContinuousDeriv` on all of `R × Rⁿ`,
  and `box_field` composes with `ball_retract`, which is not differentiable
  on the sphere `‖y − x₀‖ = δ`. Two routes, each more than one batch: (1)
  versions of `LinearizeAlong`, `DependenceRemainder` and
  `UniformDerivAlong` whose derivative hypotheses hold only in a tube about
  the curve `φ x₀` and whose solutions start only near `x₀`, as Teschl's
  proof uses them (pp. 46–47); (2) a smooth cutoff `χ f`, `χ = 1` near the
  box, from `Differential/SmoothBump`, with the product rule in `x` and a
  global Lipschitz bound from its compact support. The (g3b4) hint's step 3
  says this; a row for whichever route is chosen, in section 23 before
  (g3b4), would unblock it.
- 2026-11-20: The Frobenius theorem, section 24, is blocked. Its hint's
  step 2 (vanishing brackets give commuting flows, Michor 3.16) needs the
  flow's derivative in the initial value for fields on an open set of
  `R`ⁿ, which is (g3b4), blocked (the line above); `Differential/Flow`
  has flows only for fields Lipschitz on all of `R`ⁿ. The global
  version (Michor 3.20) also needs Vector fields on manifolds (d). A
  row for commuting flows of `C¹` fields Lipschitz on all of `R`ⁿ, by
  `DifferentiableDependence` and uniqueness of the variational
  equation, could be split out first, but the local theorem still
  needs flows on an open set.
- 2026-11-20: The divergence theorem, section 24, is blocked. Its row
  needs the Hodge star or a unit normal (Sjamaar, sections 2.4 and 8.3,
  per the hint), which no row holds and no candidate in
  `docs/sources/citation-sweep/24-manifolds.md` supplies. A row for the
  Hodge star on forms on `R`ⁿ, in section 24 before the divergence
  theorem, would unblock it.
- 2026-11-20: Bayesian inference (c), section 22 (Doob's theorem), is
  blocked, and (d) with it. Miller, arXiv 1801.03122v1, proves Theorem 2.2
  through measurable recovery of `θ` (Theorem 4.1, p. 7, PDF text), which
  rests on the Lusin–Souslin theorem (his Theorem 4.2: a Borel map
  injective on a Borel set has a Borel image and a Borel inverse there,
  for which he cites Kechris, Corollary 15.2).
  The map has no row for Polish spaces, analytic sets or that theorem, so
  the prerequisite would be a new subject (docs/vision.md,
  docs/literature.md), not a row of section 22.
- 2026-11-20: Kripke semantics (e), section 19, is blocked. It needs
  Forster, Kirst and Wehr's Lemma 61 (`L`'s halting problem reduces to
  `⊢c` through PCP) and Lemma 63 (`⊢` is `L`-enumerable), pp. 21-22.
  No row defines PCP or a reduction to it, and the hint for
  Incompleteness (e4e6d) records the same missing chain
  (`Halt ⪯ PCP`, from works not stored).
- 2026-10-31: Hyperdoctrines (g2h2), the tripos-to-topos construction,
  is blocked: `Topos` asks for `Pullbacks` of every cospan of classes
  in `partial_setoid_precategory`, and `ps_pullback` of
  `Logic/PartialSetoidPullback` is built from representatives. A class
  of `Logic/PartialSetoidCategory` cannot be eliminated into
  `PullbackOf`, which is not a set. UniMath's hyperdoctrines have
  posets as fibres, where a morphism is its relation. A foundation row
  that would unblock it: first-order hyperdoctrines whose fibres are
  antisymmetric and sets, under which, with entailment a proposition,
  `ps_class` should be an equivalence (unchecked), so every class has a
  chosen representative.
- 2026-10-31: Elementary toposes (c2), falsity and disjunction on Ω,
  is blocked: it needs an initial object and images in a topos, and no
  row provides either. UniMath's `SubobjectClassifier.Operations`
  (sections 1 and 3) takes a strict initial object and a regular
  category as hypotheses. A row that would unblock it: finite colimits
  of a topos (Paré's theorem, from memory and unchecked) or images of a
  topos, or a decision to state (c2) under those hypotheses.
- 2026-10-29: gluing (e), dependent canonicity (section 17), is
  blocked: Coquand's Thm. 4.1 (arXiv 1810.09367v1) is stated for a
  syntax with booleans, and no map row defines a term model with a
  boolean type, its eliminator and their stability. Add that as a row
  (a sub-node of (e), over the term model of (e3c1)) before (e) is
  planned.
- 2026-10-29: `scripts/check_standards.py`'s duplicate-name check cuts a
  declaration's name at its first non-ASCII letter, so `ge_ω`, `ge_ω0`
  and `ge_ω_val` in three files were all reported as `ge_` declared
  more than once. The batch renamed them to ASCII (`ge_tube`); the
  script should read Unicode identifiers whole.
- 2026-10-30: `TypeTheory/UaLine` takes about two minutes to compile
  (its `Definition ua_line` alone 93 s with `Time`), because `A`, `B`,
  `w` are a section `Context` and each mention of `line_ty A B w` then
  takes over a minute to elaborate (pitfalls, "Universes"). Bind them
  per declaration, as `TypeTheory/UaCoerce` does; statements unchanged.
- 2026-10-30: `Logic/Tripos` cites Pitts, "Tripos theory in
  retrospect" (Math. Struct. in Comp. Science 12, 2002), Axiom 4.1 for
  the axiom (CA), as UniMath's `Tripos.v` cites it; the paper was not
  read (the author's page did not serve it). Check the axiom's number
  and form against the paper and fix the header and ledger note 59.
- 2026-10-31: `Logic/PartialSetoid` likewise cites Pitts (2002),
  Definition 3.1, for partial equivalence relations only as UniMath's
  `PERs.v` header cites it; check it in the same reading as the line
  above and fix the header and ledger note 83. `Logic/PartialSetoidMorphism`
  cites the same Definition 3.1 for morphisms, and van Oosten,
  "Realizability: an introduction to its categorical side", section
  2.2, both from UniMath's `PERMorphisms.v` header and unread; check
  them and fix its header and ledger note 84.
- 2026-10-31: `scripts/check_standards.py` let the bundled
  `Record LatticePreorder X` (S3-11, fixed in fb9baf2) through: its
  carrier was a parameter, so the packed-carrier check saw no type
  field, and no other record had the same fields. Extend the check to a
  `Record` over a parameter carrier whose fields mix operations on that
  carrier (`X -> X -> X`, `X`) with laws, which belong in an `IsX`
  class; list the deliberate exceptions as `packed_carriers.txt` does.
- 2026-11-01: `scripts/check_standards.py` does not check that each
  `[n]` cited in a ledger file's table has a note `n.` under "Notes:";
  rows [106] and [107] of `docs/sources/ledger/Original-Probability.md`
  landed without notes and were given them a batch later. Add the check
  with a test in `scripts/test_check_standards.py`.
- 2026-11-02: `Statistics/HalmosSavage` cites Halmos and Savage
  (1949), Lemma 7, through Cassese's quotation (arXiv 1401.7895v1,
  p. 1); the paper itself was not read (Project Euclid refused the
  download). Read it and cite it directly.
- 2026-11-02: `Statistics/MLENormal.mle_asymptotic_normal` assumes the
  second information identity `E_θ₀ ℓ''(θ₀) = - I(θ₀)`. Derive it from
  differentiation under the integral twice
  (`Measure/DerivableIntegral`), as `FisherInformation.score_mean`
  does once, and drop the hypothesis.
- 2026-11-06: `integral_reflect` keeps its two sides at strictly ordered
  universe levels, so an odd function's integral over Lebesgue measure
  cannot be shown `0` by reflection (`v = - v` will not typecheck at one
  level), and a direct shift lemma through `integrable_translate` hit an
  inconsistency in the `IsMeasurableMap (fun t => g (y + t))` instance.
  `Fourier/SquareWave` went round it through Riemann integrals on the two
  halves, which needs continuity. Find where the strict constraint enters
  (`integral_dilate`, `epushforward_dilate`), and remove it if it can go.
- 2026-11-06: `pdftoppm` is not installed here, so the Read tool cannot
  render a PDF page, and `pdftotext` and `pdfinfo` are absent too. A page
  renders with `uv run --no-project --with pymupdf python`, from a
  directory outside the repository, saving a PNG through
  `pymupdf.open(path)[n - 1].get_pixmap(dpi=90).save(...)`.
- 2026-11-07: `Tensor/WedgeAssoc`'s header, ledger note 144, map row
  (a2) of section 24 and the hint attribute the absorption argument for
  associativity to Spivak, *Calculus on Manifolds*, chapter 4, which no
  session has read (the book is closed and not in the library). The
  citation sweep marked it source unread on 2026-11-07. Read chapter 4's
  associativity (with its edition and page) and record the verdict in
  `docs/sources/citation-sweep/24-manifolds.md`, or replace the attribution with a
  source that can be read.
- 2026-11-07: `Measure/RiemannBoundedConvergence`'s header and ledger row
  cite Folland, *Real Analysis*, Theorems 2.24 and 2.28 a, with no edition
  or page; the book is closed and not in the library, and the citation
  sweep marked the file source unread on 2026-11-07. Read the two theorems
  (with the edition and pages) and record the verdict in the files'
  sections under `docs/sources/citation-sweep/`, or cite a work that can be read.
  `Probability/DensityHalfLine` cites the same book's Theorem 2.28 the same
  way, also marked source unread (batch 24 of the sweep, 2026-11-07); so does
  `Probability/DensityIntegrable` (batch 28, 2026-11-07). `Measure/LpComplete`
  cites its Theorem 6.6 the same way (audit of 2026-11-07); its statement is
  checked against Axler 7.20 instead, so there Folland may simply be dropped.
  `Measure/IndicatorReal` cites its sections 2.1 and 2.2 for elementary
  facts about indicators, also marked source unread (batch 43 of the sweep,
  2026-11-07); Axler (2020), section 3A, may replace it.
- 2026-11-07: map row Characteristic functions (c4) of section 22 cites
  Billingsley, *Probability and Measure*, section 26, from memory. Read
  it (with the edition and the theorem's number and page), or drop it:
  AHS pp. 30–31 and Gentle's Theorem 1.37 (p. 88) already cover the row.
- 2026-11-07: map rows Monoidal categories (c) and Wild categories (e)
  of section 7, and the headers of `Categories/MonoidalCoherence` and
  `WildMonoidalCoherence`, credit Kelly (and Mac Lane) for the coherence
  laws, relayed from a Coq-HoTT comment; UniMath does not name him. Read Kelly, "On MacLane's conditions
  for coherence of natural associativities, commutativities, etc." (J.
  Algebra 1, 1964) and cite its result and page, or drop the credit.
- 2026-11-07: `Measure/LebesgueDecompositionFinite`'s header cites Rudin,
  *Real and Complex Analysis*, Theorem 6.10, "from memory and not read",
  for keeping `{g ≥ 1}` in the decomposition; the citation sweep (batch 43)
  could not read it. Read the theorem, with edition and page, and fix the
  header, or drop the citation: Axler's proof of 9.36 already covers it.
- 2026-11-08: `Analysis/HoeffdingBound`'s header and ledger note 43 cite
  Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013), Lemma
  2.2, for the statement, and call the proof by the sign of `g''` "the
  textbook one"; the audit of batch 83 could not read the book, which is
  closed. Read the lemma, with edition and page, and fix the header, or drop
  the citation. `Probability/SubGaussian`'s header and ledger note 29 cite the
  same book's section 2.3 and Lemma 2.2 (citation sweep, batch 90), and
  `Probability/Azuma`'s cites it with Williams, *Probability with
  Martingales*, exercise E14.2, also closed and with no edition or page;
  the audit of batch 213 passed over it.
- 2026-11-08: `Topology/FunctionAlgebra`'s header cites Rudin, *Principles of
  Mathematical Analysis*, 7.28 to 7.31, `Topology/Hausdorff`'s Munkres,
  *Topology*, sections 17 and 26 (theorems 26.3, 26.6), `Topology/Interior`'s
  the same book, sections 13, 17 and 18, and `LinearAlgebra/InnerProductNorm`'s
  Kreyszig, *Introductory Functional Analysis with Applications*, section 3.1
  (and `LinearAlgebra/InnerProduct`'s, sections 3.1–3.2, citation sweep, batch
  148), and `Analysis/TaylorPoly`'s Spivak, *Calculus*, the chapter on Taylor
  polynomials, none with an edition or page; the books are closed and not in the library, so the batch 93 audit
  passed over them. Read the results and record edition and page, or cite a
  work that can be read. The section 12 sweep (batch 151) found more, with no edition or
  page: unread alone in `Topology/OrderTopology` (Munkres, section 14),
  `TopAdjunction` (Munkres, section 13; Mac Lane, IV.1; Leinster, *Basic
  Category Theory*, arXiv:1612.09375v2, Example 2.1.5, p. 47, states both
  adjunctions and could be cited instead),
  `LaxMilgram` (Evans, 6.2.1, Theorem 1; Brezis, Corollary 5.8),
  `Probability/Bernstein` and `Weierstrass` (Feller, vol. II, VII.2; Rudin,
  7.26), `Topology/FunctionAlgebra` (Rudin, 7.28-7.31),
  `Probability/ClosureLattice` and `StoneWeierstrass` (Rudin, 7.32; Bourbaki,
  X.4.2), for which Lebl, *Basic Analysis II*, v6.3, 11.7.1 and 11.7.12
  could be cited instead; and beside a readable source, in the Munkres
  sections cited by `Topology/Base`, `Metric`, `MetricLimit`, `RealMetric`,
  `Compact`, `MetricCompact`, `CompactInterval`, `CompleteMetric`,
  `Contraction`, `ContinuousMap`, Bourbaki I.7-I.8 by `FilterLimit`,
  Kreyszig by `InnerNorm`, `Parallelogram`, `NearestPoint`, `NearestExists`,
  `OrthoProjection`, `LinearFunctional`, `Riesz`, Evans 6.2.1 by
  `BilinearForm`, and Rudin 4.9 and 4.15 by `RealContinuous`.
- 2026-11-08: `StatsBook/MeanMse`'s header credited P469 to Joram Soch, where
  the page names Salvador Balkus (citation sweep, batch 97). The other StatsBook
  headers that name Soch may share the fault; check each page's author when its
  file is swept.
- 2026-11-08: `Optimization/GradientDescent`'s header and ledger note 9 cite
  Nesterov, *Lectures on Convex Optimization* (2018), Theorem 2.1.14, as well as
  Garrigos and Gower; the book is closed and not in the library. Read the
  theorem, with edition and page, or drop the citation. The same holds for
  `Optimization/Smooth`'s header and ledger note 8, which cite its
  Lemma 1.2.3 (S14-9, 2026-11-11).
- 2026-11-08: Derman and Sacks, "On Dvoretzky's stochastic approximation theorem", Ann. Math. Statist. 30, 1959, was not read for `MDP/DvoretzkyExtended` and map row (a4b): Project Euclid served only an HTML interstitial. Read it and check the attribution.
- 2026-11-11: map row Sufficiency (b4c) in `docs/concept-map/22-statistics.md`
  states Gentle's exercise on p. 222 of *Theory of Statistics* from its
  candidate line; whether it needs a dominated family was not read, since
  the book is not in the library. Read p. 222 and state the hypotheses.
- 2026-11-13: map row The Gamma function (d3) in
  `docs/concept-map/05-analysis.md` is blocked: `B (p, q) = Γ p Γ q / Γ (p + q)`
  for complex `p, q` has no complex `B` to state it on, and neither proof
  route has its rows. The real proof (`Analysis/BetaGamma`) goes through
  Bohr–Mollerup, which has no complex form. Analytic continuation from the
  reals needs both sides holomorphic in `p` and `q`, the gap (b4b) waits on
  (backlog, 2026-11-12). The classical proof writes `Γ p Γ q` as a double
  integral over `(0, ∞)²`, substitutes `t = s w` and swaps the order; that
  needs `GammaComplex`'s improper integrals read as Lebesgue integrals on
  the half-line, with `Measure/ComplexFubini` for the swap. By the owner's
  decision of 2026-11-19 (`decisions.md`) it stays blocked until (b4b)
  lands; either route is then a row for the owner, if still needed.
- 2026-11-13: map row The Gamma function (c2c) in
  `docs/concept-map/05-analysis.md`, the duplication formula for complex
  `s`, is blocked with (b4b) and (d3): the real proof goes through
  Bohr–Mollerup, which has no complex form, and continuation from the
  reals needs `Γ` holomorphic on `Re s > 0` ((b4a2), landed 2026-11-19). By the owner's
  decision of 2026-11-19 it stays blocked until (b4b) lands.
- 2026-11-12: needless imports outside `MDP/` are untested. Batch 120 (S15-16)
  removed 1111 of the 1129 Quince imports that the 159 `MDP/` files compile
  without. Every file had some, and `Hierarchy/Operations` (142 files),
  `Hierarchy/Orders` (130) and `Reals/Order` (89) were the commonest, so other
  directories likely have as many. The method that kept every statement
  unchanged: a module's Quince imports that its `.glob` never references
  (counting what they re-export) are candidates; walk the files in dependency
  order over a scratch copy of the tree, and keep the candidates whose removal
  leaves `Set Printing All. Print Module` (and `Print` of each transparent
  definition), run from a file that only `Require`s the module, byte for byte
  the same; build each file there before its dependents. The `.glob` check
  alone let 18 removals through that changed which instance a statement used
  (the import-removal pitfall in `instances-missing.md`). About 1 s a compile; the
  whole of `MDP/` took under an hour. A review that finds this elsewhere can
  size its fix by directory. Section 32's files are done too (S32-3, batch
  128): of the 264 removals that compiled, 3 changed a transparent
  definition's body (`BlakersMassey` without `SuspensionFunctor`,
  `TorusHomotopy` without `Monoid`, `PropTruncColimit` without `Types`) and
  stayed. `Print` of `TorusCircles`' definitions under `Set Printing All`
  together exceeded a 2 GB cap; one `Print` per compile fits.
  Section 1's files are done too (S1-13), and section 3's (S3-12): of 101
  removals that compiled, 92 landed; 7 changed a transparent body and 2
  (`Preorders` from `AbstractBasis` and `ScottTopology`) dropped a library
  from what the module loads, so they stayed. Adding `Print Libraries` to
  the compared output catches the second kind: 37 removals changed only
  the order libraries load in, and were kept only after every file that
  depends on them, recompiled in the scratch tree, printed the same. A
  scratch copy that recompiles a module must recompile every module above
  it that a later compile loads, or the load fails with "makes
  inconsistent assumptions over library".
  Section 4's `Combinatorics/` files are done too (S4-22, batch 158), on
  the real tree rather than a scratch copy: each removal built with `dune
  build` of the one file and compared there, and the order-only removals
  then kept after a full build, comparing every dependent with its output
  at HEAD (1029 modules for the Quince imports, 1525 for the kernel ones;
  about 1 s a module; the dune cache restores HEAD's build in a second).
  Of 53 Quince imports, 51 landed; 2 dropped a library. Of 28 kernel
  imports (`Types`, `Spaces.Nat.Core`, `Truncations.Core`) the `.glob`
  never references, 23 landed and 5 were needed (`strip_truncations`,
  instances, a computing `Example`).
- 2026-11-12: the citation sweep of section 5 (batch 130) marked 14 files
  source unread, their books closed and not in the library: Spivak,
  *Calculus on Manifolds*, chapter 2 (theorems 2-2, 2-3, 2-7, 2-8, problem
  2-24 and theorem 3-13) for `Analysis/FrechetDerivative`,
  `DirectionalDerivative`, `VecChainRule`, `Gradient`, `PartialIncrement`,
  `ContinuousPartials`, `SecondDifference`, `SecondPartials`,
  `LineDerivative` and `Taylor2`; Apostol, *Mathematical Analysis*,
  theorems 12.14, 13.1 and 13.10, for `Taylor2` and `SecondOrder`; Folland,
  *Real Analysis*, section 2.1, for `Reals/Parts`; and Spivak, *Calculus*,
  for `Analysis/Taylor` and `TaylorPoly` (the line of 2026-11-08 above).
  None names an edition or page. Batch 158 (section 16) added seven more
  citing Spivak, *Calculus on Manifolds*, chapter 2, for the statements:
  `Tensor/JacobianArray`, `HessianArray`, `IteratedPartials`, `ArrayForm`,
  `HigherDerivative`, `IteratedDirectional` and `Analysis/GradientProduct`. Read them and record the verdicts in
  `docs/sources/citation-sweep/05-analysis.md`, or cite a work that can be
  read: Lebl, *Basic Analysis II*, version 6.3, is in the library and has
  the derivative on `R`ⁿ and the chain rule (Theorem 8.3.7) in section
  8.3; its other results were not looked for.
- 2026-11-12: the citation sweep of section 6 (batch 133) marked eight
  files under `theories/Probability/` source unread, their books closed
  and not in the library: Williams, *Probability with Martingales*, E14.2
  and section 9.7, for `Azuma`, `CondExpIndependent` and
  `MartingaleDifference`; Boucheron, Lugosi and Massart, *Concentration
  Inequalities*, Lemma 2.2 and Theorem 2.8, for `Azuma` and
  `MartingaleDifference`; Folland, *Real Analysis*, Theorem 2.28 and
  sections 1.3, 1.5 and 10.1, for `DensityMeasure`, `DistributionFunction`,
  `ProbabilityMeasure` and `RandomVariable`; and Chung, *A Course in
  Probability Theory*, Theorem 5.1.2, for `StrongLawBounds`. None names an
  edition. Read them and record the verdicts in
  `docs/sources/citation-sweep/06-probability.md`, or cite a work that can
  be read: Durrett, *Probability: Theory and Examples*, 5th edition
  (version of January 11, 2019), the author's free PDF, covers the
  martingale, independence and strong-law material.
- 2026-11-12: the citation sweep of section 6 (batch 136) marked nine
  more files source unread: Folland, *Real Analysis*, Propositions 2.7,
  2.11 (and the remarks after it) and 2.16, Theorem 1.9, Corollary 2.2,
  Exercise 2.14, Theorems 6.2 and 6.7, sections 1.2, 1.3, 2.1 and 2.2, for
  `Measure/AELimit`, `AlmostEverywhere`, `Borel`, `ExtendedToReal`,
  `Holder`, `IntegralAE`, `Pushforward` and `WithDensity`; and Boucheron,
  Lugosi and Massart, *Concentration Inequalities*, Lemma 2.2, for
  `Analysis/HoeffdingBound`. None names an edition. `Measure/LpComplete`,
  `LpTelescope` and `LinfComplete` also cite Folland's Theorems 6.6 and
  6.8, but their verdicts rest on FormalML and Axler. Read them and record
  the verdicts in `docs/sources/citation-sweep/06-probability.md`, or cite
  a work that can be read: Axler, *Measure, Integration & Real Analysis*
  (2020), is in the library.
- 2026-11-12: the citation sweep of section 7 (batch 139) checked three
  files' statements against upstream code but could not read the works
  they credit: Jacobs, *Categorical Logic and Type Theory* (1999),
  Definition 1.1.3, p. 27, for the strict form of a cleaving in
  `Categories/Fibration`; Janelidze and Vitale, "The snail lemma in a
  pointed regular category", credited for the snail lemma in
  `Categories/WildDiagramLemmas` through Coq-HoTT's comment; and Mac Lane,
  *Homology*, credited for the 3×3 lemmas in `Categories/WildThreeByThree`
  through Coq-HoTT's comment. Read them and confirm each credit and
  locator, in `docs/sources/citation-sweep/07-category-theory.md`.
- 2026-11-12: the citation sweep of section 10 (batch 145) marked
  `Algebra/InversePairs` and `Algebra/WilsonField` source unread: both
  credit Gauss's pairing proof of Wilson's theorem to *Disquisitiones
  Arithmeticae*, art. 77, and no copy is in the library. The Latin first
  edition (1801) is in the public domain. Read the article and record the
  verdicts in `docs/sources/citation-sweep/10-number-theory.md`. The same
  section's headers credit Euler (1763), Fermat (1640), Lagrange (1771),
  Ivory (1806) and Thue without a locator; those were not checked.
- 2026-11-12: the citation sweep of section 13 (batch 153) marked 56
  files under `theories/Measure/` source unread, and two of section 6's
  (`ChangeOfVariables`, `HolderLinf`): they cite only Folland, *Real
  Analysis* (chapters 0–2 and 6, section 10.1; Theorems 1.8, 1.11, 2.10,
  2.14, 2.24, 2.28, 2.36, 2.37, 6.8, Propositions 1.10, 2.1, 2.3, 2.6,
  2.7, 2.13–2.16, 2.21, 2.22, 2.34, Lemma 2.18), and six of them Royden,
  *Real Analysis*, chapters 1 and 2; neither names an edition, and no copy
  is in the library. The files are listed with their locators in
  `docs/sources/citation-sweep/13-measure-theory.md`. Read Folland and
  record the verdicts there, or cite a work that can be read: Axler,
  *Measure, Integration & Real Analysis* (2020), in the library, covers
  the same ground: outer measure and measures (chapter 2), the integral
  with monotone and dominated convergence (3.11, 3.31), and products with
  Tonelli's and Fubini's theorems (section 5B).
- 2026-11-12: `Analysis/RobbinsSiegmundPath` and `Probability/RobbinsSiegmund`
  cite H. Robbins and D. Siegmund, "A convergence theorem for non negative
  almost supermartingales and some applications", in *Optimizing Methods in
  Statistics* (ed. J. S. Rustagi, Academic Press, 1971; these details from
  memory, unchecked), which is not in the library; the citation sweep (batch 156) recorded "source unread". Read the
  theorem, with its page, and record the verdicts in
  `docs/sources/citation-sweep/14-optimisation.md`, or cite a work that can be
  read.
- 2026-11-12: the citation sweep of section 15 (batch 157) marked 15
  files source unread, their books closed and not in the library:
  Benveniste, Métivier and Priouret, *Adaptive Algorithms and Stochastic
  Approximations* (Springer, 1990), the theorem 17, p. 239, that
  Tsitsiklis and Van Roy (1997) cite, for `MDP/ChainPoissonBounds`,
  `ChainPoisson`, `ChainPoissonFinite`, `LinearTDPoisson`,
  `LinearTDChainStep`, `LinearTDChainBound`, `LinearTDChainSets` and
  `LinearTDChainShift`; Williams, *Probability with Martingales* (1991),
  sections 9.5 and 9.7, for `MDP/LinearTDNoise`, `LinearTDChainNoise`,
  `ChainCondExp` and `Measure/CondExpPosL2`; Ash, *Probability and Measure
  Theory*, Theorem 6.2.1, for `Probability/SquareMartingale`; Knopp,
  *Theory and Application of Infinite Series*, section 43, for
  `Analysis/AbelSummation`; Folland, *Real Analysis*, Propositions 1.4
  and 2.4, for `Measure/SequenceSigma`. `MDP/LinearTDConverge` also cites
  Robbins and Siegmund (1971) for its method (the line above). Read them
  and record the verdicts in `docs/sources/citation-sweep/15-mdp.md`, or
  cite a work that can be read: Durrett, *Probability: Theory and
  Examples*, 5th edition, the author's free PDF, covers the martingale
  material.
- 2026-11-12: Jaakkola, Jordan and Singh, Neural Computation 6(6),
  1185-1201, 1994: the sweep of section 15 (batch 157) read the authors'
  PostScript copy (18 pages, no journal pagination) and cites its pages
  as "p. N of the authors' copy"; the journal PDF is not open and MIT
  DSpace's AI Memo 1441 answered HTTP 429. The journal pages that batches
  99 and 100 wrote (pp. 1190, 1194, 1198-1199) were not checked against
  the journal. Read the journal version and make the two agree.
- 2026-11-12: Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning:
  Theory and Algorithms*: the book's site now serves a newer draft that
  adds Brantley as an author, beside the draft of January 31, 2022.
  `MDP/StochasticPolicy` and `PolicyGradient` now cite the 2022 draft;
  other section 15 headers (`MDP/BellmanResidual`, `PerformanceDifference`,
  `SampleComplexity` and others) cite the book with four authors and no
  version. Pin one draft in each.
- 2026-11-12: tool: no PostScript renderer on the machine (`gs` and
  `ps2pdf` absent); a work served only as PostScript had to be converted
  with a ghostscript unpacked into a scratch directory. Add ghostscript
  to the machine's setup notes, or record the workaround.
- 2026-11-12: `Complexity/Cost` and `Amortised` cite Danielsson,
  "Lightweight semiformal time complexity analysis for purely functional
  data structures" (POPL 2008, author's version), section 3, p. 2, and
  section 9.3, p. 8, as ledger notes 94 and 95 of `Original-Analysis.md`
  took them from `docs/hints/18-complexity.md`; the citation sweep (batch
  164) could not read the paper, since the author's server
  (`www.cse.chalmers.se/~nad/publications/`) did not answer. Read the two
  sections (the paper is also a chapter of Danielsson's PhD thesis) and
  record the verdicts in `docs/sources/citation-sweep/18-complexity.md`.
- 2026-11-16: `Probability/DensityMeasure` (and the section 6 map row
  "Expectation as a Lebesgue integral (b)") cite Folland, *Real
  Analysis*, "sections 2.4 (Theorem 2.28) and 10.1"; the audit at
  `65fdbe00` could not read the book (no copy in the library). Course
  notes cite Theorem 2.28 as the Riemann-Lebesgue comparison, which may
  sit in section 2.3, not 2.4. Read the book (2nd ed., Wiley 1999), check
  the section numbers, and record the verdict in the audit log and in
  `docs/sources/citation-sweep/06-probability.md`.
- 2026-11-17: Computational complexity's Cook–Levin row (section 18) is
  blocked: it needs a Turing machine model and a compiler from functions
  to L-terms, which no row of the map defines, and the section's
  citation-sweep candidates list neither. Unblocking it means adding
  those prerequisites as rows (a several-batch program: Gäher and Kunze's
  Figure 1 runs through a heap machine, multi-tape and one-tape Turing
  machines and covering cards); until then selection passes over it.
- 2026-11-17: `cring_paths` (`Hierarchy/CRingTactic`) fails over `poly K`
  on a goal with a single atom, such as `f = f * 1 + 0`, with "The term
  "1" has type "?a = ?a" while it is expected to have type
  "IsCommutativeRing (Core.Trunc.Trunc 0 (GraphQuotient ...))""; with two
  atoms, or over `K`, it succeeds (pitfalls, ring-paths). Found by thread 2
  in `Algebra/PartialFractions`, which works around it; the tactic is
  thread 1's.
- 2026-11-18: opacity of the operations of `Reals/Dedekind` (step (11))
  did not remove the out-of-memory elaboration it was meant to remove.
  `Analysis/PowLimit`'s step `refine (transport (fun w => Un_cv _ w) _
  (CV_scal (/ h) _ 0 Un_cv_inv_INR))`, before its fix of step (3), runs
  out of 4 GB in about 22 s on the cuts, with `R0` ... `Ropp` opaque, and
  also with `Rinv` made opaque in a scratch trial. The trace
  (`Set Debug "unification"`) stops at `Un_cv (fun n => / ?r * (fun n0 =>
  / INR n0.+1) n) ?y` against `Un_cv (fun n => / h / INR n.+1) 0`; what
  it unfolds after that was not found. Such steps still get their
  unknowns by hand.
- 2026-11-17: `Combinatorics/SparseCipher`'s `cipher_mul_digits` builds, inside its
  proof, the digit family that `Combinatorics/CipherCross` defines as `cipher_cross`, and
  repeats the induction of `cipher_mul_cross`. It could follow from `cipher_mul_cross`,
  `cipher_cross_lt` and `cipher_cross_diag`, but `CipherCross` imports `CipherMask`
  (for `vec_one` and `digit_cross_lt`), which uses `cipher_mul_digits`; moving it means
  reordering those imports.
- 2026-11-19: Complexity's Cook-Levin row (section 18) is blocked: it
  needs a Turing machine model and a compiler from functions to L-terms,
  which no map row defines (rows (b3) of "A reasonable machine model"
  ask for the same machine model). Add those as rows before the
  Cook-Levin row is planned.
- 2026-11-20: unused imports (the class of S22-9) have no check. The
  S22-9 fix swept every importer of `Reals/MinMax` (a scratch compile
  without it, for each of the 21 whose code names no `MinMax` constant;
  `R_meet` and `R_join` are its only `Meet R`/`Join R` instances and no
  file re-exports it), but other modules' importers were not swept. A
  script that drops each import in turn from a scratch copy and compiles
  it would find the rest; it costs one compile per import line entry.
  S14-14's fix (2026-11-20) dropped 17 more, in section 14. A cheap
  first target: 573 of the 956 files importing `Reals/Order` name none
  of its four declarations (`Rlt_neq`, `Rlt_neq_neg`, `Rle_of_eq`,
  `R_decpaths`), and it declares no instance, notation or hint.
  Section 16's files are tested (S16-12 to S16-17). A test that also
  meets the owner's rule for instances: `Print` every declaration of the
  file under `Set Printing All` from a scratch file that `Require`s it
  and imports nothing, so each constant prints with its module, and grep
  for the candidate module's name; it cannot see a notation, so a module
  of notations (`Hierarchy/Notations`) or a re-exporting one
  (`ListTheory`, `FinSets`, `FiniteTypes`) stays out of such a list.
