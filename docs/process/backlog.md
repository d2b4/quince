# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns. Pitfalls met while proving are in
[pitfalls.md](pitfalls.md), not here.

- 2026-11-18: `Analysis/Sequences.nat_add_1` and
  `Algebra/CauchyTuples.nat_add_one_r` state the same `n + 1 = S n`
  (`Core.nat_add n 1 = n.+1`), found while fixing S9-15; for the next
  review of section 5 or 9 to record as a duplicate.
- 2026-11-18: counts of the split of `Reals/Dedekind` (step (18) of the
  gap "The Dedekind cuts as the reals"), for the owner. Command:
  `make verify` (or `OPAM_SWITCH=$PWD python3 scripts/check_assumptions.py`
  after a build), whose summary counts the audited theorems (`Theorem`
  only) resting on each axiom group: `lem` is `ExcludedMiddle` or `LEM`,
  `univalence` is `Univalence` and its axioms. Of 4,425 audited
  theorems, before the split (at `dfb6fa59`) 2,655 took excluded middle
  and 2,821 univalence; after it, 2,577 and 2,821. So the split freed
  78 theorems, about 3%, as the review of 2026-11-18 estimated (93–98%
  keep it): a theorem in a `Section Classical` of steps (1)–(10) keeps
  excluded middle when its proof reaches any classical instance
  (`linarith`, `Rle` lemmas through the ordered field, `Rinv`,
  `Rabs`/`Rmax`/`Rmin` by trichotomy), and the per-theorem binders of
  `Fourier/` keep it where used (the check of item 3 of the split
  request, step (19), found every one of them using it). The
  constructive route's counts, by the kind of conclusion and by the
  definitions statements name, are in
  `docs/plans/reals-constructive-route.md` (step (20)), with the
  command `python3 scripts/lem_conclusions.py`; record both after each
  piece of that plan lands.
- 2026-11-18: for the owner, from the counts of the constructive
  route's plan (`docs/plans/reals-constructive-route.md`): 2,378 of the
  2,575 theorems that use excluded middle use it in their statement,
  through classical definitions (1,059 distinct ones named directly),
  so a constructive proof frees none of them, and stable goals free at
  most 197. A theorem is freed only when every definition it names is,
  so each piece of the plan frees definitions first and few theorems
  directly (at most 94 for `Rabs` and `Rinv` together). Not a stop: the
  plan goes ahead by the owner's order; this line records what the
  counts predict.
- 2026-11-19: counts after piece 1's first part (the instance path;
  `docs/plans/reals-constructive-route.md`, "Piece 1, first part").
  Commands: `make verify`, `python3 scripts/lem_conclusions.py` and
  `--heads`. Theorems taking excluded middle 2,577 → 2,537, using it
  2,575 → 2,537 (`audit/lem-exceptions.txt` now empty); univalence
  2,821. Statement uses it 2,327, proof only 210; stable conclusions
  925. Heads: `R_inv` 407, `Rabs` 406, `measurable_R` 394. After the
  second part (the cancellation lemmas, same commands): 2,536 take and
  use it; statement 2,327, proof only 209; stable conclusions 924;
  univalence 2,821; heads unchanged. Piece 1 is done; the five lemmas
  of `Reals/` left (`Rsqr_pos`, `Rle_0_sqr`, `Rmult_sqr_nonneg`,
  `Rle_of_lt_plus`, `Rle_of_le_plus`) wait for piece 0.
- 2026-11-19: for the owner, the route waits for piece 0
  (`docs/plans/reals-constructive-route.md`, "Piece 3, the
  measurement"). Piece 1 is done; piece 2 (`Rabs`, `Rmax`, `Rmin`)
  needs the stable `Rle`; piece 3 (division by a positive element)
  frees at most 7 of the 407 statements that apply `R_inv`
  (`python3 scripts/lem_conclusions.py --divisors`), since the others
  also name `Rabs`, `exp` or a measure; piece 4 under today's `Rle` is
  bounded by 9 theorems. Question: answer the three questions of the
  stable-`Rle` trial (the line above), or say which piece to take
  without it. Until then a session takes the next item of
  `selecting-sources.md` after this gap.
- 2026-11-19: for the owner, the stable `Rle` trial (piece 0 of
  `docs/plans/reals-constructive-route.md`, its section "Piece 0: the
  trial"). `Rle := cut_le` broke 95 of the 1,433 files over
  `Reals/Dedekind`: `Reals/Derived` (seven proofs), 90 that a scripted
  rewrite fixed (157 lines), and 4 that it did not. It needs decisions, so `Rle` stays as it is, by the addendum.
  Asked: (a) at a stable `≤` the strictly ordered ring needs Markov's
  principle, so it takes excluded middle and the constructive layer
  carries an ordered ring and a pseudo-order: accept? (b) `RealsModel`
  (`Hierarchy/CompleteField`) fixes "`<` or `=`": give the record an
  order field, or drop `Reals/Model`? (c) `≤` as a record around
  `cut_le`, as `Rlt` is (avoids the naming, `induction` and `cbn`
  breaks; needs universe work in the transports), or as `cut_le`
  itself? With answers, the change is one batch of about 95 files plus
  the two unification failures (`CourantFischer`, `ActionDerivative`).
  Until then piece 2 (`Rabs`) waits; pieces 1, 3 and 4 do not need it.
  Counts after the trial (scratch build): excluded middle 2,577 → 2,580
  taken, 2,575 → 2,578 used (four StatsBook theorems now split a `≤` by
  excluded middle), univalence 2,821 → 2,820.
- 2026-11-06: decision for the owner on the import rule. `imports-and-layers.md`
  says each import names a module the file uses, and also that a file that still
  compiles without an import does not need it; these disagree for a module a file
  uses but also loads through another import. In section 10, 87 of 459 Quince
  imports can be removed by the second test, all 87 together in each file, and only
  one of them (S10-13, since fixed) changed any file's closure, so the other 86 save
  no rebuild and leave those files relying on other files' imports. The section 10
  review did not record them as defects. Decide which test holds. S11-18 took the
  second test for section 11, as its entry and `reviewing.md` say: 180 imports dropped
  from 53 of its 55 files (155 of them Quince's). No file further up needed an added
  import, but only 55 of the library's 2846 files load fewer modules, the sum of all
  files' closures going from 280226 to 280119. Other sections wait on this decision.
- 2026-10-22: the rocq MCP server's `rocq_start` by theorem fails for a
  theorem inside a `Section` whose `Context` it uses ("The reference X
  was not found"), and by position returned no goals in
  `Algebra/PGroup` and timed out (120 s) in
  `Combinatorics/ClassCount`, both of which build in seconds; that
  batch fell back to `dune build` and its error messages. Find whether
  the server replays the section context, and note the workaround in
  AGENTS.md.
- 2026-10-23: owner decision of 2026-10-23, the kernel line (relayed
  by another session): the kernel is the closed core of Coq-HoTT and
  what the core does not use is re-proved. Scheduled 2026-10-23 as
  section 32 of the map, with the rule, method and counts in
  `docs/standards/kernel.md` ("The closed core") and the list in
  `scripts/kernel_outside_core.txt`; it supersedes, for the modules
  that list names, part (3) of the 2026-10-22 decision below ("the
  rest of the line stays"). Its two questions for the owner, on
  the private-inductive seeds and on `Utf8`, were answered by the
  owner's decision of 2026-10-23 on the seeds (`HIT/Interval` leaves
  the seeds, the other four stay, `Utf8` is exempt), which landed on
  2026-10-23 as S0-2 (`kernel.md`, "The closed core").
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
- 2026-11-06: a plain `dune build -j3 --display short` ran `rocq
  audit/Assumptions.out`, though `audit/dune` says a plain build skips the
  audit. Stopped by `timeout`, it starts again from its first part, so two
  bounded runs of 570 s and 280 s made no progress on it; `scripts/verify.py`
  then finished in 442 s. Not yet found why the rule runs.
  `dune build -j3 @@theories/default` builds only the library, skipping the
  audit: on 2026-11-06 it rebuilt all of `theories/` in five runs of up to
  590 s under the 6 GB cap, where the plain build and `-j8` were killed.
  Again 2026-11-07, after header edits in eight files: `verify.py` timed out
  twice in the audit; `dune build -j8 audit/Assumptions.out` alone took
  7 min 27 s, then `verify.py` passed in 12 s; after a header edit in one
  file, 8 min 24 s; after header edits in four, 9 min 48 s, within 12 s of
  a 590 s bound; after header edits in eight files (batch 51), `make` timed
  out at 500 s in the audit, then `@@theories/default` took 2 min 39 s and
  the audit alone 8 min 21 s. A comment edit reruns the whole audit.
  Again 2026-11-14, after one new leaf file (`Measure/IteratedVecOrder`):
  `verify.py` timed out twice and `dune build -j8 audit/Assumptions.out`
  alone twice at 580 s, each shard taking about 100 s (shards 6 and 7
  timed alone, the new theorems 2 s), with the machine mostly idle;
  `timeout 1800 dune build -j1 audit/Assumptions.out` in the background
  took 11 min 38 s and exited 0, then `verify.py` passed in 16 s.
  Again 2026-11-14, after `Analysis/LineDerivative` gained an import and a
  lemma: `verify.py` timed out twice and `dune build -j8` once at 540 s, each
  time in the audit only; the twelve shards timed alone, one after another,
  took 9, 27, 36, 115, 53, 10, 100, 81, 32, 67, 16 and 70 s, 616 s in all,
  so no shard hangs and the sum alone passes the bound. The
  background `-j1` build of the audit, then `verify.py`, as above. The
  audit no longer fits `verify.py`'s 570 s bound: split the action or
  run only the shards whose modules changed.
  On 2026-11-15, after one new leaf file each in `TypeTheory/`,
  `verify.py` passed in 522, 537 and 560 s: within 10 s of that bound.
  On 2026-11-16, after one new leaf file each in `TypeTheory/`,
  `verify.py` passed in 531 and 547 s.
- 2026-10-23: section 32's row "Excluded middle" is blocked. Coq-HoTT's
  `ExcludedMiddle` declares `Monomorphic Axiom ExcludedMiddle : Type0`
  and `Axiom LEM`; re-proving the module in a Quince file declares an
  `Axiom` outside `AXIOM_FILES` (scripts/check_standards.py) and moves
  two names of audit/allowed-axioms.txt, and 874 files import the
  kernel's module (347 on 2026-10-23; recounted by the section 32
  reviews of 2026-11-12 and 2026-11-15). Either the owner allows that file (and the
  audit names), or the row becomes a class with a `LEM` field and no
  axiom, which changes the interface; until then the selection rule
  passes over it.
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
- 2026-10-23: section 32's Suspensions (b4b2) is blocked by the layer
  table: `Hierarchy/BAutClassifying` (`FiberSeq`, `classify_fiberseq`)
  and `Algebra/AbSESPullbackComplex`, `AbSESSixTermExt`,
  `AbSESPullbackExact`, `AbSESPullbackFiberSeq` (`IsComplex`, `cxfib`,
  `IsExact`, `purely`, `FiberSeq`) still import the kernel's
  `Homotopy/ExactSequence` and `Modalities/Identity`, and neither
  `Hierarchy/` nor `Algebra/` may import `SyntheticHomotopy/`, where
  Quince's re-proofs live. A fix moves the loop-free part
  (`IdentityModality`, `IsComplex`, `cxfib`, `pfib_cxfib`, `IsExact`
  and its equivalence lemmas, `FiberSeq`, `classify_fiberseq`) into
  `Hierarchy/` beside `PointedFiber` and `ObjectClassifier`, leaving
  the loop and truncation lemmas in `SyntheticHomotopy/`; it needs a
  plan of its own (or an owner decision on the layer table).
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
  does once, and drop the hypothesis. `MLENormal` and `ScoreNormal`
  also cite Balakrishnan's 36-705 Lecture 19 through hint 22 without
  re-reading it; read the notes and cite the page.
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
  adjunctions and could be cited instead), `RealContinuousMult` (Rudin, 4.9),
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
- 2026-11-11: the candidates' sort (batch 106) proposed five rows that open
  new topics; they are listed under "Proposed rows, for the owner" in
  `docs/sources/citation-sweep.md` and wait for the owner's approval
  before they enter the map.
- 2026-11-11: map row Sufficiency (b4c) in `docs/concept-map/22-statistics.md`
  states Gentle's exercise on p. 222 of *Theory of Statistics* from its
  candidate line; whether it needs a dominated family was not read, since
  the book is not in the library. Read p. 222 and state the hypotheses.
- 2026-11-12: map row The Gamma function (b4b) in
  `docs/concept-map/05-analysis.md` is blocked: a meromorphic continuation
  needs `Γ` holomorphic on `Re s > 0`, and no map row holds that.
  `Analysis/GammaComplex`'s `gamma_C` is only defined and has its functional
  equation. Two routes: the addition law `Cexp (z + w) = Cexp z Cexp w`
  (present since batch 181, `Complex/CExpAdd.Cexp_add`) to write
  `tˢ = Cexp (s ln t)`, then `|eʷ - 1 - w| ≤ |w|² e^|w|` under the integral; or `Complex/CauchyRiemann`'s converse, with partial
  derivatives of the two parts by differentiation under an improper
  integral (`Analysis/ParamDerivative` covers proper integrals only).
  Either is a row of its own, for the owner, before (b4b).
- 2026-11-13: map row The Gamma function (d3) in
  `docs/concept-map/05-analysis.md` is blocked: `B (p, q) = Γ p Γ q / Γ (p + q)`
  for complex `p, q` has no complex `B` to state it on, and neither proof
  route has its rows. The real proof (`Analysis/BetaGamma`) goes through
  Bohr–Mollerup, which has no complex form. Analytic continuation from the
  reals needs both sides holomorphic in `p` and `q`, the gap (b4b) waits on
  (backlog, 2026-11-12). The classical proof writes `Γ p Γ q` as a double
  integral over `(0, ∞)²`, substitutes `t = s w` and swaps the order; that
  needs `GammaComplex`'s improper integrals read as Lebesgue integrals on
  the half-line, with `Measure/ComplexFubini` for the swap. Either is a row
  of its own, for the owner, before (d3).
- 2026-11-13: map row The Gamma function (c2c) in
  `docs/concept-map/05-analysis.md`, the duplication formula for complex
  `s`, is blocked with (b4b) and (d3): the real proof goes through
  Bohr–Mollerup, which has no complex form, and continuation from the
  reals needs `Γ` holomorphic on `Re s > 0`, which no row holds.
- 2026-11-13: the first seven absent rows of
  `docs/concept-map/06-probability.md`, Probability axioms and elementary
  theorems (b), Expectation and variance identities (b), Moments of a
  random variable (b), Correlation (b), Covariance (b), Model evidence (b)
  and (b2), are blocked: each states a StatProofBook page for events of a
  probability space or for random variables, which `Probability/` and
  `Measure/` hold (`ProbabilityMeasure`'s `ProbabilitySpace`,
  `Probability/Expectation`). A formal proof of a StatProofBook page is a
  share-alike adaptation that stays in `theories/StatsBook/`
  (`docs/standards/licensing.md`), and `StatsBook/` may not import
  `Probability/` or `Measure/` (`docs/standards/imports-and-layers.md`).
  For the owner: let `StatsBook/` import `Measure/` and `Probability/`
  (neither imports `StatsBook/`, so no cycle), or take these statements
  from a permissive source (Mathlib, statements only, which licensing.md
  allows as original MIT) and prove them in `Probability/`. Batch 192
  took Logistic regression (b), the first row after them that needs only
  real arithmetic. The mean as minimiser (b) (StatProofBook P469, the
  expectation of a random variable) is blocked by the same rule (batch
  193), and so is Goodness of fit and maximum log-likelihood (b)
  (P443, P14, P444, P63): its regression model is
  `Statistics/LinearRegression` over `LinearAlgebra/`, which `StatsBook/`
  may not import either; so is F-statistic and R² (b2), added by batch
  194.
- 2026-11-12: `scripts/verify.py` took 526 s of its 570 s bound in batch
  118, after header-only edits to 17 `theories/Numbers/` files (batch
  117's run, after new Analysis files, took about 490 s). Most of it is
  the rebuild of everything above `Numbers/`; a run that touches a file
  low in the tree will soon time out once and need the documented
  second run. Measure where the time goes, or raise the bound inside
  the Bash tool's ten minutes.
  Again 2026-11-15: a run adding only one new leaf file
  (`TypeTheory/CwFGlueUnit.v`) timed out at 570 s; the second run
  passed in 13 s. Runs that day took 458-544 s with no low-tree edit.
  Again 2026-11-15 (fix of S15-17): edits to four leaf-level `MDP/` and
  `Analysis/` files; the first run timed out at 570 s and the second
  still took 556 s, so the second run is not always a quick finish; a
  review run with no `.v` edit took 13 s.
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
  (pitfall of this date in `instances-missing.md`). About 1 s a compile; the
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
- 2026-11-12: `python3 scripts/verify.py` took about 500 s twice in batches
  122-123, after each file it builds had already been built one at a time
  with `dune build theories/Numbers/<File>.vo`; the only other edits were to
  `Numbers/ConstructiveReals` and `Numbers/BookOrderedField`, which few files
  load. porting-workflow.md says about 7 s on a built tree. The cause was not
  looked for: check whether verify's `dune build -j8` rebuilds what the
  per-file builds made, or whether other compiles on the machine slow it.
  Batch 124 measured part of it: after comment-only header edits to 41 files
  low in the tree (`OrderTheory/`, `Hierarchy/CompleteLattice`), `dune build
  -j3` timed out at 570 s twice; the third run printed only the twelve `rocq
  audit/Assumptions.out` actions and exited 0, and `scripts/verify.py` then
  took 12.5 s. So a plain `dune build` does run the assumption audit, which
  `audit/dune`'s comment says it skips, and the audit reruns, all twelve
  shards in sequence, after any change to `theories/`; a run that times out
  during it loses the audit's work. Check why the empty `default` alias in
  `audit/dune` does not keep it out, and time the audit alone. In batch
  125 verify took 525 s when the only file to build was one new leaf,
  `Numbers/ApproxIVTUnit` (built beforehand in seconds), so the audit
  alone takes about 500 s of the 570 s bound.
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
- 2026-11-17: `Logic/RobinsonQPrime` and `QPrimeH10` cite Kirst and Hermes's ITP 2021
  paper (LIPIcs 193, section 4); the journal version (J. Autom. Reason.
  67:13, 2023), whose numbering the concept map's rows (e4a2a) and (e4a2b)
  use (Facts 20, 25, Theorem 34, pp. 11-13), was not read: both its
  publisher and the Saarland repository refused the download behind a bot
  check. Read it, check those numbers and pages, and cite it in the header.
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
