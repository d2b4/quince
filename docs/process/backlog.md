# Backlog

Open work, dated when added. Remove a line when it lands; do not
maintain status columns. Pitfalls met while proving are in
[pitfalls.md](pitfalls.md), not here.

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
- 2026-10-22: owner decision of 2026-10-22, synthetic homotopy theory
  (relayed by another session). Scheduled 2026-10-22: part (a), known
  defect S0-1, landed 2026-10-22; parts (b) and (d) are the rows
  of section 31 (`docs/concept-map/31-synthetic-homotopy.md`), and
  `selecting-sources.md` takes them after the 21 owner-decision rows of
  2026-10-22. Decision: (1) the algebraic top of Coq-HoTT's
  `Homotopy` moves from kernel to re-prove: `HomotopyGroup`,
  `ClassifyingSpace` (with `ClassifyingSpace/Core`, `Maps`), `EMSpace`,
  `Hopf`, `PiSpheres`, `WhiteheadsPrinciple`, `Bouquet`, as a new node
  "homotopy groups on Quince's groups"; (2) synthetic homotopy rows
  built on the kernel, from agda-unimath and the HoTT Book; (3) the rest
  of the line stays: `Basics`, `Types`, `Truncations`, `HIT`,
  `Modalities`, `Colimits`, `Universes`, `Spaces`, and `Homotopy`'s
  `Suspension`, `Join`, `IdentitySystems`, `NullHomotopy`,
  `ExactSequence` and the other modules not named. Plan, checked against
  Coq-HoTT `fd312335` and Quince on 2026-10-22: (a) The line. Split
  `Homotopy` in the table of `docs/standards/kernel.md` and make
  `KERNEL_MODULES` in `scripts/check_standards.py` refuse the moved
  modules (it accepts all of `Homotopy` now), with a test. No Quince
  file imports a moved module; Quince's `Homotopy` imports are
  `ExactSequence`, `IdentitySystems` and `Suspension`, in
  `Algebra/AbSES*`, `AbGroupPath` and
  `Categories/FundamentalPregroupoid`. Outside `Homotopy` the only
  kernel module loading a moved one is `Spaces/Torus/TorusHomotopy`
  (`HomotopyGroup`, `PiSpheres`), an internal load as `Pointed` loading
  `WildCat` is; `Pointed/pSusp` loads `Suspension` and `BlakersMassey`,
  `Universes/BAut` loads `ExactSequence`, both kept. (b) Order, by their
  `Require`s: `HomotopyGroup` (408 non-blank lines, needs `AbGroups`)
  first; then `ClassifyingSpace/Core` (678) and `Maps` (217);
  `WhiteheadsPrinciple` (109) and `PiSpheres` (118, needs
  `Groups/ShortExactSequence`, `AbGroups/Z`); then `EMSpace` (425) and
  `Hopf` (181), which name `ClassifyingSpace`/`EMSpace`, and `Bouquet`
  (76, `FreeGroup`), about 2,200 lines, so the node splits into about
  three sub-nodes. (c) Carriers: `π_n` for `n ≥ 1` lands on
  `Hierarchy/AlgebraStructures`' `Group` and for `n ≥ 2` on its
  `AbGroup`, with `π_0` a pointed set; the classifying space meets
  section 9's higher groups (`Algebra/OoGroup`, `BAut` there), whose
  agreement with `B G` for a set-level `G` is the node's coherence
  check. (d) First rows, each needing only the kernel unless named: the
  Eckmann–Hilton argument and double loop spaces (agda-unimath
  `eckmann-hilton-argument`, `double-loop-spaces`; HoTT Book, first
  edition, Theorem 2.1.6; narrowed on 2026-10-23 by S31-2 to its
  3-loops, the argument being the kernel's); descent for the circle and its universal
  cover (`descent-circle`, `universal-cover-circle`; Book §8.1); descent
  and the flattening lemma for pushouts and sequential colimits
  (`descent-pushouts`, `flattening-lemma-pushouts`,
  `descent-sequential-colimits`; Book §6.12); cofibers and coequalizers
  (`cofibers-of-maps`, `coequalizers`); acyclic maps and types, with
  Hatcher's acyclic type (`acyclic-types`, `hatchers-acyclic-type`),
  after the homotopy-groups node; prespectra and spectra (`prespectra`,
  `spectra`), after the homotopy-groups node. agda-unimath's gate is
  passed (`docs/sources/ledger/agda-unimath.md`); the Book rows are
  original.
- 2026-10-22: `Combinatorics/Forests` defines `IsAcyclic` as every
  edge a bridge, Mathlib's `isAcyclic_iff_forall_isBridge` form. Prove
  it equivalent to having no cycle, as Mathlib defines it, over the
  list walks of `Combinatorics/GraphWalks` (since 2026-10-22; a cycle
  is a closed trail of `GraphTrails` with no repeated vertex but its
  ends).
- 2026-10-22: Coq-HoTT's `WildCat/SetoidRewrite` (rewriting with
  2-cells through `Proper` instances) needs `CMorphisms` and
  `CRelationClasses`, which are not on the Stdlib allow-list of
  `docs/standards/imports-and-layers.md`; port it once the owner adds
  `CMorphisms` there, or rewrite it on the kernel's own classes.
- 2026-10-22: `Algebra/AbSESPullbackFiber` leaves out Coq-HoTT
  `AbSES.Pullback`'s four instances (`is0functor_abses'10` to
  `is1functor_abses10`) making sequences a functor of `B` on
  `AbGroup^op`, and `Algebra/AbSESPushoutLaws` leaves out
  `AbSES.Pushout`'s four (`is0functor_abses'01` to
  `is1functor_abses01`) making them a functor of `A`: Quince had no
  wild category of abelian groups and their homomorphisms. Since
  2026-10-22 `Algebra/AlgebraPrecategory`'s `abgroup_precategory` is
  the precategory of abelian groups; the wild category is it through
  `Categories/WildPreCategory`, and the instances can land on it.
  `AbSESPullbackLaws` and `AbSESPushoutLaws` have the laws they
  package.
  The same holds for `AbSES.BaerSum`'s bifunctor instances
  (`is0bifunctor_abses'` to `is1bifunctor_abses`, left out of
  `Algebra/AbSESBaerSum` and `AbSESBaerAssoc`) and `AbSES.Ext`'s
  (`is0bifunctor_ext` to `is1bifunctor_abext`; `Algebra/AbExt` has
  their laws as `ab_ext_pushout_id` to `ab_ext_pushout_pullback`).
- 2026-10-22: `Algebra/OoGroup` leaves out Coq-HoTT's wild-category
  instances on `ooGroup` (they need pointed homotopies as the 2-cells
  of pointed maps, which `Categories/Wild*` does not yet state over
  Quince's classes; `Categories/WildPointed` is the class to land
  them on).
- 2026-10-22: `NumberTheory/Wilson`'s `wilson_mod_11` computes `10!`
  modulo `11` by `idpath` and takes over 3 GB to check, the rest of the
  file under 200 MB; a `make verify` at `-j8` beside other builds was
  killed (signal KILL) while compiling it, and passed when rerun.
  Compute it with `vm_compute` or a smaller prime.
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
- 2026-10-20: two planning notes for section 17's universe row ("Glue
  types and a univalent universe"), kept until it is split into
  sub-nodes (owner request). Licata, Orton, Pitts and Spitters show
  that a universe of fibrations cannot be built in the internal
  language of the presheaf topos alone; it needs a step about global
  elements. So the universe row builds the universe on presheaves
  directly, as Hofmann and Streicher's lifting does, rather than from
  Orton and Pitts's axioms. And in the Coq-HoTT foundation the type of
  small sets is a groupoid, not a set, so the lifted universe is not
  directly a presheaf of sets; the universe row's first sub-node
  decides how to handle this, and records the choice.
- 2026-10-21: sections 22 to 30 of the concept map, their reading lists
  under `docs/literature/` and seven layers (`Complex/`, `Functional/`,
  `Differential/`, `Fourier/`, `PDE/`, `Synthetic/`,
  `AnalyticCombinatorics/`) were added at the owner's request, with
  rows appended to sections 5, 6, 7, 11, 12 and 13. Their chapter and
  section numbers not marked † in `docs/literature/` are from memory:
  check each against the work before a file header cites it.
- 2026-10-21: `Probability/CentralLimit` (293 lines) and
  `LindebergBound` (268) pass the 250-line guideline a little, since the
  fix of S6-17 (2026-10-22) shares the one-term bounds in `SteinRow`: `CentralLimit`'s `abs_moment_le` (`E |X| ≤ 1` when
  `E X² = 1`) and `LindebergBound`'s `abs_le_tail` and
  `taylor_remainder_split` are the parts that could move out.
- 2026-10-21: `make verify` runs `dune build -j8`; under a session
  memory cap, after a change to `Hierarchy/Ring`'s imports rebuilt most
  of the library, one compile was killed (`Command got signal KILL`).
  A full `dune build -j3` first, then `make verify`, passed. A `JOBS`
  variable in the Makefile would let a capped session lower it.
  It recurred on 2026-10-22 after `Hierarchy/Monoid` gained a lemma,
  and again that day after `Hierarchy/Group` gained the trivial group,
  and after `Algebra/AbHom` gained two homomorphism lemmas, and after
  `Numbers/Int`'s group instance gained a universe, with the same
  remedy.
- 2026-10-23: `pairs_map` and `for_all_pairs_map` are copied in
  `Numbers/FourierMotzkin` and `Optimization/ListBounds`
  (`scripts/duplicate_names.txt`): `Optimization/` may import neither
  `Numbers/` (beyond `Linarith`) nor `Combinatorics/`, and only
  `Hierarchy/` and HoTT lie below both. A layer for list functions
  below both, or `Combinatorics/` among `Optimization/`'s imports (as
  `MDP/` has it), would let one copy go; an owner decision. The review of
  section 14 (2026-10-23) found a third copy behind the same wall:
  `Optimization/Farkas`' `fin_list` lists `f : Fin m -> X` last entry
  first, and `Tensor/ExteriorWords`' `wlist` is its reverse; a list
  file in `Combinatorics/` would hold one, once `Optimization/` may
  import it.
- 2026-10-23: section 31's Homotopy groups (d2), Eilenberg–Mac Lane
  spaces, and (d3), the Hopf fibration and `π_n S^n`, are blocked:
  Coq-HoTT's `EMSpace` and `Hopf` use the Freudenthal suspension
  theorem (in `Homotopy/BlakersMassey`, loaded but not importable),
  H-spaces (`Homotopy/HSpace/*`, `HSpaceS1`) and joins
  (`Homotopy/Join/Core`, `JoinSusp`), all outside the closed core and
  not marked `imported`; their section 32 rows (H-spaces, Joins, and
  Suspensions … Blakers–Massey) come after section 31's rows. The
  joins are re-proved (Join core, and Joins (b), 2026-10-23), and so
  are `HSpace/Core`, `Coherent` and `HSpaceS1` (H-spaces (a),
  2026-10-23; `Hopf` imports the aggregator `HSpace`, whose `Moduli`
  is H-spaces (b), re-proved 2026-10-23); the Blakers–Massey row
  remains. Either
  the owner moves those rows ahead of (d2) and (d3), or (d2) and (d3)
  wait for them; until then the selection rule passes over them.
- 2026-10-23: `make verify`'s `dune build -j8` was killed (signal KILL)
  under a session memory cap when an import change to
  `Combinatorics/FiniteSum` rebuilt most of the library; `dune build -j3`
  finished it and `make verify` then passed. A `-j` setting for the
  Makefile (or a lower default) would avoid the rerun.
- 2026-10-23: section 32's row "Excluded middle" is blocked. Coq-HoTT's
  `ExcludedMiddle` declares `Monomorphic Axiom ExcludedMiddle : Type0`
  and `Axiom LEM`; re-proving the module in a Quince file declares an
  `Axiom` outside `AXIOM_FILES` (scripts/check_standards.py) and moves
  two names of audit/allowed-axioms.txt, and 347 files import the
  kernel's module. Either the owner allows that file (and the audit
  names), or the row becomes a class with a `LEM` field and no axiom,
  which changes the interface; until then the selection rule passes
  over it.
- 2026-10-23: `Hierarchy/ObjectClassifier`'s `pslice_fiber` writes out
  upstream's `pfiber` (`Pointed/pFiber`, not importable) for pointed
  bundles; it and `Hierarchy/BAutClassifying` state the pointed
  classifications with it. When section 32's row "Pointed maps, ..."
  re-proves `pfiber`, restate them over it and remove `pslice_fiber`.
- 2026-10-23: `SyntheticHomotopy/QuasiIdempotent`'s header cites
  Lurie's Higher Algebra, Lemma 7.3.5.14, from Coq-HoTT's comment in
  `Idempotents`; the work was not in the library, so neither the
  lemma's number nor its edition was checked. Read it in a dated
  version of Higher Algebra and give the edition, or correct the number.
- 2026-10-23: `SyntheticHomotopy/CoherentIdempotent`'s header and
  upstream comment cite Lurie's Higher Topos Theory, Corollary
  4.4.5.14 (and section 4.4.5), from Coq-HoTT's comment in
  `Idempotents`; the work was not in the library, so neither the
  number nor the edition was checked. Read it in a dated version of
  Higher Topos Theory and give the edition, or correct the number.
- 2026-10-23: a module of a kernel directory outside the closed core
  may itself import `WildCat` or `Categories`, above the kernel line
  (`Colimits/CoeqUnivProp` imports nine `WildCat` modules), and
  `scripts/check_standards.py` rejects a Quince file that copies the
  import. Before planning a section 32 row, grep its upstream modules
  for `WildCat` and `Categories`; such a module is re-proved onto
  Categories' `Wild*` files, whose classes (`Hom`, `CatId`,
  `CatComp`) differ from upstream's `IsGraph` and `Is01Cat`, and is
  better its own row, as Colimits of diagrams (d) is.
- 2026-10-23: `ring_paths` compares atoms syntactically, so two sums
  of reals whose monoid instances differ (the abelian group's,
  `Monoid.iscommutativemonoid_isabgroup`, which Combinatorics/
  FiniteSumRing's lemmas carry, and the semiring's, which
  `Reals/Axioms`' `Hint Extern 100` supplies) are two atoms although
  convertible: "not a valid ring equation". `set` on the sum merges
  them; the MDP/ policy-gradient files instead declare the group's
  instance locally at priority 0 (fix of S16-6). Reading atoms up to
  instance conversion in `Algebra/CRingTactic` would remove both.
- 2026-10-23: a port that splits an upstream section over several files
  turns the section's `Context` classes (`Univalence`, `PropResizing`)
  into implicit arguments of the earlier files' definitions, and
  `srefine` leaves those as goals ahead of upstream's bullets
  (`SyntheticHomotopy/ImpredNatRec`'s `contr_partial_Nrec_zero` closes
  them with `1-4: exact _`). Upstream's universe annotations `@{}`
  carry over when each file redeclares the section's universes.
- 2026-10-23: the numerals of `Pos` (`3%pos`) come from
  `Numbers/PosNumerals`' `Number Notation`, not from `Numbers/Pos`; a
  file that writes one without importing `PosNumerals` fails with "The
  term "3" has type "BinInt" while it is expected to have type "Pos"",
  the numeral read in the open `binint_scope`. Only `1` (`xH`) and the
  digit notations `p~0`, `p~1` are in `Pos`.
- 2026-10-23: a kernel seed may declare axioms of its own, beyond its
  path constructors: `Spaces/No/Core` has `No_Empty_admitted`, an
  element of an empty type, behind its order eliminators. The
  assumption audit fails on the first theorem that reaches one until
  `audit/allowed-axioms.txt` lists it with why; before porting over a
  seed, `Print Assumptions` one of its eliminators.
- 2026-10-23: `make verify`'s `dune build -j8` was killed (dune: "Command
  got signal KILL") in a session capped at 6 GiB, after a change to
  `Hierarchy/Ring` rebuilt most of the library; eight compiles at once
  passed the cap. `opam exec --switch=. -- dune build -j3` finished the
  build, and `make verify` then passed. A memory-capped session that
  edits a low layer builds with fewer workers first; a `JOBS` variable
  in the Makefile would let it say so.
- 2026-10-23: `Is1Cat Type` (so `Fun11 Type _`, `Is1Functor` from
  `Type`, `opyon_0gpd` at a type) comes from `Categories/WildStrong`'s
  `#[export] Hint Immediate is1cat_is1cat_strong` over `WildUniverse`'s
  `is1cat_strong_type`; a file that imports `WildUniverse` without
  `WildStrong` fails with "Could not find an instance for Hom Type"
  and a list of the 1-category's classes. Import `WildStrong` too.
