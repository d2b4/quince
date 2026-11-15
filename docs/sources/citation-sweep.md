# Citation sweep

The owner's decision of 2026-11-07 (`docs/process/selecting-sources.md`,
item 0): check that every formal statement matches the numbered result its
header, docstring or ledger row cites, or that the citation names each
difference. The check is the one in `docs/process/review-checklist.md`.
Each file gets one row, with one verdict:

- **matches**: stated as the source states it;
- **differs, says so**: the citation names each added hypothesis, weaker
  conclusion, special case or proof step;
- **overstated, reworded**: the citation claimed more than the file
  proves, and this sweep reworded the header, docstring, ledger row and
  map row to say what it proves;
- **wrong result or page**: the citation names the wrong result,
  edition or page, corrected here;
- **source unread**: the work could not be read; a backlog line asks for
  it.

A row names the source's version and the locator read, and the date.

## Order

1. The files behind present map rows that were split (a row marked
   "split" whose state is present).
   A present row's state cell reads either `present` or `present: `
   followed by its files; batch 52 found eighteen files behind rows of
   the second form, section 17's (d5f3c1) to (e1), that batches 50 and
   51 had passed over.
2. The files whose ledger row mentions a hypothesis. Finished in batch
   100 (2026-11-08).
3. The rest, by map section. Begun in batch 109 (2026-11-11) with the
   eight `theories/Hierarchy/` files whose header cites a numbered
   result; their verdicts went in sections 2, 9 and 32, whose rows name
   them. Section 1's own files followed in batch 112 (2026-11-11): the
   23 unswept files its map file names, since another section's map
   file names every other `Hierarchy/` file. Section 2's 19 files
   outside `theories/Numbers/` followed in batch 115 (2026-11-11), and
   its 32 files under `theories/Numbers/` that cite the HoTT Book's
   chapter 11 in batch 118 (2026-11-12), and its other 44 files under
   `theories/Numbers/` in batch 121 (2026-11-12), which finished section
   2. Section 3 followed in batch 124 (2026-11-12): the 74 unswept files
   under `theories/OrderTheory/` and `Hierarchy/CompleteLattice`, which
   finished it. Section 4 followed in batch 127 (2026-11-12): the 64
   unswept files its map file names, which finished it; the eleven
   unswept files under `theories/Combinatorics/` that other sections'
   map files name wait for those sections. Section 5 followed in batch 130
   (2026-11-12): the 97 unswept files its map file names (88 under
   `theories/Analysis/`, six under `theories/Reals/`, three under
   `theories/Topology/`), which finished it; 14 of them cite closed books
   (Spivak's two, Apostol, Folland) and are source unread. Section 6
   began in batch 133 (2026-11-12) with the 71 unswept files under
   `theories/Probability/` that its map file names; eight cite closed
   books (Williams, Folland, Chung) and are source unread. Batch 136 (2026-11-12)
   finished it with the other 165: those its map file names, a bare
   name taking the directory of the name before it, and the files under
   `theories/StatsBook/` that no map row names (104 under `StatsBook/`,
   38 under `Measure/`, 21 under `Analysis/`, `LinearAlgebra/Symmetric`,
   `Statistics/LinearRegression`); 82 were overstated, mostly StatsBook
   files stating a page's theorem about random variables while proving
   real-number algebra, and seven of them state `H -> H` (defect S6-32,
   fixed in batch 138 by deleting them and six of their files).
   Section 7 followed in batch 139 (2026-11-12): the 125 unswept files
   its map file names, all under `theories/Categories/`, which finished
   it; seven cite Leinster's and Riehl's books, read in their open
   editions. Batch 142 (2026-11-12) swept section 8's one file,
   `Experiments/SpecEquiv` (original, citing no work), and section 9's 124
   unswept files its map file names (120 under `theories/Algebra/`, four
   under `theories/Hierarchy/`), which finished both; 7 were overstated,
   mostly headers citing a lemma the file does not state. Batch 145
   (2026-11-12) swept section 10's 25 unswept files its map file names
   (19 under `theories/NumberTheory/`, five under `theories/Algebra/`,
   `Combinatorics/PrimeDividesPrime`), which finished it; 8 cited the
   wrong result, mostly Stdlib names that 9.1.0 lacks, and two cite
   Gauss's *Disquisitiones*, unread. Batch 148 (2026-11-12) swept
   section 11's 40 unswept files its map file names (39 under
   `theories/LinearAlgebra/`, `Hierarchy/OrderedSquares`), which
   finished it; 9 cited a Mathlib name or module absent at `56a00585`
   (renamed or deprecated, `orthogonalProjection` now `starProjection`),
   and 12 were overstated, mostly a whole UniMath section or textbook
   theorem cited where the file proves part. Batch 151 (2026-11-12)
   swept section 12's 78 unswept files its map file names (69 under
   `theories/Topology/`, five under `theories/Probability/`,
   `Analysis/PolyFun` and `HalfPow`, `Hierarchy/Subsets` and `Update`),
   which finished it; 18 differ and say so, mostly headers that had not
   named `ExcludedMiddle`, `PropResizing` or dependent choice, 8 cited a
   Mathlib name absent at `56a00585` or the wrong locator, and 9 cite only
   closed books (Munkres, Rudin, Feller, Evans) and are source unread.
   Batch 153 (2026-11-12) swept section 13's 62 unswept files its map
   file names, all under `theories/Measure/`, which finished it, and two
   files of section 6 that batch 136 passed over (`Measure/ChangeOfVariables`,
   `HolderLinf`); 56 of section 13's and both of section 6's cite only
   Folland's or Royden's *Real Analysis*, closed, and are source unread;
   four differ and now say so (`ExcludedMiddle` unnamed, and Durrett's
   λ-systems defined by proper differences). Batch 156 (2026-11-12)
   swept section 14's 25 unswept files, which finished it; 5 SGD files
   were overstated, citing Garrigos and Gower for rates the paper states
   only for finite sums. Batch 157 (2026-11-12) swept section 15's 180
   unswept files its map file names (146 under `theories/MDP/`, the rest
   under `Analysis/`, `Probability/`, `Measure/` and
   `Combinatorics/FiniteProduct`), which finished it; 31 were overstated,
   mostly headers citing a whole lemma or theorem of Tsitsiklis (1994),
   Jaakkola, Jordan and Singh (1994) or Mei et al. (2020) for a step of
   its proof or a case of it, and the 11 linear-TD files of the 15
   source unread rest on two closed books, Benveniste, Métivier and
   Priouret's and Williams's. Batch 158 (2026-11-12) swept section 16's 49
   unswept files its map file names (41 under `theories/Tensor/`, the rest
   under `Algebra/`, `Hierarchy/FinSnoc` and `Analysis/`), which finished
   it; none cites a numbered result but Lebl's and Certigrad's; 12 named a
   Mathlib or Coq-HoTT declaration or module absent at the pin, 9 were
   overstated (five Certigrad files citing equation (3) without saying
   they drop its expectation), and 7 cite only Spivak's *Calculus on
   Manifolds*, chapter 2, closed. Batch 161 (2026-11-12) swept section
   17's 34 unswept files its map file names (28 under `theories/TypeTheory/`,
   six under `Categories/`), which finished it: 19 match; two were
   overstated (`GlueEquivExtension` cited Corollary 10 of Cohen et al. for
   the step of its proof before Lemma 5, `RewritingDiamond` Hindley's lemma
   for any family for two relations), each leaving an absent row; three cited
   a wrong page, definition or UniMath name. Batch 164 (2026-11-12)
   swept section 18's two unswept files, `Complexity/Cost` and
   `Amortised`, source unread (Danielsson's POPL 2008 paper, whose
   author's server did not answer; their other works read and as cited),
   and section 19's 21, all under `theories/Logic/`, which finished both:
   14 differ and say so; 5 were overstated, citing a whole definition,
   theorem or list of items for the part the file proves (`NdNegation`,
   `Lindenbaum`, `StandardModel`, `SyntacticModel`, `TarskiModel`),
   leaving the absent rows Propositional and first-order logic (b3) and
   Tarski semantics (b3b) and (c2) for the remainders of the files that
   differ; `NdcTheoryLaws` cited the wrong page. Batch 167 (2026-11-12) swept section 20's 11 unswept
   files its map file names (seven under `theories/Learning/`, three under
   `Combinatorics/`, one under `Probability/`), which finished it: one
   matches; nine differ and say so, leaving the absent rows Rademacher
   complexity (b2) and Online learning and bandits (b5b); `RademacherMassart`
   cited (26.4) for (26.5). Batch 170 (2026-11-13) swept section 21's
   three unswept files and section 22's one, which finished both: three
   differ and say so; `Sigmoidal` cited section 6, p. 7 of arXiv
   2512.03635v1 for the definition of sigmoidal, which is section 4.1,
   p. 5. The AFP entry's document of February 2026 is no longer served;
   the one of October 26, 2026 was read. Batch 173 (2026-11-13) swept
   section 23's five unswept files, which finished it: two cite no work and
   match; `Functional/Neumann`, `Differential/OperatorInverse` and
   `InverseDeriv` cited Wang's Exercise 3 and 2.1.3, stated in a Banach
   algebra, for bounded operators, and Neumann and OperatorInverse each
   prove one part of the exercise. Their remainder is section 23's absent
   row Operators (b). `Differential/C1On`, which no map file names, is about
   section 24's `C¹` maps on open sets and waits for it. Section 24 is
   next. Batch 176 (2026-11-13) swept it, which finished section 24, and
   section 27's three unswept files, sections 25 and 26 having none:
   `C1On` credited Sjamaar's Theorem B.9 to the wrong file and called it a
   definition; `Functional/ContinuousNormed` and `ContinuousMaps` cited
   Lebl's Exercise 11.2.3 on p. 148, where the text mentions it, for
   p. 151, and `ContinuousMaps` also Corollary 11.2.9, the next file's;
   `ContinuousMapsComplete` called its special case Corollary 11.2.8,
   whose remainder is section 12's absent row Uniform limits into a
   metric space. Section 27 is finished. The unswept files the map names
   are now in sections 31 and 32, and in sections 2 to 5 the files that
   landed after those sections were swept. Batch 179 (2026-11-13) swept
   section 31's ten, which finished it: `PrespectrumMap` credited
   agda-unimath's `pointed-structure-equiv-Spectrum`, which is
   `Spectrum`'s; `ClassifyingSpaceAdjoint` leaves out upstream's
   naturality in `G`, now section 31's absent row Homotopy groups (b4b);
   map row (d3b) understated `pin_sn`. Section 32 is next. Batch 182
   (2026-11-13) swept the first nine of its 27 unswept files, eight of
   them re-proofs of Coq-HoTT whose statements are upstream's: all
   match, except that `Algebra/FreeInt` proves upstream's TODO and drops
   `Funext`, as it says; `BAutBool`'s header gave one line too many.
   Batch 185 (2026-11-13) swept the next nine, from
   `SyntheticHomotopy/ClosedModality` to `LexModality`: seven match;
   `InjectiveSigma` now names how its subuniverse lemmas differ from
   Escardó's item 23; `LexModality` claimed Corollary 3.9 for maps and
   all of Theorem 3.1 of Rijke, Shulman and Spitters, now reworded, with
   the rest as section 32's absent row Modalities (b2). Batch 188
   (2026-11-13) swept the last nine, from `SyntheticHomotopy/PointedSusp`
   to `TorusCircles`, which finished section 32: eight match, all
   re-proofs of Coq-HoTT with upstream's statements; `PointedSusp` now
   gives the HoTT Book's pages for Lemma 6.5.4 and Theorem 8.6.4;
   `SequentialColimit` names that Lemma 3.3 of Sojakova, van Doorn and
   Rijke concludes a path where it gives a homotopy. Batch 191
   (2026-11-13) swept 39 files: the 22 that sections 2 to 5's map files
   name and that landed after those sections were swept,
   `Differential/HalfAtlasExtDeriv`, split from `HalfFormDeriv` in batch
   189, and 16 more that a map row names by a bare file name, after a
   name with its directory, or that no row names (`Analysis/ExpBounds`,
   `IntegralReflect`, `PSeries`, `ProductRange`), in sections 2, 3, 5 and
   24. Twenty-four match, fifteen differ and say so, none overstated.
   `BetaHalfLine` and `BetaWallis` leave the complex case of Note B.10's
   integrals, now in section 5's absent row The Gamma function (d3);
   `GammaDuplication` leaves the complex case of Note B.9, now the absent
   row (c2c). Bare names were missed before: 71 files still have no
   verdict, 55 in section 32 (`Combinatorics/FiniteClosure`,
   `FiniteInjSurj`, `FiniteSigma`, `FiniteSubset`,
   `Hierarchy/BAutCenter`, `PointedForallFunctor`, `SyntheticHomotopy/Equalizer`,
   which section 7's map also names, and 48 more under
   `SyntheticHomotopy/`), 14 in section 31, `PiSpheres` among them,
   which section 32's map also names, and section 12's `Topology/Urysohn` and `UrysohnStages`. They
   are the next sweep batches'. To list them, take every tracked
   `theories/*.v` but `Smoke.v` whose path appears in no file under
   [citation-sweep/](citation-sweep/).
   Batch 194 (2026-11-13) swept section 6's two files landed since,
   `StatsBook/LogregProb` and `FstatRsqInv`, section 12's two and section
   31's fourteen, which finished both: five match, ten differ and say
   so, three overstated and reworded. `CircleSections`,
   `CircleUniversalCover` and `SequentialFlattening` did not say that
   they state agda-unimath's results for the kernel's circle or
   `Colimit`; `Urysohn` and `UrysohnStages` now name `Univalence` and
   `ExcludedMiddle`. New absent rows: section 6's F-statistic and R²
   (b2), section 12's Urysohn's lemma (b2), section 31's Acyclic maps
   and types (c2) and Descent and the flattening lemma (b2). Section
   32's 55 files are next; list them as above, matching a name followed
   by a character that cannot continue it, since `PiSpheres` is a
   prefix of `PiSpheresHopf`.
   Batch 197 (2026-11-13) swept the first eleven by path, from
   `Combinatorics/FiniteClosure` to `SyntheticHomotopy/BlakersMassey`:
   nine match; `BAutBoolAut`'s header gave lines 370-441 for 369–443;
   `BAutBoolIncoherent` called the 2-central element an incoherent
   witness, where it proves, as upstream says, only that not every
   witness is coherent, now reworded. Every declaration in the ranges
   read is ported, so no candidates.
   Batch 200 (2026-11-13) swept the next twelve by path, from
   `SyntheticHomotopy/CoeqUnivPropNat` to `FreeIntQuotient`: seven match;
   `CoeqUnivPropNat` and `ConeFunctor` gave wrong line ranges or counts;
   `CoreflectiveSubuniverse` called the co-open and open subuniverses
   equivalent, `Cover`'s map row called its covers covering spaces, and
   `FreeIntQuotient` claimed the set-quotient that upstream leaves as a
   TODO, all three reworded. No candidates and no remainders. Section
   32's other 32 are next, and section 6's `StatsBook/CorrSampZ`,
   `WaldMomeEst`, `Anova1OlsUnique` and `Anova1FolsRepara`, landed since
   its sweep.
   Batch 203 (2026-11-13) swept the next twenty by path, from
   `SyntheticHomotopy/ImpredNat` to `QuotientChoiceInd`: twelve match;
   six ledger rows gave wrong line counts (`ImpredNatAdd`,
   `ImpredNatOrder`, `Limit`, `LoopSuspAdjoint`, `QuotientChoice`,
   `QuotientChoiceInd`, the last two the whole module's), as did the
   swept `Cone`'s, all corrected; `LexCharacterize` assumes Theorem 3.1
   (xi) of Rijke, Shulman and Spitters only as left cancellation, now
   said, and `ModalityMeet` proves Theorem 3.30's first sentence, as it
   said. Remainders: Modalities (b2) extended, (b3) added. Four
   candidates from pp. 48 and 55. Section 32's last twelve, from
   `SequentialPaths` to `TorusHomotopy`, are next, and section 6's four.
   Batch 206 (2026-11-13) swept those twelve, which finished section 32:
   seven match; five ledger rows gave wrong line counts
   (`SequentialPaths`, `SequentialShift` and `SequentialSigma` the
   module's 552, `SyllepsisConcat` the module's raw 1026, `SphereTwo`
   116 for 114), as did the swept `SequentialColimit`, `FibSequence`,
   `Syllepsis`, `SyllepsisNatConcat` and the three `EckmannHilton` files
   on the same modules, all corrected. `SequentialPaths` gave Corollary
   7.7, item 1, of Sojakova, van Doorn and Rijke for `k ≥ −1`, where its
   instance holds for every `k ≥ −2`, now said. No remainders; two
   candidates from pp. 5 and 11. Section 6's four are next.
   Batch 209 (2026-11-13) swept those four, so every tracked
   `theories/*.v` file but `Smoke.v` now has a verdict: three match, and
   `WaldMomeEst` differs and says so, taking the Wald mean and variance
   as formulas, as `BetaMome` does. No remainders; two candidates, from
   P375 and from P169 and P170. The same batch corrected section 6's
   map row Martingales (b2b), which gave Durrett's Theorem 4.2.11 at
   p. 222, its proof's page, for p. 221. What remains of the sweep is
   the sort of the candidates recorded after batch 106.

The back-fill of 2026-11-11 gave the 92 verdicts "differs, says so" and
"overstated, reworded" recorded before batch 22 their remainders under
part (i): 43 files name an absent map row in their notes, 29 rows in all
in sections 13, 23 and 24. The other 49 differ by a representation, an
indexing, a weaker hypothesis, a generalisation, or a proof step whose
theorem is present, and leave no remainder. Their sections were not
reread for candidates.

A ledger row or header that says a work was "read through" a hint means
the work itself was not read: the second sweep batch found seven such rows
in section 23, and five of them cited statements stronger than the files'.
Treat them as high-risk.
The fourth batch found six more, in section 23's calculus of variations:
none overstated, but three cited the wrong page or result.
The forty-seventh batch found five more, in section 17's gluing rows:
none overstated, but one cited the wrong page and one the wrong section.
Batch 173 found three more, Wang's citations in section 23's Operators
row: all three overstated, citing a Banach algebra's results for operators.

## Counts

| Verdict | Files |
| --- | --- |
| matches | 1321 |
| differs, says so | 875 |
| overstated, reworded | 409 |
| wrong result or page | 261 |
| source unread | 137 |

## Report (2026-11-11)

Step (4), for the owner. The high-risk files are swept: those behind
split map rows (Order step 1) and those whose ledger row mentions a
hypothesis (Order step 2, finished in batch 100), in 101 batches from
2026-11-07 to 2026-11-11, with the back-fill of batch 101. That is 1,460
of the library's 2,953 files, not counting `Smoke.v`.

| Verdict | Files | Share |
| --- | --- | --- |
| matches | 665 | 45.5% |
| differs, says so | 522 | 35.8% |
| overstated, reworded | 153 | 10.5% |
| wrong result or page | 110 | 7.5% |
| source unread | 10 | 0.7% |

One file in ten claimed more than it proves, and one in thirteen named
the wrong result, edition or page; every one is now reworded or
corrected, and no theorem statement changed. Overstated files were most
frequent in `Measure/` (18 of 58), `Algebra/` (11 of 44), `MDP/` (4 of
13) and `Differential/` (22 of 167); `TypeTheory/` had 15 of 268. Wrong
citations were most frequent in `SyntheticHomotopy/` (23 of 111) and
`Categories/` (13 of 67).

What the literature holds that the library lacks: 98 absent map rows
marked "citation sweep", the remainders of results cited in part, and
331 candidates, sorted in batch 106 (below). The ten unread sources each have a
backlog line.

Next, by item 0 of `docs/process/selecting-sources.md`: the
restructuring of 2026-11-07 (landed in batches 103 to 105), then the batch that
sorts the candidates (landed in batch 106), then the rest of the files by
map section, one sweep batch between every two other batches.

## The candidates' sort (2026-11-11)

Batch 106 sorted the 331 candidates in the "Candidates" sections of the
files under [citation-sweep/](citation-sweep/), searching the library
for each with the `rocq-search` skill. Each candidate ends with its
outcome, a `Sort:` mark.

| Outcome | Candidates |
| --- | --- |
| row added | 173 |
| in an existing row | 47 |
| present | 42 |
| dropped | 64 |
| proposed | 5 |

The 173 went into 132 absent map rows, marked "(candidates' sort,
2026-11-11)", each beside the row it extends. A candidate was dropped
when it is out of scope, a remark or an example stated without proof,
or a trivial restatement of a present result, which its mark names.

### Proposed rows, for the owner

These open topics that no map row holds, so they wait for the owner's
approval before they enter the map:

- Section 13, after Integration on `R`ⁿ (a3b): Jordan measure:
  elementary sets, Jordan measurable sets and Jordan measure on `R`ᵈ;
  a translation-invariant finitely additive measure on the Jordan
  measurable sets is `c m`. Tao, *An Introduction to Measure Theory*
  (2011), Exercise 1.1.15, p. 12.
- Section 17, Kan fibrations of cubical sets: the singular cubical set
  of a topological space is fibrant. Cohen, Coquand, Huber and
  Mörtberg, arXiv 1611.02108v1, p. 19 and Appendix C.
- Section 25, after Liouville (b2b): harmonic functions; a nonconstant
  harmonic map on a region of `C` has no weak relative maximum or
  minimum. Beck, Marchesi, Pixton and Sabalka, *A First Course in
  Complex Analysis*, edition 1.6, Corollary 8.2.7, p. 127.
- Section 31, homotopy groups (d3a): `Sⁿ` merely admits an H-space
  structure exactly when the Whitehead product `[ιₙ, ιₙ]` vanishes, so
  not for even `n > 0`, and `π₅ (S³) → π₆ (S⁴)` an isomorphism.
  Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1,
  Proposition 2.14 and Corollary 2.16, p. 7.
- Section 32, H-spaces (b): for `α : πₘ(Sⁿ)`, `m, n ≥ 2`, the evaluation
  fibration of the component of `α` merely has a section iff `[α, ιₙ]`
  vanishes. The same, Proposition 2.29, p. 9.

The last two need Whitehead products, which the library lacks.

## The second candidates' sort (from 2026-11-13)

The 453 candidates recorded after batch 106 were sorted section by
section, in map order, one sweep batch between every two other batches,
with the same `Sort:` marks, until batch 221. Since the owner's decision
of 2026-11-13 the rest are sorted on demand: item 0 of
[selecting-sources.md](../process/selecting-sources.md) says when. Rows added are marked "(candidates' sort,
2026-11-13)" or the date of their batch.

| Batch | Sections | Row added | In an existing row | Present | Dropped | Proposed |
| --- | --- | --- | --- | --- | --- | --- |
| 212 (2026-11-13) | 1-3, 40 candidates | 14 | 9 | 9 | 8 | 0 |
| 215 (2026-11-13) | 4, 26 candidates | 8 | 8 | 10 | 0 | 0 |
| 218 (2026-11-13) | 5, 15 candidates | 14 | 0 | 1 | 0 | 0 |
| 221 (2026-11-13) | 6, 36 candidates | 31 | 4 | 0 | 1 | 0 |

Batch 212's 14 candidates went into 14 absent map rows. Three dropped
candidates are out of scope: the HoTT Book's Cauchy reals are a higher
inductive-inductive type, which Rocq cannot define. Batch 215's 8
went into 8 absent map rows. Three of its present candidates, UniMath
equivalences with `Fin`, are present as counts (`fcard`), as their
marks say. Batch 218's 14 went into 10 absent map rows; its present
candidate, Beck et al.'s reverse triangle inequality, is
`Cmod_triang_inv` used twice. Batch 221's 31 went into 19 absent map
rows; four of them are present in part, as their marks say, and its
dropped candidate, FormalML's `power_Ropp`, is two lines from
`power_plus` and `power_zero_exp`. 336 candidates remain, from section 7
on.

## Outside re-check (2026-11-11)

Another session, with the owner's approval, re-checked a sample of the
Files rows at `ae01f938`: 20 rows drawn with Python's
`random.Random(20261111)`, stratified 8 matches, 6 differs, 3 overstated
and 3 wrong locator, leaving out rows whose Read cell is "none". Four
checkers, blind to the verdicts, read each file and its cited source. 19
of 20 agreed with the sweep: rate 1/20, exact 95% interval 0.1%–25%;
3/20 with the two borderline cases, 3.2%–37.9%. A lower bound, as for
the audit log, since the checkers are the same kind of model.

- Miss: `DeepLearning/StageH`, "differs, says so", gave the forward
  increment `h_m(t+1) − h_m(t)` as eq. 85 of arXiv 1710.10345v7 (p. 31,
  rendered), which bounds `ḣ_m(t)`; now "overstated, reworded", named in
  the header, three docstrings, ledger note 124 and map row (c3d2b).
- Borderline: `TypeTheory/CubicalSet` credited "cubical sets are
  presheaves" to Definition 2 (p. 6) of arXiv 1701.08189v2, which gives
  only the syntactic category; the remark is on p. 1 (rendered). Header
  and note 223 fixed.
- Borderline: `Measure/HahnKolmogorovUnique` assumed countable choice,
  through `HahnKolmogorov.caratheodory_generated`, without naming it; the
  header now names it.
- Cosmetic: `TypeTheory/DeMorganBool`'s header now says that freeness and
  onto-ness are not proved. `Fourier/KernelProperties`'s header credits
  continuity and the Dirichlet kernel's evenness and periodicity to
  Proposition 173, which the re-check says does not state them; the
  header now credits only properties (1) and (2) of the Fejér kernel
  (S26-10, 2026-11-15).

## Timing

The first sweep batch (2026-11-07), section 23's seven remaining Teschl files behind split
rows, took from 09:24 to 09:30 by the session's clock, reading pp. 36–38 and 42–46 and
rendering four of them, then rewording five files, five ledger rows and two map rows. `make verify` then took seven minutes more. Files
citing one source the session already holds go at about one a minute; a new source adds the
time to get and read it.

## Sections

Each map section's verdicts and candidates are one file under
[citation-sweep/](citation-sweep/), named as the section's map file. A
verdict goes in the section whose map file names its `.v` file, or, if
none does, in its directory's section; a candidate goes in the section it
would extend. A sweep batch creates a section's file when it records the
first row or candidate there.

Candidates are results near a cited one, in a section a sweep batch read,
that the batch did not check against the library
(item 0, part (ii), of `docs/process/selecting-sources.md` until
2026-11-13). One line each: locator, statement, the map node it would
extend, under its source's heading. A sorted candidate ends with a
`Sort:` mark; the rest are sorted on demand, as item 0 of
`selecting-sources.md` now says.

| Section | Files | Candidates | File |
| --- | --- | --- | --- |
| 1. Hierarchy | 23 | 1 | [01-hierarchy.md](citation-sweep/01-hierarchy.md) |
| 2. Numbers | 106 | 26 | [02-numbers.md](citation-sweep/02-numbers.md) |
| 3. Order theory and domains | 74 | 14 | [03-order-theory.md](citation-sweep/03-order-theory.md) |
| 4. Combinatorics | 78 | 28 | [04-combinatorics.md](citation-sweep/04-combinatorics.md) |
| 5. Analysis | 144 | 25 | [05-analysis.md](citation-sweep/05-analysis.md) |
| 6. Probability and statistics | 89 | 21 | [06-probability.md](citation-sweep/06-probability.md) |
| 7. Category theory | 47 | 12 | [07-category-theory.md](citation-sweep/07-category-theory.md) |
| 8. Experiments | 1 | 0 | [08-experiments.md](citation-sweep/08-experiments.md) |
| 9. Algebra | 163 | 109 | [09-algebra.md](citation-sweep/09-algebra.md) |
| 10. Number theory | 15 | 4 | [10-number-theory.md](citation-sweep/10-number-theory.md) |
| 11. Linear algebra | 49 | 25 | [11-linear-algebra.md](citation-sweep/11-linear-algebra.md) |
| 12. Topology and metric spaces | 7 | 1 | [12-topology.md](citation-sweep/12-topology.md) |
| 13. Measure theory | 44 | 11 | [13-measure-theory.md](citation-sweep/13-measure-theory.md) |
| 14. Optimisation | 25 | 8 | [14-optimisation.md](citation-sweep/14-optimisation.md) |
| 15. Markov decision processes and reinforcement learning | 194 | 47 | [15-mdp.md](citation-sweep/15-mdp.md) |
| 16. Multilinear algebra and tensors | 49 | 18 | [16-tensors.md](citation-sweep/16-tensors.md) |
| 17. Rewriting and the metatheory of dependent type theory | 318 | 48 | [17-type-theory.md](citation-sweep/17-type-theory.md) |
| 18. Computational complexity | 31 | 11 | [18-complexity.md](citation-sweep/18-complexity.md) |
| 19. Categorical logic and proof theory | 225 | 91 | [19-logic.md](citation-sweep/19-logic.md) |
| 20. Statistical learning theory | 36 | 13 | [20-learning.md](citation-sweep/20-learning.md) |
| 21. Theory of deep networks | 80 | 17 | [21-deep-networks.md](citation-sweep/21-deep-networks.md) |
| 22. Mathematical statistics | 101 | 40 | [22-statistics.md](citation-sweep/22-statistics.md) |
| 23. Differential calculus in normed spaces | 50 | 0 | [23-differential-calculus.md](citation-sweep/23-differential-calculus.md) |
| 24. Calculus on manifolds | 154 | 0 | [24-manifolds.md](citation-sweep/24-manifolds.md) |
| 25. Complex analysis | 61 | 21 | [25-complex-analysis.md](citation-sweep/25-complex-analysis.md) |
| 26. Fourier and harmonic analysis | 49 | 12 | [26-fourier.md](citation-sweep/26-fourier.md) |
| 27. Functional analysis and operator theory | 9 | 7 | [27-functional-analysis.md](citation-sweep/27-functional-analysis.md) |
| 31. Synthetic homotopy theory | 42 | 13 | [31-synthetic-homotopy.md](citation-sweep/31-synthetic-homotopy.md) |
| 32. Coq-HoTT outside the closed core | 210 | 23 | [32-coq-hott-outside-core.md](citation-sweep/32-coq-hott-outside-core.md) |
