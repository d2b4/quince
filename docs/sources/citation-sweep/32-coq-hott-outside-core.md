# Citation sweep, section 32: Coq-HoTT outside the closed core

The sweep's verdicts for the files of section 32 of the concept map
([../../concept-map/32-coq-hott-outside-core.md](../../concept-map/32-coq-hott-outside-core.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Coq-HoTT at `fd312335`, Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1, Lurie's *Higher Topos Theory* (April 9, 2017) and *Higher Algebra* (September 18, 2017), and Escardó, arXiv 1903.01211v4 (batch 37):

- arXiv 2301.02636v1, Example 2.28, p. 9: `HSpace(S¹) ≃ 1` and
  `HSpace(S³) ≃ Ω⁶S³`; section 32, H-spaces (b). Sort: row (H-spaces (b3))
  added.
- arXiv 2301.02636v1, Proposition 2.29, p. 9: for `α : πₘ(Sⁿ)`, `m, n ≥ 2`,
  the evaluation fibration of the component of `α` merely has a section iff
  the Whitehead product `[α, ιₙ]` vanishes; section 32, H-spaces (b). Sort:
  proposed; row (H-spaces (b4)) added on the owner's approval, 2026-11-16.
- arXiv 2301.02636v1, Lemma 2.30, p. 9: if `HSpace(A)` is contractible, its
  structure is coherently abelian; section 32, H-spaces (b). Sort: row
  (H-spaces (b3)) added.

Coq-HoTT at `fd312335`, Christensen, Opie, Rijke and Scoccola, arXiv 1807.04155v4, Christensen, arXiv 2109.06670v3, and Kraus, Escardó, Coquand and Altenkirch, arXiv 1610.03346v2 (batch 38):

- arXiv 1807.04155v4, Lemma 2.19, p. 9: every family of `L`-local types over
  `X` extends uniquely along `X → L′X`; section 32, Modalities (a). Sort:
  row (Modalities (a2)) added.
- arXiv 2109.06670v3, Proposition 2.8, p. 5: for `n ≥ 0`, an `n`-truncated
  `X` is small iff `π₀(X)` and every `πᵢ(X, x)` are; section 32, Universes
  (a). Sort: row (Universes (a2)) added.

Batch 98:

- Buchholtz and Rijke, arXiv:1610.01134, Definition (imaginaroid H-space):
  the join of an associative imaginaroid's suspension with itself as an
  H-space; section 32, H-spaces (b2). Sort: present,
  SyntheticHomotopy/CayleyDicksonJoin (`ishspace_cd_join`).

The HoTT Book, first edition; Booij, Escardó, Lumsdaine and Shulman, arXiv 1701.05617v2; and Buchholtz, van Doorn and Rijke, arXiv 1802.04315v1 (batch 109):

- arXiv 1701.05617v2, Lemma 14, p. 12: excluded middle implies double
  negation elimination, and the converse holds under 0-valued function
  extensionality; section 32, Universes (b).
- arXiv 1701.05617v2, Theorem 10, p. 9: under excluded middle, function
  extensionality and propositional extensionality, an automorphism of the
  universe takes `Unit` to a type equivalent to `Empty`, built by deciding
  whether a type is a proposition; section 32, Universes (b).
- arXiv 1802.04315v1, Corollary 2, p. 9: the type `(n, k)GType` of
  higher groups is `(n + 1)`-truncated; section 32,
  Pointed maps (c).
- The HoTT Book, first edition, Exercise 7.10, p. 256: the
  `(-1)`-connected axiom of choice implies the `n`-connected one for every
  `n ≥ -1`; section 32, Projective types.

The HoTT Book, first edition; Escardó, arXiv 1903.01211v4; and Rijke, Shulman and Spitters, arXiv 1706.07526v6 (batch 185):

- The HoTT Book, first edition, Exercise 7.13(i), p. 256: for a mere
  proposition `P`, `X ↦ (P → X)` is a left exact modality, the open
  modality; section 32, Modalities (b).
- The HoTT Book, first edition, Exercise 7.11, p. 256: the
  `n`-truncation modality is not left exact for any `n ≥ -1`; section
  32, Modalities (b).
- arXiv 1903.01211v4, Corollary 24, pp. 16–17: the `n`-types of a
  universe are algebraically flabby, so the subsingletons `Ω_U` and
  powersets are algebraically injective; section 32, Injective types (b).
- arXiv 1706.07526v6, Theorem 3.8, p. 47: a reflective subuniverse for
  which every `○(fib_f b) → fib_○f (η b)` is an equivalence is Σ-closed,
  hence a lex modality; section 32, Modalities (b).
- arXiv 1706.07526v6, Example 3.10, p. 47: the open modality of a mere
  proposition is lex; section 32, Modalities (b).

The HoTT Book, first edition, and Sojakova, van Doorn and Rijke, "Sequential Colimits in Homotopy Type Theory", LICS '20, the authors' PDF (batch 188):

- The HoTT Book, first edition, Lemma 6.5.3, p. 193: for a type `A` and a
  pointed type `B`, `Map∗(A₊, B) ≃ (A → B)`; section 32, Pointed maps (b).
- LICS '20, Corollary 7.5, p. 12: for a pointed sequence,
  `ΩA∞ ≃ colim(n ↦ ΩA(n), n ↦ Ωa(n))`, pointed; section 32, Colimits of
  diagrams (c).
- LICS '20, Corollary 7.6, p. 12: for a natural transformation
  `τ : (A′, a′) → (A, a)` and `x : A∞`, `fib_τ∞(x) ≃ (fib_τ)∞(x)`; section
  32, Colimits of diagrams (c).
- LICS '20, Corollary 7.7, items 1–5, p. 12, for every `k ≥ −2`: colimits
  of `k`-truncated types are `k`-truncated, `‖A∞‖ₖ ≃ colimₙ(‖A(n)‖ₖ)`,
  colimits of `k`-connected types are `k`-connected, and levelwise
  `k`-truncated (`k`-connected) transformations and maps `a(n)` give
  `k`-truncated (`k`-connected) `τ∞` and `ι(0)`; section 32, Colimits of
  diagrams (c).

Rijke, Shulman and Spitters, arXiv 1706.07526v6 (batch 203):

- arXiv 1706.07526v6, Corollary 3.12, p. 48: nullification at a family of
  mere propositions is a lex modality; section 32, Modalities (b).
- arXiv 1706.07526v6, Theorem 3.29, p. 55: a family of accessible
  reflective subuniverses indexed by a type in `U` has a canonical meet,
  accessible, and a modality or topological if each is; section 32,
  Modalities (b).
- arXiv 1706.07526v6, Example 3.31, p. 55: for lex `○`, the composite
  `○ ∘ Trₙ` is the meet `○ ∧ Trₙ`; section 32, Modalities (b).
- arXiv 1706.07526v6, Example 3.32, p. 55: if every `◇`-modal type is
  `○`-connected, `○◇` is the meet `○ ∧ ◇` (`○` strongly disjoint from
  `◇`); section 32, Modalities (b).

Sojakova, van Doorn and Rijke, "Sequential Colimits in Homotopy Type Theory", LICS '20, the authors' PDF (batch 206):

- LICS '20, Lemma 4.2, p. 5: type families over `colim(A, a)` are
  equivalent to equifibered sequences over `(A, a)`; section 32, Colimits
  of diagrams (c).
- LICS '20, Lemma 7.1, p. 11: for `(B, b)` fibered over `(A, a)` and
  `a : A(n)`, `B∞(ι(n, a)) ≃ colim(k ↦ B((n, a)⁺ᵏ), k ↦ b((n, a)⁺ᵏ))`;
  section 32, Colimits of diagrams (c).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/SyntheticHomotopy/Diagram.v` | wrong result or page | Coq-HoTT at `fd312335`, `Diagrams/Diagram`, 2026-11-07 | said upstream writes `edge G i j`; upstream writes `G i j` (lines 17, 32, 48). Header corrected |
| `theories/SyntheticHomotopy/DiagramEquiv.v` | matches | the same | upstream lines 140–213 |
| `theories/SyntheticHomotopy/DDiagram.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/Cocone.v` | matches | the same | lines 1–90 |
| `theories/SyntheticHomotopy/CoconeFunctor.v` | matches | the same | lines 93–258 |
| `theories/SyntheticHomotopy/DiagramShapes.v` | matches | the same | `Span`, `ParallelPair`, `Sequence`; the graphs are Quince's, as the ledger says |
| `theories/SyntheticHomotopy/EquivGroupoid.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/RelEquiv.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/Functorish.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/Retract.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/PreIdempotent.v` | matches | Coq-HoTT at `fd312335`, `Idempotents`, lines 134–249 | upstream's statements; ledger note 278 said `Truncations/Constant` was still imported, and now names Quince's `ConditionallyConstant` and the kernel's `Basics/Decidable` |
| `theories/SyntheticHomotopy/QuasiIdempotent.v` | source unread | Coq-HoTT at `fd312335`, `Idempotents`, lines 251–349; Lurie, *Higher Algebra*, author's version of September 18, 2017, section 7.3.5 | upstream's statements; the cited Lemma 7.3.5.14 of *Higher Algebra* is not in the 2017 version (7.3.5 ends at 7.3.5.13) and the lemma meant was not found; header and the backlog line of 2026-10-23 say so |
| `theories/SyntheticHomotopy/SplitIdempotent.v` | matches | Coq-HoTT at `fd312335`, `Idempotents`, lines 351–514 | upstream's statements |
| `theories/SyntheticHomotopy/SplitRetract.v` | matches | the same, lines 516–666 | upstream's statements |
| `theories/SyntheticHomotopy/CoherentIdempotent.v` | matches | Coq-HoTT at `fd312335`, `Idempotents`, lines 668–845; Lurie, *Higher Topos Theory*, author's version of April 9, 2017, Corollaries 4.4.5.7 and 4.4.5.14, pp. 305 and 307, rendered | upstream's statements and citation; the header now gives the version and page, and names the idempotent split (`splitting_retractof_isqidem f`) where it said "the first" |
| `theories/SyntheticHomotopy/Colimit.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 1–200 |
| `theories/SyntheticHomotopy/ColimitConcreteFunctor.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 201–280 |
| `theories/SyntheticHomotopy/ColimitFunctor.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 282–425 |
| `theories/SyntheticHomotopy/ColimitCoequalizer.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | upstream's statements |
| `theories/SyntheticHomotopy/ColimitPushout.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 1–151 |
| `theories/SyntheticHomotopy/ColimitPushoutEquiv.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 152–234 |
| `theories/SyntheticHomotopy/ColimitSigma.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | `Colimit_Sigma`, `Colimit_Prod` |
| `theories/SyntheticHomotopy/ColimitFlatteningFamily.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Colimit_Flattening`; the HoTT Book, first edition, section 6.12, p. 213 | lines 1–83 for 1–79: lines 81 and 83 are ported in `ColimitFlattening`. Header and ledger corrected; the HoTT Book's 6.12 is the flattening lemma |
| `theories/SyntheticHomotopy/ColimitFlattening.v` | wrong result or page | the same | lines 84–233 for 81–233; header and ledger corrected |
| `theories/SyntheticHomotopy/ColimitPushoutFlattening.v` | matches | Coq-HoTT at `fd312335`, `Colimits/Colimit_Pushout_Flattening` | upstream's `PO_flattening` |
| `theories/SyntheticHomotopy/TypeFamKanExt.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/InjectiveTypes/TypeFamKanExt`, lines 1–141; Escardó, arXiv 1903.01211v4, section 4 | upstream's statements, upstream's section 4 of Escardó; the header sent the units and counits, which are here, to `TypeFamKanExtUniv`, and now does not |
| `theories/SyntheticHomotopy/TypeFamKanExtUniv.v` | matches | the same | lines 143–239 |
| `theories/SyntheticHomotopy/TypeFamKanExtEmbed.v` | matches | the same | lines 241–326 |
| `theories/SyntheticHomotopy/InjectiveTypes.v` | matches | the same | `InjectiveTypes`, lines 1–133 |
| `theories/SyntheticHomotopy/AlgebraicFlabby.v` | matches | the same | lines 134–296; ledger note 284 named upstream modules as imported, and now names Quince's |
| `theories/SyntheticHomotopy/InjectiveMerely.v` | matches | the same | lines 297–437 |
| `theories/SyntheticHomotopy/JoinCore.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Join/Core` | lines 1–172 for 1–173 (`Join_rec_beta_zigzag` ends at 173); header and ledger (147) corrected |
| `theories/SyntheticHomotopy/JoinRecData.v` | wrong result or page | the same | lines 173–296 for 175–294; header and ledger (96) corrected |
| `theories/SyntheticHomotopy/JoinRecGpd.v` | wrong result or page | the same | lines 297–450 for 296–448 (450 is the next part's heading); header, ledger and map row Join core (a) corrected |
| `theories/SyntheticHomotopy/TriJoinInd.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/TriJoin` | upstream's statements; map row Joins (a) gave the module's 889 total lines, now its 789 non-blank |
| `theories/SyntheticHomotopy/TriJoinRec.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinRecPath.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinPrism.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinRecGpd.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinRecNat.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinFunctor.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinFunctorJoin.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/Smash.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Smash` | lines 1–221 for 1–218 (220 heads the next part); header and ledger (184) corrected |
| `theories/SyntheticHomotopy/SmashFunctor.v` | overstated, reworded | the same, lines 220–372 | said "functoriality and symmetry"; the symmetry is `SmashSym`. Header reworded; range and ledger (143) corrected |
| `theories/SyntheticHomotopy/SmashSym.v` | matches | the same, lines 373–439 | upstream's statements |
| `theories/SyntheticHomotopy/Wedge.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Wedge` | lines 1–204 for 1–201; header and ledger (173) corrected; ledger note 301 named `Homotopy/Suspension` as imported, now Quince's |
| `theories/SyntheticHomotopy/FamilyWedge.v` | wrong result or page | the same | lines 205–274 for 203–275 (`fwedge_incl` ends at 275); header and ledger (67) corrected |
| `theories/SyntheticHomotopy/WedgePinch.v` | wrong result or page | the same | lines 275–389 for 277–387; header and ledger (104) corrected |
| `theories/SyntheticHomotopy/WedgeConnected.v` | overstated, reworded | the same, lines 389–454 | the header said a section on the axes extends to the product; `extension_wedge_incl`, as upstream, takes the section `f` on the product and its agreement on the axes. Header reworded; range and ledger (63) corrected |
| `theories/SyntheticHomotopy/HSpace.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Core`, lines 1–116 | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceHomotopy.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Core`, lines 117–193; Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1, Lemma 2.6, p. 5, rendered: an H-space satisfies its (3) | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceCoherent.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Coherent` | upstream's statements |
| `theories/SyntheticHomotopy/HSpacePointwise.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Pointwise` | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceS1.v` | matches | Coq-HoTT at `fd312335`, `HSpaceS1` | upstream's statements |
| `theories/SyntheticHomotopy/PointedSection.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pSect` | upstream's statements |
| `theories/SyntheticHomotopy/EvaluationFibration.v` | matches | Coq-HoTT at `fd312335`, `HSpace/EvaluationFibration` | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceModuli.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Moduli`, lines 1–137; arXiv 2301.02636v1, Definition 2.1 and Theorem 2.27, p. 9, rendered: its H-spaces are coherent, and the smash–hom step is not stated here, as the header says | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceUpgrade.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Moduli`, lines 138–226 | upstream's statements |
| `theories/SyntheticHomotopy/FunextVarieties.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/Core`, `FunextVarieties` | upstream's statements |
| `theories/SyntheticHomotopy/ImpredicativeTruncation.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/ImpredicativeTruncation` | upstream's statements |
| `theories/SyntheticHomotopy/UnivalenceVarieties.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/UnivalenceVarieties` | upstream's statements |
| `theories/SyntheticHomotopy/UnivalenceImpliesFunext.v` | differs, says so | Coq-HoTT at `fd312335`, `Metatheory/UnivalenceImpliesFunext` | univalence an explicit argument, as ledger note 287 said; the header now says so too |
| `theories/SyntheticHomotopy/FunextFromInterval.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/IntervalImpliesFunext`, `TruncImpliesFunext` | upstream's statements; a comma made `Trunc (-1) Bool` read as the suspension of the unit type, now "or" |
| `theories/Numbers/Pos.v` | wrong result or page | Coq-HoTT at `fd312335`, `Spaces/Pos/Core`, 2026-11-07 | the header said lines 1–120, cutting `decpaths_pos` (ends at 121) and leaving out `ishset_pos` (124), both ported; the ledger's 1–125 was right. Header corrected |
| `theories/Numbers/PosOps.v` | differs, says so | the same | `pos_pow`, as header, docstring and ledger say |
| `theories/Numbers/PosNumerals.v` | matches | the same | upstream lines 299–427 |
| `theories/Numbers/PosLaws.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Pos/Spec` | upstream's statements |
| `theories/Numbers/PosMult.v` | differs, says so | the same | the renaming the header names |
| `theories/Numbers/BinInt.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/BinInt/Core` | constructors renamed, as the header says |
| `theories/Numbers/BinIntOps.v` | differs, says so | the same | constructors and `ibnint_` renamed, as the header says |
| `theories/Numbers/BinIntLaws.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/BinInt/Spec`, lines 1–162 | claimed negation an involution, which is `BinIntOps`' `binint_negation_negation`; this file proves it injective. Header reworded |
| `theories/Numbers/BinIntPosSub.v` | matches | the same, lines 163–275 | upstream's statements |
| `theories/Numbers/BinIntAssoc.v` | matches | the same, lines 276–458 | upstream's statements |
| `theories/Numbers/BinIntRing.v` | matches | none | original, as the header says; cites no numbered result |
| `theories/Combinatorics/CantorSpace.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Cantor` | upstream's statements |
| `theories/Numbers/SurrealNegation.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/No/Negation`; the HoTT Book, first edition, section 11.6, p. 409, text | `Goal` as an Example, as the header says |
| `theories/Numbers/SurrealPlusInner.v` | matches | Coq-HoTT at `fd312335`, `Spaces/No/Addition`, lines 1–152; the HoTT Book, section 11.6, text | upstream's statements; the header said upstream's `Addition` follows section 11.6, which `No/Core` says of itself; reworded |
| `theories/Numbers/SurrealAddition.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/No/Addition` | renaming and the split section, as the header says |
| `theories/Numbers/SurrealAdditionLaws.v` | differs, says so | the same | the renaming and moved notation, as the header says |
| `theories/SyntheticHomotopy/Nullification.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Nullification` | upstream's statements |
| `theories/SyntheticHomotopy/NotNotModality.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Notnot`; the HoTT Book, first edition, Exercise 7.12, text | the exercise's modality |
| `theories/SyntheticHomotopy/SeparatedTypes.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Separated`, lines 1–149; Christensen, Opie, Rijke and Scoccola, arXiv 1807.04155v4, Lemma 2.15 and Remark 2.16, pp. 8–9, p. 9 rendered | each docstring's part of Remark 2.16; (2)'s subtypes are the embeddings |
| `theories/SyntheticHomotopy/SeparatedReflection.v` | matches | the same, lines 150–213; Lemmas 2.17, 2.19, 2.21 and Propositions 2.18, 2.22, pp. 9–10 | the numbers as the paper's; Lemma 2.19 not ported, as the header says. Upstream's "using Lemma 2.18" (line 231, not ported) means Proposition 2.18 |
| `theories/Hierarchy/UniverseLevel.v` | matches | Coq-HoTT at `fd312335`, `Universes/UniverseLevel` | upstream's statements |
| `theories/Hierarchy/Smallness.v` | wrong result or page | Coq-HoTT at `fd312335`, `Universes/Smallness`; Christensen, arXiv 2109.06670v3, Lemma 2.3, p. 4, and Remark 2.9, p. 5, text | the header said every `(n+1)`-truncated type is `n`-locally small; `islocallysmall_trunc`'s index `trunc_index_to_nat n` is `n+2`, as upstream and Lemma 2.3 say. Header corrected |
| `theories/Hierarchy/DProp.v` | matches | Coq-HoTT at `fd312335`, `Universes/DProp`, lines 1–143 | upstream's statements |
| `theories/Hierarchy/DPropOps.v` | matches | the same, lines 144–318 | upstream's statements |
| `theories/Hierarchy/ConditionallyConstant.v` | matches | Coq-HoTT at `fd312335`, `Truncations/Constant`, lines 1–138; Kraus, Escardó, Coquand and Altenkirch, arXiv 1610.03346v2, Lemma 4.1, p. 12, Corollary 4.4 and Theorem 4.5, p. 14, text | the numbers and pages as cited |
| `theories/Hierarchy/MerelyRecHSet.v` | matches | Coq-HoTT at `fd312335`, `Truncations/Constant`, lines 139–end | upstream's statements |
| `theories/SyntheticHomotopy/Spectrum.v` | matches | Coq-HoTT at `fd312335`, `Spectra/Spectrum` | upstream's statements; ledger note 309 said `pTrunc` was still imported, and now names Quince's |
| `theories/Hierarchy/PointedFiber.v` | differs, says so | Coq-HoTT at `fd312335`, `Pointed/pFiber`, lines 1–19, 59–121 | `<~>*` for `$<~>`, as header and ledger say |
| `theories/Hierarchy/PointedModality.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pModality` | upstream's statements |
| `theories/SyntheticHomotopy/PointedFiberLoops.v` | differs, says so | Coq-HoTT at `fd312335`, `Pointed/pFiber`, lines 20–58, 122–end | the `fmap` renamings; the ledger row placed `pequiv_ploops_fun` in LoopsFunctor and now here |
| `theories/Hierarchy/Suspension.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Suspension`, lines 1–191 | upstream's statements |
| `theories/SyntheticHomotopy/SuspensionFunctor.v` | wrong result or page | the same, lines 192–270, 540–588 | lines 192–271 for 192–270 (271 opens the universal property, (b2)'s), and 272–539 for 271–539; the count 110 for 106, the WildCat instances being five lines, not two. Header, ledger and note 320 corrected |
| `theories/SyntheticHomotopy/SuspensionNeg.v` | matches | the same, lines 589–end | upstream's statements |
| `theories/SyntheticHomotopy/SuccessorStructure.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/SuccessorStructure`, lines 1–110 | upstream's statements |
| `theories/SyntheticHomotopy/SuccessorWild.v` | differs, says so | the same, lines 111–end | upstream's WildCat instances as Quince's `Hom`, `CatId`, `CatComp`; the header now names each |
| `theories/SyntheticHomotopy/IdentityModality.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Modalities/Identity` | sent purely exact sequences to `ExactSequence`; they are `FiberSequence`'s, and the connected-map remark is stated nowhere. Header reworded |
| `theories/SyntheticHomotopy/ExactComplex.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/ExactSequence`, lines 1–134 | the `fmap` renamings, as the header says |
| `theories/SyntheticHomotopy/ConnectingMap.v` | wrong result or page | the same, lines 444–617 | lines 444–613 cut `pfiber2_loops_pfib2` (594–617); the kernel lemmas of `square_pequiv_inverse` were swapped (`moveR_pequiv_Vf`, `moveL_pequiv_fV`). Header and ledger (161) corrected |
| `theories/SyntheticHomotopy/LongExactSequence.v` | wrong result or page | the same, lines 619–689 | header 615–689, ledger 614–689; both corrected to 619–689 (61) |
| `theories/Numbers/NatArithmetic.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/Nat/Arithmetic`, lines 1–172, 224–252 | four lemmas covered by the kernel, as the map row says |
| `theories/Numbers/NatClimb.v` | matches | the same, lines 173–223, 253–287 | upstream's statements |
| `theories/Numbers/NatPaths.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Paths` | upstream's statements |
| `theories/Combinatorics/Factorial.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Factorial` | upstream's statements; ledger note 328 named the kernel's `Spaces/Nat/Division`, now Quince's `NatDivision` |
| `theories/Combinatorics/NatDivides.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Division`, lines 10–165 | upstream's statements |
| `theories/Combinatorics/NatDivMod.v` | matches | the same, lines 166–342 | upstream's statements |
| `theories/Combinatorics/NatDivModLaws.v` | matches | the same, lines 343–505 | upstream's statements; ledger note 329 now says two cuts are at declarations, not section breaks |
| `theories/Combinatorics/NatDivModCancel.v` | matches | the same, lines 506–677 | upstream's statements |
| `theories/Combinatorics/NatGcd.v` | matches | the same, lines 678–856 | upstream's statements |
| `theories/Combinatorics/NatBezoutLcm.v` | matches | the same, lines 857–1043 | upstream's statements |
| `theories/Combinatorics/NatPrime.v` | matches | the same, lines 1044–1205 | upstream's statements |
| `theories/Combinatorics/NatComposite.v` | matches | the same, lines 1206–1341 | upstream's statements; the header said "above 1" where `prime_factorization` takes any positive number; reworded |
| `theories/Combinatorics/NatDivision.v` | matches | none | a facade |
| `theories/Hierarchy/FinTranspose.v` | matches | the same, lines 127–243 | upstream's statements |
| `theories/Hierarchy/FinEquiv.v` | matches | the same, lines 244–368 | upstream's statements |
| `theories/Hierarchy/FinSegments.v` | matches | the same, lines 369–439 | upstream's statements; two docstrings copied from upstream named `fsucc` for `fin_nat` and "hProps" for decidable types; corrected |
| `theories/Hierarchy/FinNat.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/FinNat` | upstream's statements |
| `theories/Hierarchy/FinInduction.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/FinInduction` | upstream's statements |
| `theories/Hierarchy/FinSeq.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/FinSeq` | upstream's statements; a docstring copied from upstream put `fscons`' element at the end, where it is at the front; corrected |
| `theories/Hierarchy/ListPaths.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Paths` | upstream's statements |
| `theories/Hierarchy/ListLength.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Theory`, lines 1–241 | upstream's statements |
| `theories/Hierarchy/ListReverse.v` | matches | Coq-HoTT at `fd312335`, the same, lines 242–328 | upstream's statements |
| `theories/Hierarchy/ListNth.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/List/Theory`, lines 329–557 | claimed `head` and `tail`, which have no lemmas here; header reworded |
| `theories/Hierarchy/ListRemove.v` | overstated, reworded | the same, lines 558–826 | claimed the interaction with `nth`, absent here; header reworded |
| `theories/Hierarchy/ListSeq.v` | matches | the same, lines 827–1022 | upstream's statements |
| `theories/Hierarchy/ListForall.v` | overstated, reworded | the same, lines 1023–1294 | claimed `for_all` on concatenations, absent here; header reworded |
| `theories/Algebra/AbSES.v` | wrong result or page | Coq-HoTT at `fd312335`, `AbSES.Core` lines 22–76, 148–184, 2026-11-07 | ledger range ended at `iscomplex_abses` (line 56) but the file ports `ispointed_abses` (61); corrected. Statements match, the differences named |
| `theories/OrderTheory/Choice.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 242: `AxiomOfChoice` a hypothesis, the class not ported |
| `theories/SyntheticHomotopy/CayleyDickson.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; Buchholtz and Rijke, arXiv:1610.01134, the definitions in the LaTeX source, 2026-11-08 | paper's imaginaroid law is `x x* = 1`, upstream's and this file's `x* x = 1`; the header now says so |
| `theories/SyntheticHomotopy/CayleyDicksonJoin.v` | matches | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; Buchholtz and Rijke, Definition (imaginaroid H-space), LaTeX, 2026-11-08 | associativity a hypothesis as in the paper and noted in the ledger |
| `theories/Hierarchy/ObjectClassifier.v` | differs, says so | the HoTT Book, first edition, Theorems 4.8.3 and 4.8.4, pp. 144–145, library PDF, rendered 2026-11-11 | 4.8.3 as `equiv_sigma_fibration`, its inverse direction; 4.8.4 stated for a family `P`, the case `f = pr₁`, as the header says |
| `theories/Hierarchy/PointedTrunc.v` | wrong result or page | Buchholtz, van Doorn and Rijke, arXiv 1802.04315v1, Theorem 3, p. 9, rendered 2026-11-11 | cited "Theorem 4.2", upstream's comment's number, with no version; v1 numbers it Theorem 3, in section 4.1. Header, docstring and ledger note 319 now give it; the statement matches, `n` one lower allowed, as the docstring says |
| `theories/Hierarchy/Projective.v` | overstated, reworded | the HoTT Book, first edition, Exercises 7.8 and 7.9, p. 256, rendered 2026-11-11 | `projective_cover_AC` is 7.9 at `n = oo` only (any type under `AC_(oo,-1)`), cited as 7.9; header, docstring and note 332 now say so; remainder Projective types (b) |
| `theories/Hierarchy/Rigid.v` | differs, says so | Booij, Escardó, Lumsdaine and Shulman, arXiv 1701.05617v2, p. 10 (rigid types) and the proof of Theorem 13, p. 11, text 2026-11-11 | rigid by automorphisms, the paper's contractible `BAut` under univalence, named; `baut_prod_rigid_equiv` is the proof's first step, as cited |
| `theories/Hierarchy/UniverseAutomorphisms.v` | overstated, reworded | the same, Theorems 11, 12 and 13, pp. 10–11, text 2026-11-11 | named the automorphism `equiv_swap_prod_rigid` as Theorem 13, whose conclusion the file does not state; now named as `equiv_swap_types_swaps` at `X * A` and `X * B`, and Theorem 12 under univalence; note 308 |
| `theories/Hierarchy/UniverseAutomorphismsLEM.v` | overstated, reworded | the same, Lemma 14, Corollary 17, p. 12, Lemma 18, Theorem 20 and Corollary 21, p. 13, Corollary 22, p. 14, text 2026-11-11 | Corollary 17 assumes propositional extensionality and concludes double negation elimination; the file assumes univalence and concludes excluded middle; header and note 308 now say so; 18, 20 and 21 match; remainder Universes (b2) |
| `theories/OrderTheory/Cardinal.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/Card.v` (lines 1-147); HoTT Book, first edition, section 10.2, Definition 10.2.1 to Corollary 10.2.13, pp. 352-355, rendered, 2026-11-12 | cited chapter 10; now section 10.2, Definitions 10.2.1-10.2.7, Lemmas 10.2.4, 10.2.6, 10.2.8, and 10.2.9-10.2.13 not here; the ledger row named Quince's `ispreorder_card` for upstream's `preorder_card`; remainder row Finite types (b2) |
| `theories/OrderTheory/Injection.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Card.v` (lines 148-194), 2026-11-12 | `InjectsInto_trans`, named |
| `theories/Algebra/FreeInt.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/FreeInt.v` (71 lines), 2026-11-13 | upstream's `Z1_commutative` and `ab_Z1` assume `Funext`, and `Z1_to_Z` being an isomorphism is a TODO there (line 71); the file proves the isomorphism and drops `Funext`, as the header says; `equiv_Z1_hom`, `Z1_mul_nat` and `ab_Z1_projective` are `AbIntHom`'s; no remainder |
| `theories/Combinatorics/FiniteType.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/Finite.v`, lines 1–147 (122 non-blank), 2026-11-13 | seventeen statements upstream's, word for word; `finite_finnat` is named as Quince's addition |
| `theories/Combinatorics/FiniteDecidable.v` | matches | the same, lines 148–232 (74 non-blank) | seven statements upstream's |
| `theories/Hierarchy/BAut.v` | matches | Coq-HoTT at `fd312335`, `Universes/BAut.v`, lines 1–97 (78 non-blank), 2026-11-13 | ten statements upstream's |
| `theories/Hierarchy/BAutClassifying.v` | matches | the same, lines 229–293 (section `ClassifyingMaps`) | seven statements upstream's |
| `theories/Hierarchy/PointedMap.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pMap.v`, lines 1–97 (85 non-blank), 2026-11-13 | the nine declarations the ledger row lists, upstream's |
| `theories/Hierarchy/UniqueChoice.v` | matches | Coq-HoTT at `fd312335`, `HIT/unique_choice.v` (27 non-blank), 2026-11-13 | six statements upstream's, with binder types written out |
| `theories/SyntheticHomotopy/BAutBool.v` | matches | Coq-HoTT at `fd312335`, `Spaces/BAut/Bool.v`, lines 1–208 (181 non-blank), 2026-11-13 | eighteen statements upstream's; the header said lines 1-209, line 209 being `BAutBoolPairing`'s heading, and now says 1–208, as the ledger row does |
| `theories/SyntheticHomotopy/BlakersMasseyGBM.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/BlakersMassey.v`, lines 1–524 (439 non-blank), 2026-11-13 | 47 statements upstream's, `code` renamed `bm_code` as the ledger row says; ABFJ (arXiv 1703.09050v1) and HFLL (arXiv 1605.03227v1) are credited as upstream's guides, with no numbered result cited |
| `theories/SyntheticHomotopy/ClosedModality.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Closed.v` (92 non-blank); the HoTT Book, first edition (current online build), Exercise 7.13(ii), p. 256, rendered, 2026-11-13 | six statements upstream's; `Cl` is the exercise's `X ↦ P * X` (`O_reflector_closed`), lex under the Book's univalence; page added |
| `theories/SyntheticHomotopy/CoeqUnivProp.v` | matches | Coq-HoTT at `fd312335`, `Colimits/CoeqUnivProp.v`, lines 1–117, 2026-11-13 | nine statements upstream's, composition diagrammatic as the header says |
| `theories/SyntheticHomotopy/Cone.v` | matches | Coq-HoTT at `fd312335`, `Diagrams/Cone.v`, lines 1–95 | upstream's statements over `PreGraph`; upstream's `path_cocone_naive` is `path_cone_naive` |
| `theories/SyntheticHomotopy/ImpredNatGraph.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/Nat.v`, lines 1–193 and 387–457 (229 non-blank) | 27 statements upstream's; local `Ha`, `Hb` named `graph_succ_equiv_inl`, `graph_succ_equiv_inr'`; the unused `PropResizing` not assumed |
| `theories/SyntheticHomotopy/InjectiveSigma.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/InjectiveTypes/InjectiveSigma.v` (155 non-blank); Escardó, arXiv 1903.01211v4, section 7, Definition 22 and item 23, p. 16, rendered, 2026-11-13 | statements upstream's; the subuniverse lemmas assume closure under proposition-indexed sums or products where item 23 assumes closure under subsingletons and under sums or products, and conclude flabbiness only (injectivity is `alg_flab_alg_inj`); now named. No remainder |
| `theories/SyntheticHomotopy/Interval.v` | matches | Coq-HoTT at `fd312335`, `HIT/Interval.v` (37 non-blank) | upstream's statements, the interval `Susp Unit` and `interval_ind_beta_seg` a theorem, as the ledger says |
| `theories/SyntheticHomotopy/JoinPaths.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/Core.v`, lines 451–573 (99 non-blank) | upstream's text, word for word, without its section |
| `theories/SyntheticHomotopy/JoinTwist.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/JoinAssoc.v`, lines 1–148 and 176–216 (167 non-blank) | fifteen statements upstream's, composition diagrammatic as the header says; `twijoin_twist_check2` spelled `trijoin_twist_check2` |
| `theories/SyntheticHomotopy/LexModality.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Modalities/Lex.v`, lines 1–206 (177 non-blank); Rijke, Shulman and Spitters, arXiv 1706.07526v6, Theorem 3.1, pp. 44–45, Corollary 3.9, p. 47, Theorem 3.11, p. 48, rendered, 2026-11-13 | the header claimed Corollary 3.9 for `n`-truncated maps and the docstring all of Theorem 3.1; the file proves items (i), (iii), (iv), (vi)–(xiii) from lexness, (xi) as left cancellation, and Corollary 3.9 for `n`-types; remainder Modalities (b2) |
| `theories/SyntheticHomotopy/PointedSusp.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pSusp.v`, lines 1–197; the HoTT Book, first edition (current online build), Lemma 6.5.4, p. 193, and Theorem 8.6.4, p. 287, rendered, 2026-11-13 | ten statements upstream's, `fmap` written `psusp_fun` and `ploops_fun` as the header says; upstream's book-module `loop_susp_adjoint_nat_r` is commented out; `loop_susp_adjoint_book` is 6.5.4, `conn_map_loop_susp_unit` 8.6.4 at `n+1`; pages added |
| `theories/SyntheticHomotopy/PointedTruncLoops.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pTrunc.v`, lines 102–159, 2026-11-13 | six statements upstream's, `fmap loops` written `ploops_fun` |
| `theories/SyntheticHomotopy/PropTruncColimit.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/PropTrunc.v`, 2026-11-13 | five statements upstream's; `equiv_proptrunc_merely` original, as the header says |
| `theories/SyntheticHomotopy/SequentialColimit.v` | differs, says so | Coq-HoTT at `fd312335`, `Colimits/Sequential.v`, lines 1–123 and 247–264; Sojakova, van Doorn and Rijke, LICS '20, the authors' PDF, Lemma 3.3, p. 4, and Corollary 7.7, p. 12, rendered, 2026-11-13 | nine statements upstream's (`n.+1` spelled `S n`); Lemma 3.3 concludes `F₁ = F₂`, `seq_colimit_uniq` the homotopy without `Funext`, now named in the header, docstring and note 282; `contr_colim_contr_seq` is 7.7(1) at `k = −2`. No remainder: the path follows under `Funext` |
| `theories/SyntheticHomotopy/SetCone.v` | matches | Coq-HoTT at `fd312335`, `HIT/SetCone.v`, 2026-11-13 | three statements upstream's |
| `theories/SyntheticHomotopy/Spheres.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Spheres.v`, lines 1–62, 74–119 and 245–293, 2026-11-13 | nineteen statements upstream's; `pmap_from_bool` (line 64) and the `TwoSphere` part are elsewhere, as the header says |
| `theories/SyntheticHomotopy/SuspensionUnivProp.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Suspension.v`, section `UnivProp`, lines 272–336, 2026-11-13 | five statements upstream's, `issurjinj_Susp_ind_inv` an instance; `equiv_0gpd_Susp_ind` new, as the ledger row says |
| `theories/SyntheticHomotopy/SyllepsisNatConcat.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Syllepsis.v`, lines 529–724, 2026-11-13 | four statements upstream's |
| `theories/SyntheticHomotopy/TorusCircles.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Torus/TorusEquivCircles.v`, 2026-11-13 | nine statements upstream's |
| `theories/Combinatorics/FiniteClosure.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/Finite.v`, lines 233–391 (140 non-blank), 2026-11-13 | eight statements upstream's; upstream's three `Goal … Abort` checks are Examples |
| `theories/Combinatorics/FiniteSigma.v` | matches | the same, lines 392–493 (86 non-blank) | ten statements upstream's |
| `theories/Combinatorics/FiniteSubset.v` | matches | the same, lines 494–629 (126 non-blank) | five statements upstream's, in upstream's section context |
| `theories/Combinatorics/FiniteInjSurj.v` | matches | the same, lines 630–755 (118 non-blank) | four statements upstream's, with `Funext` and `Finite@{_ Set _} X` as upstream |
| `theories/Hierarchy/BAutCenter.v` | matches | Coq-HoTT at `fd312335`, `Universes/BAut.v`, lines 98–228 (122 non-blank), 2026-11-13 | five statements upstream's |
| `theories/Hierarchy/PointedForallFunctor.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pMap.v`, lines 98–218 (108 non-blank), 2026-11-13 | thirteen statements upstream's, word for word |
| `theories/SyntheticHomotopy/BAutBoolPairing.v` | matches | Coq-HoTT at `fd312335`, `Spaces/BAut/Bool.v`, lines 209–368 (147 non-blank), 2026-11-13 | eleven statements upstream's; the notation outside the section, as the header says |
| `theories/SyntheticHomotopy/BAutBoolAut.v` | wrong result or page | the same, lines 369–443 (64 non-blank) | five statements upstream's; the header said lines 370-441, and now says 369–443, as the ledger row does; its sentence on `BAutBoolIncoherent` now says what that file proves |
| `theories/SyntheticHomotopy/BAutBoolIncoherent.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/BAut/Bool/IncoherentIdempotent.v` (45 non-blank), 2026-11-13 | three statements upstream's; the header called the 2-central element an incoherent witness, where the file, as upstream's closing comment says, proves only that not every witness is coherent; header and map row reworded. No remainder: upstream does not prove it either |
| `theories/SyntheticHomotopy/BAutCantor.v` | matches | Coq-HoTT at `fd312335`, `Spaces/BAut/Cantor.v`, lines 1–190 (164 non-blank), 2026-11-13 | nineteen statements upstream's; `Spaces.Cantor` is `Combinatorics/CantorSpace`, as the header says; "does not split" is upstream's heading, the file proving not quasi-idempotent |
| `theories/SyntheticHomotopy/BlakersMassey.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/BlakersMassey.v`, lines 525–634 (101 non-blank), 2026-11-13 | seven statements upstream's, `freudenthal` among them |
| `theories/SyntheticHomotopy/CoeqUnivPropNat.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/CoeqUnivProp.v`, lines 119–228 (100 non-blank), 2026-11-13 | nine statements upstream's, `isgraph_Coeq_ind_data_total` renamed `hom_Coeq_ind_data_total`; the ledger row gave lines 118–228, line 118 being blank, and 204 lines, the whole module's count; now 119–228 and 100 |
| `theories/SyntheticHomotopy/CofiberConnectivity.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Cofiber.v`, lines 61–162 (90 non-blank), 2026-11-13 | eight statements upstream's |
| `theories/SyntheticHomotopy/ConeFunctor.v` | wrong result or page | Coq-HoTT at `fd312335`, `Diagrams/Cone.v`, lines 92–246 (133 non-blank), 2026-11-13 | ten statements upstream's, the swapped `IsEquiv` names as the header says; header and ledger row gave lines 97–247, both blank lines, for section `FunctorialityCone`'s 92–246, and the ledger 247 lines, the module's raw count; now 92–246 and 133 |
| `theories/SyntheticHomotopy/ConstantDiagram.v` | matches | Coq-HoTT at `fd312335`, `Diagrams/ConstantDiagram.v`, lines 1–71 (61 non-blank), 2026-11-13 | six statements upstream's |
| `theories/SyntheticHomotopy/CoreflectiveSubuniverse.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Modalities/CoreflectiveSubuniverse.v`, lines 1–141 (118 non-blank), 2026-11-13 | eleven statements upstream's; the header said the co-open and open subuniverses are equivalent, where the file proves, as upstream does, `Op U (X * U) <~> Op U X`, which upstream's comment calls a concise form of that equivalence; header reworded, and now names the commit, lines and contributors. No remainder: upstream builds no more |
| `theories/SyntheticHomotopy/Cover.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Homotopy/Cover.v`, lines 1–103 (82 non-blank), 2026-11-13 | thirteen statements upstream's and the added `pfunctor_O_pcover_gen`; the map row said covering spaces, where the file builds `O`-connected covers and path components; reworded |
| `theories/SyntheticHomotopy/EncodeDecode.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/EncodeDecode.v`, lines 8–65 (55 non-blank), 2026-11-13 | four statements upstream's; the HoTT Book's section 8.1.4, credited for the method, was not reread |
| `theories/SyntheticHomotopy/Equalizer.v` | matches | Coq-HoTT at `fd312335`, `Limits/Equalizer.v`, lines 1–31 (27 non-blank), 2026-11-13 | three statements upstream's; the header's line 32 is the file's empty last line |
| `theories/SyntheticHomotopy/FibSequence.v` | matches | Coq-HoTT at `fd312335`, `Colimits/Sequential.v`, lines 266–370 (91 non-blank), 2026-11-13 | twelve statements upstream's, the local `Delta`, `Delta_proj` public as `sig_path_coe`, `sig_path_coe_proj` as the ledger row says; the paper's numbered results as upstream's comments give them |
| `theories/SyntheticHomotopy/FractureOpenClosed.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Fracture.v`, lines 156–212 (51 non-blank), 2026-11-13 | four statements upstream's and two original Examples, as the ledger row says |
| `theories/SyntheticHomotopy/FractureTheorem.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Fracture.v`, lines 1–154 (130 non-blank), 2026-11-13 | eleven statements upstream's; the header's line 155 is blank |
| `theories/SyntheticHomotopy/FreeIntQuotient.v` | overstated, reworded | Coq-HoTT at `fd312335`, `HIT/FreeIntQuotient.v`, lines 7–101 (87 non-blank), 2026-11-13 | one statement upstream's, `isset_RmodZ`; the header said the set-quotient of the action needs no 0-truncation, which upstream leaves as a TODO (line 99) and neither proves; header and map row reworded. No remainder: upstream proves no more |
| `theories/SyntheticHomotopy/ImpredNat.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/Nat.v`, lines 194–386 (173 non-blank), 2026-11-13 | nineteen statements upstream's and two Examples; the module's introduction gives the topos remark; lines 194 and 386 are blank, the five files partitioning the module |
| `theories/SyntheticHomotopy/ImpredNatAdd.v` | wrong result or page | Coq-HoTT at `fd312335`, `Metatheory/Nat.v`, lines 458–546 (76 non-blank), 2026-11-13 | eleven statements upstream's and two Examples; the ledger row gave 77 lines, and `ImpredNatOrder`'s 188 for 189, the pair's sum right; now 76 |
| `theories/SyntheticHomotopy/ImpredNatOrder.v` | wrong result or page | Coq-HoTT at `fd312335`, `Metatheory/Nat.v`, lines 547–760 (189 non-blank), 2026-11-13 | twenty-four statements upstream's; the ledger row gave 188 lines; now 189 |
| `theories/SyntheticHomotopy/ImpredNatRec.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/Nat.v`, lines 761–1088 (305 non-blank), 2026-11-13 | twenty-two statements upstream's and one Example; `contr_NRec` is the universal property the header names |
| `theories/SyntheticHomotopy/JoinAssoc.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/JoinAssoc.v`, lines 149–175 and 217–311 (106 non-blank), 2026-11-13 | upstream's statements, `Join` as `JoinT`, and one Example; lines 175 and 311 are blank |
| `theories/SyntheticHomotopy/JoinEmpty.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/Core.v`, lines 901–998 (82 non-blank), 2026-11-13 | upstream's statements, `Join` as `JoinT`, and five Examples |
| `theories/SyntheticHomotopy/JoinFunctor.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/Core.v`, lines 574–676 (91 non-blank), 2026-11-13 | upstream's statements, `Join` as `JoinT`; the uncurried functor instances the ledger names, and two Examples |
| `theories/SyntheticHomotopy/JoinHexagon.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/JoinAssoc.v`, lines 312–435 (118 non-blank), 2026-11-13 | five statements upstream's and one Example; the permutations (1,2), (2,3) and order three as upstream's comment gives them |
| `theories/SyntheticHomotopy/JoinSusp.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/JoinSusp.v` (78 non-blank), 2026-11-13 | upstream's statements, `emap Susp` as `equiv_functor_susp` and `psusp X` as `[Susp X, North]`, as the header says |
| `theories/SyntheticHomotopy/JoinSym.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/Core.v`, lines 677–820 (124 non-blank), 2026-11-13 | upstream's statements, composition diagrammatic as the header says, and four Examples |
| `theories/SyntheticHomotopy/JoinTrunc.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/Core.v`, lines 821–900 (72 non-blank), 2026-11-13 | five statements upstream's and two Examples |
| `theories/SyntheticHomotopy/LexCharacterize.v` | differs, says so | Coq-HoTT at `fd312335`, `Modalities/Lex.v`, lines 207–338 (122 non-blank); Rijke, Shulman and Spitters, arXiv 1706.07526v6, Theorem 3.1, pp. 44–45, and Theorem 3.11, p. 48, rendered, 2026-11-13 | seven statements upstream's; items (i), (iii), (iv), (vii), (xi), (xiii) and 3.11 (iii) each imply lexness, as cited, but (xi), 2-out-of-3, is assumed only as left cancellation, now named in header, docstring and ledger row; the other items' implications go to Modalities (b2) |
| `theories/SyntheticHomotopy/LexReflective.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Lex.v`, lines 339–445 (100 non-blank), 2026-11-13 | four statements upstream's and two Examples; Anel, Biedermann, Finster and Joyal, credited as upstream cites them, without a locator, were not read |
| `theories/SyntheticHomotopy/Limit.v` | wrong result or page | Coq-HoTT at `fd312335`, `Limits/Limit.v`, lines 1–189 (150 non-blank), 2026-11-13 | upstream's statements over `PreGraph`, and three Examples; the ledger row gave 189 lines, the raw count; now 150. `Cone`'s row, swept earlier, gave 247 for lines 1–95; now 73 |
| `theories/SyntheticHomotopy/LoopSuspAdjoint.v` | wrong result or page | Coq-HoTT at `fd312335`, `Pointed/pSusp.v`, lines 198–305 (98 non-blank), 2026-11-13 | five statements upstream's with `fmap` as `ploops_fun`, `psusp_fun`; upstream's `is1natural_` and `natequiv_loop_susp_adjoint_r` are `loop_susp_adjoint_nat_r`, as header and ledger say; the ledger row gave 97 lines; now 98 |
| `theories/SyntheticHomotopy/ModalityMeet.v` | differs, says so | Coq-HoTT at `fd312335`, `Modalities/Meet.v`, lines 1–148 (112 non-blank); Rijke, Shulman and Spitters, arXiv 1706.07526v6, Theorem 3.30, p. 55, rendered, 2026-11-13 | nineteen statements upstream's, `Meet`, `Plus` as `MeetRSU`, `PlusRSU`, and two Examples; the header names Theorem 3.30's first sentence as proved and its second as not, now in the ledger row too; remainder Modalities (b3) |
| `theories/SyntheticHomotopy/ModalityMeetLex.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Meet.v`, lines 149–341 (177 non-blank), 2026-11-13 | fourteen statements upstream's and one Example; the hypothesis that plus inverts plus-connected embeddings is upstream's, as the header says |
| `theories/SyntheticHomotopy/OpenModality.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Open.v` (75 non-blank), 2026-11-13 | upstream's statements and two Examples; no other work cited |
| `theories/SyntheticHomotopy/QuotientChoice.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Quotient/Choice.v`, lines 1–168 (145 non-blank), 2026-11-13 | upstream's statements and one Example; the ledger row gave 282 lines, the module's non-blank count, for this file and for `QuotientChoiceInd`; now 145 |
| `theories/SyntheticHomotopy/QuotientChoiceInd.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Quotient/Choice.v`, lines 170–325 (137 non-blank), 2026-11-13 | upstream's statements and two Examples; the ledger row gave 282 lines, the whole module's; now 137 |
| `theories/SyntheticHomotopy/SequentialPaths.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Sequential.v`, lines 579–631 (49 non-blank); Sojakova, van Doorn and Rijke, LICS '20, the authors' PDF, Theorem 7.4, p. 11, and Corollary 7.7, item 1, p. 12, rendered, 2026-11-13 | four statements upstream's and three Examples; Theorem 7.4's two equivalences, the second over `shift_seq` (`A(k + n)` for `A(n + k)`); the docstring gave item 1 for `k ≥ −1`, the instance is every `k ≥ −2`, now said; the ledger row gave 552 lines, the module's; now 49 |
| `theories/SyntheticHomotopy/SequentialShift.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Sequential.v`, lines 125–245 (107 non-blank); Sojakova, van Doorn and Rijke, LICS '20, the authors' PDF, Lemmas 3.6 and 3.7, p. 5, rendered, 2026-11-13 | upstream's statements and five Examples; both equivalences with their action on `ι` and `κ` (`inj`, `glue`), `A(n + k)` indexed `k + n`; the ledger row gave 552 lines; now 107 |
| `theories/SyntheticHomotopy/SequentialSigma.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Sequential.v`, lines 371–578 (179 non-blank); Sojakova, van Doorn and Rijke, LICS '20, the authors' PDF, Theorem 5.1, p. 6, and Lemmas 5.2 to 5.4, pp. 6–7, rendered, 2026-11-13 | upstream's statements and three Examples; Theorem 5.1's equivalence over the projections, Lemma 5.2's point rule by `idpath`, Lemma 5.4 as a homotopy, under `Univalence` as the paper; the ledger row gave 552 lines; now 179. `SequentialColimit`'s and `FibSequence`'s rows, swept earlier, gave 552; now 124 and 91 |
| `theories/SyntheticHomotopy/SetEpi.v` | matches | Coq-HoTT at `fd312335`, `HIT/epi.v` (174 non-blank), 2026-11-13 | upstream's statements and three Examples; no other work cited |
| `theories/SyntheticHomotopy/SetIso.v` | matches | Coq-HoTT at `fd312335`, `HIT/iso.v` (35 non-blank), 2026-11-13 | upstream's statements and three Examples; no other work cited |
| `theories/SyntheticHomotopy/SphereLoops.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Spheres.v`, lines 63–73 and 294–303 (20 non-blank), 2026-11-13 | `pmap_from_bool` and `pmap_from_psphere_iterated_loops` as upstream states them, `emap loops` as `pequiv_ploops_fun`, and two Examples |
| `theories/SyntheticHomotopy/SphereTwo.v` | wrong result or page | Coq-HoTT at `fd312335`, `Spaces/Spheres.v`, lines 120–244 (114 non-blank), 2026-11-13 | upstream's statements and three Examples; the ledger row gave 116 lines; now 114 |
| `theories/SyntheticHomotopy/SuspensionExtendable.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Suspension.v`, lines 451–539 (83 non-blank), 2026-11-13 | upstream's three statements and three Examples; no other work cited |
| `theories/SyntheticHomotopy/SuspensionUnivPropNat.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Suspension.v`, lines 337–450 (98 non-blank), 2026-11-13 | upstream's statements, its graph instance on `Susp_ind_data''` as `hom_Susp_ind_data''`, and six Examples |
| `theories/SyntheticHomotopy/SyllepsisConcat.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Syllepsis.v`, lines 201–205 and 726–1026 (261 non-blank), 2026-11-13 | upstream's statements and two Examples, `generalize_goal` in upstream's earlier Ltac1 form as the header says; the ledger row gave 1026 lines, the module's raw count; now 261. The five other rows on the module gave 1026 too: `EckmannHiltonSquares`, `EckmannHiltonNatural`, `EckmannHiltonConcat` and `Syllepsis`, swept in section 31's file, now 136, 103, 156 and 83, and `SyllepsisNatConcat`, swept here, now 192 |
| `theories/SyntheticHomotopy/TopologicalModality.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Topological.v` (129 non-blank), 2026-11-13 | upstream's statements and one Example; no other work cited |
| `theories/SyntheticHomotopy/TorusHomotopy.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Torus/TorusHomotopy.v` (53 non-blank), 2026-11-13 | upstream's statements onto `Pi1`, with `grp_iso_pi1_prod` and `group_iso_prod` for upstream's WildCat lemmas as the header says, and four Examples |
