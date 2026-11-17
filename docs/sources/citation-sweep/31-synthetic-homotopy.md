# Citation sweep, section 31: Synthetic homotopy theory

The sweep's verdicts for the files of section 31 of the concept map
([../../concept-map/31-synthetic-homotopy.md](../../concept-map/31-synthetic-homotopy.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Coq-HoTT at `fd312335`, agda-unimath at `75518656`, the HoTT Book, Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1, and Licata and Finster, LICS 2014 (batch 36):

- Coq-HoTT `Homotopy/ClassifyingSpace/Core`, `ClassifyingSpace_rec_hset`: a
  map `B G -> P` into a set from a point and a loop for each element;
  section 31, homotopy groups (b). Sort: present,
  SyntheticHomotopy/ClassifyingSpace (`ClassifyingSpace_ind_hset`).
- Coq-HoTT `Pointed/Loops`, `loops_prod` and `iterated_loops_prod`:
  `Ωⁿ (X × Y) ≃* Ωⁿ X × Ωⁿ Y`; section 31, homotopy groups (a). Sort:
  present, Coq-HoTT kernel Pointed/Loops (`loops_prod`,
  `iterated_loops_prod`).
- the same, `loops_inv` and `is1natural_loops_inv`: reversal a pointed
  self-equivalence of `loops A`, natural in `A`; section 31, homotopy groups
  (a). Sort: present, Coq-HoTT kernel Pointed/Loops (`loops_inv`,
  `is1natural_loops_inv`).
- the same, `hfiber_fmap_loops` and `istrunc_fmap_loops`: the fibres of
  `Ω f`, so `Ω` lowers the truncation level of a map; section 31, homotopy
  groups (a). Sort: present, Coq-HoTT kernel Pointed/Loops
  (`hfiber_fmap_loops`, `istrunc_fmap_loops`).
- the same, `equiv_loops_image`: `Ω` of the `(n+1)`-image of `f` is the
  `n`-image of `Ω f`; section 31, homotopy groups (a). Sort: present,
  Coq-HoTT kernel Pointed/Loops (`equiv_loops_image`).
- agda-unimath `acyclic-types`,
  `is-contr-pointed-endomaps-loop-space-is-acyclic-loop-space`: for `ΩA`
  acyclic, the pointed maps `ΩA →* ΩA` are contractible; section 31, acyclic
  maps and types (a). Sort: present, SyntheticHomotopy/Acyclic
  (`contr_isacyclic_loops`).
- agda-unimath `eckmann-hilton-argument`, `eckmann-hilton-interchange-Ω²`
  and the interchange connections: Eckmann–Hilton from the interchange law;
  section 31, Eckmann–Hilton 3-loops (a). Sort: present,
  SyntheticHomotopy/EckmannHilton (`eckmann_hilton'`).
- agda-unimath `dependent-universal-property-pushouts`,
  `uniqueness-dependent-universal-property-pushout` and
  `dependent-pullback-property-dependent-universal-property-pushout`;
  section 31, descent (a). Sort: row (Descent and the flattening lemma (a3))
  added.
- agda-unimath `equivalences-descent-data-pushouts`,
  `inv-equiv-descent-data-pushout` and
  `extensionality-equiv-descent-data-pushout`; section 31, descent (a).
  Sort: row (Descent and the flattening lemma (a3)) added.
- agda-unimath `epimorphisms`, `universal-property-pushout-is-epimorphism`:
  `f` an epimorphism exactly when the codiagonal cocone under `f, f` is a
  pushout; section 31, acyclic maps and types (a). Sort: present,
  SyntheticHomotopy/Epimorphism (`isequiv_codiag_cocone_iff`).
- the HoTT Book, first edition, p. 282, Lemma 8.5.5: the multiplications of
  a connected H-space are equivalences; and p. 283, Lemma 8.5.8, the H-space
  structure on `S¹`; section 31, homotopy groups (d3a). Sort: present,
  SyntheticHomotopy/HSpace (`isequiv_hspace_left_op`), HSpaceS1
  (`hspace_s1`).
- arXiv 2301.02636v1, p. 7, Proposition 2.14: `Sⁿ` merely admits an H-space
  structure exactly when `[ιₙ, ιₙ] = 0`, so not for even `n > 0`; and
  Corollary 2.16, `π₅ (S³) → π₆ (S⁴)` an isomorphism; section 31, homotopy
  groups (d3a). Sort: proposed; rows (homotopy groups (d3c), (d3d)) added
  on the owner's approval, 2026-11-16.
- Licata and Finster, LICS 2014, authors' PDF, p. 6, Theorem 4.3:
  `π₂ (ΣA) = π₁ (A)` for a 0-connected 1-type `A` with an h-structure;
  section 31, homotopy groups (d2). Sort: present, SyntheticHomotopy/Hopf
  (`licata_finster`).

agda-unimath at `75518656` and Coq-HoTT at `fd312335` (batch 194):

- agda-unimath at `75518656`, `sections-descent-circle`, `compute-dependent-identification-loop-circle`: `(e x = y)` equivalent to dependent identifications over the loop between the images of `x` and `y`; section 31, Descent for the circle and its universal cover.
- agda-unimath at `75518656`, `universal-cover-circle`, `compute-loop-space-circle`: `Ω(X, base) ≃ ℤ` for any free loop with the dependent universal property; section 31, Descent for the circle and its universal cover.
- agda-unimath at `75518656`, `coequalizers`, `up-standard-coequalizer`, `dup-standard-coequalizer`: the pushout-built coequalizer has the (dependent) universal property; section 31, Cofibers of maps and coequalizers.
- agda-unimath at `75518656`, `connective-spectra`, `is-prop-is-connective-Spectrum`: being connective is a proposition for spectra; section 31, Prespectra and spectra.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/SyntheticHomotopy/LoopsFunctor.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Pointed/Loops`, 2026-11-07 | cited `is1functor_iterated_loops` whole; its action on homotopies is here for one level only. Header and ledger now say so; the rest is row (a1b) |
| `theories/SyntheticHomotopy/Pi1.v` | overstated, reworded | the same, `Homotopy/HomotopyGroup` | cited `is1functor_pi1` whole; the identity and composite laws only. Header and ledger now say so |
| `theories/SyntheticHomotopy/HomotopyGroup.v` | overstated, reworded | the same | the same for `is1functor_pi`; header and ledger now say so |
| `theories/SyntheticHomotopy/HomotopyLES.v` | differs, says so | the same, section `PiLES` | the connecting map named in the header; ledger note 265 and map row (a2) still named the kernel's exactness lemmas, and now name Quince's |
| `theories/SyntheticHomotopy/HomotopyLESGroups.v` | matches | the same | original; map row (a2) listed it as re-proved and now says original |
| `theories/SyntheticHomotopy/ClassifyingSpace.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Core` | the header gave upstream's `bloop_pp` reversed; upstream's is `bloop (x * y) = bloop x @ bloop y`. Header and ledger note 266 now give it and name the reversal here |
| `theories/SyntheticHomotopy/ClassifyingSpaceLoops.v` | matches | the same, section `EncodeDecode` | upstream's statements |
| `theories/SyntheticHomotopy/ClassifyingSpaceFunctor.v` | differs, says so | the same | the laws as pointed homotopies, as the header says |
| `theories/SyntheticHomotopy/ClassifyingSpaceHom.v` | matches | the same | upstream's statements; ledger note 270 sent the adjunction to (b3), now (b4) |
| `theories/SyntheticHomotopy/ClassifyingSpaceRec2.v` | differs, says so | the same, and `ClassifyingSpace/Maps` | the orientation, as the header says |
| `theories/SyntheticHomotopy/ClassifyingSpaceMaps.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Maps` | listed `issurj_pointed_fun_conn`, which is inlined and not stated, and `isemb_…`, stated as injectivity. Header and ledger now say so |
| `theories/SyntheticHomotopy/ClassifyingSpaceMapsPi1.v` | differs, says so | the same | the carrier and route, as the header says |
| `theories/SyntheticHomotopy/Bouquet.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/Bouquet` | pointwise naturality and freeness as an isomorphism, as the header says |
| `theories/SyntheticHomotopy/ClassifyingSpaceHSpace.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Core`, section `HSpace_bg` | said upstream's right unit law is definitional; upstream's comment says it is not, only `bg_mul b bbase ≡ fmap B grp_homo_id`. Header and ledger note 314 now say so |
| `theories/SyntheticHomotopy/EMSpace.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/EMSpace` | lines 1–110 for 1–113 (`iscohhspace_em` ends at 113); header, ledger (98 lines) and map row (d2) corrected |
| `theories/SyntheticHomotopy/EMSpaceFunctor.v` | wrong result or page | the same | lines 111–155 and 224–233 for 115–157 and 227–235; header, ledger (50) and map row (d2) corrected |
| `theories/SyntheticHomotopy/EMSpaceUnique.v` | wrong result or page | the same | lines 324–350 for 329–353; header, ledger (25) and map row (d2) corrected |
| `theories/SyntheticHomotopy/EMSpaceNatural.v` | wrong result or page | the same | lines 156–222 for 159–225; header, ledger (63) and map row (d2b) corrected |
| `theories/SyntheticHomotopy/EMSpaceMaps.v` | wrong result or page | the same | lines 270–323 and 351–380 for 273–327 and 355–380; header, ledger (79) and map row (d2b) corrected. `EMSpaceDeloop`'s 246–269, outside this batch, is now 248–271 (100) |
| `theories/SyntheticHomotopy/Hopf.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Hopf`; the HoTT Book, first edition, Definition 8.5.6 and Lemma 8.5.7, pp. 282–283, rendered; arXiv 2301.02636v1, Proposition 2.15, p. 7, rendered; Licata and Finster, LICS 2014, authors' PDF, p. 6, rendered | cited Proposition 2.19 of Buchholtz, Christensen, Rijke and Scoccola, as upstream does; it is Proposition 2.15 of Buchholtz, Christensen, Taxerås Flaten and Rijke. The header now names the Book's connected `A`, Licata and Finster's lemma exactly, and the pages; map row (d3a) said 181 of 198 lines (160 of 181 non-blank) and the ledger 123 lines (102) |
| `theories/SyntheticHomotopy/HopfCounit.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Hopf`, lines 138–198 | upstream's statements; ledger note 313 now says `ptr_fmap` |
| `theories/SyntheticHomotopy/EckmannHilton.v` | wrong result or page | agda-unimath at `75518656`, `eckmann-hilton-argument`, `loop-spaces`, `double-loop-spaces` | the kernel's `eckmann_hilton` has the shape of upstream's `inv-eckmann-hilton-Ω²`, not `eckmann-hilton-Ω²`, and the braid labels were reversed. Header, a docstring and the ledger now pair them right |
| `theories/SyntheticHomotopy/PushoutDescent.v` | overstated, reworded | agda-unimath at `75518656`, `descent-pushouts`, `equivalences-descent-data-pushouts`, `flattening-lemma-pushouts` | flattening an equivalence of types, where upstream's says the cocone of total spaces is a pushout. Header and ledger now say so; the rest is row (a2) |
| `theories/SyntheticHomotopy/PushoutSections.v` | overstated, reworded | agda-unimath at `75518656`, `dependent-universal-property-pushouts`, `sections-descent-data-pushouts` | the sections theorem for the family of the descent data only, the inverse map. Header and ledger now say so; the rest is row (a2) |
| `theories/SyntheticHomotopy/CoeqDescent.v` | overstated, reworded | agda-unimath at `75518656`, `flattening-lemma-coequalizers` | as `PushoutDescent`, for the cofork; header and ledger now say so |
| `theories/SyntheticHomotopy/Acyclic.v` | matches | agda-unimath at `75518656`, `acyclic-types` | the retract difference named in the header |
| `theories/SyntheticHomotopy/Codiagonal.v` | matches | agda-unimath at `75518656`, `codiagonals-of-maps` | upstream's statement |
| `theories/SyntheticHomotopy/Epimorphism.v` | matches | agda-unimath at `75518656`, `epimorphisms` | upstream's statements, over `Type` for every universe level |
| `theories/SyntheticHomotopy/AcyclicMap.v` | matches | agda-unimath at `75518656`, `acyclic-maps`, lines 1–195 | upstream's statements |
| `theories/SyntheticHomotopy/ExactSequence.v` | matches | the same, lines 135–320 | upstream's statements |
| `theories/SyntheticHomotopy/FiberSequence.v` | wrong result or page | the same, lines 321–443 | named `ExactComplex` for `ploops_fun_htpy` and `ploops_fun_compose_htpy`, which are `LoopsFunctor`'s. Header corrected |
| `theories/SyntheticHomotopy/WhiteheadsPrinciple.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book, first edition, 8.8.1 to 8.8.3, PDF pp. 313-314, text, 2026-11-08 | note 268 names the restated hypotheses |
| `theories/SyntheticHomotopy/CircleDescent.v` | differs, says so | agda-unimath at `75518656`, `descent-circle`, the cited names, 2026-11-13 | for the kernel's `Circle`, not any free loop with the universal property, which the header said (any such type is the kernel's `Circle` up to equivalence, so no remainder); uniqueness pairs a family with a path of descent data, not an equivalence, which the header and ledger now say, `equiv_path_circle_descent_data` relating the two |
| `theories/SyntheticHomotopy/ClassifyingSpaceAdjoint.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Core`, lines 476–495, 642–695, 2026-11-13 | the adjunction as equivalences of types, without upstream's naturality in `G`, which ledger note 272 and the map row said and the header now says plainly; the remainder is section 31's new absent row Homotopy groups (b4b) |
| `theories/SyntheticHomotopy/Cofiber.v` | matches | agda-unimath at `75518656`, `cofibers-of-maps`, 2026-11-13 | upstream's cocone under `f` and `A -> unit` written as a null homotopy, a point for the map from `unit` |
| `theories/SyntheticHomotopy/DependentEpimorphism.v` | matches | agda-unimath at `75518656`, `dependent-epimorphisms`, `acyclic-maps`, lines 196–310, 2026-11-13 | upstream's statements |
| `theories/SyntheticHomotopy/EckmannHiltonSquares.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Syllepsis`, lines 1–162, 2026-11-13 | `ulnat`, `urnat`, `wlrnat`, `eh`, `eh_1p`, `eh_p1` as upstream states them |
| `theories/SyntheticHomotopy/HatcherStructure.v` | differs, says so | agda-unimath at `75518656`, `hatchers-acyclic-type`, `powers-of-loops`, 2026-11-13 | powers multiply on the left, as the header says; the structure on `Ω (Ω X)` contractible as upstream's on `Ω A` |
| `theories/SyntheticHomotopy/HomotopyGroupConnMap.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/HomotopyGroup`, lines 284–382, 2026-11-13 | upstream's statements for `pi_fmap` and `iloops_fun`, as the header says |
| `theories/SyntheticHomotopy/PiSpheresHopf.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Hopf`, lines 79–101, `Homotopy/PiSpheres`, lines 50–143, 2026-11-13 | upstream's statements, `pi_group n` for `Pi n.+1`; map row (d3b) gave `π_n S^n ≅ ℤ` for `n ≥ 2`, and `pin_sn` as upstream's has `n ≥ 1`, which it now says |
| `theories/SyntheticHomotopy/PrespectrumMap.v` | wrong result or page | agda-unimath at `75518656`, `prespectra`, `spectra`, `maps-of-prespectra`, 2026-11-13 | credited `pointed-structure-equiv-Spectrum`, which is `SyntheticHomotopy/Spectrum`'s `equiv_glue`; header and ledger now say so. The rest as upstream states it |
| `theories/SyntheticHomotopy/SequentialDescent.v` | differs, says so | agda-unimath at `75518656`, `descent-sequential-colimits`, `descent-data-sequential-colimits`, 2026-11-13 | for the colimit, not any cocone with the universal property, which the header says (no remainder, as for `CircleDescent`); descent data a record |
| `theories/SyntheticHomotopy/AcyclicClosure.v` | differs, says so | agda-unimath at `75518656`, `acyclic-maps`, lines 311–500 and 561–576, 2026-11-13 (batch 194) | composition, right cancellation, pullbacks and retracts as upstream states them; pushouts the kernel's `Pushout f g`, as the header says (no remainder, as for `CircleDescent`) |
| `theories/SyntheticHomotopy/AcyclicTypeClosure.v` | differs, says so | agda-unimath at `75518656`, `acyclic-maps`, lines 501–560, 2026-11-13 (batch 194) | upstream's three statements; the product through the dependent sum, as the header says |
| `theories/SyntheticHomotopy/CircleSections.v` | overstated, reworded | agda-unimath at `75518656`, `sections-descent-circle`, lines 53–257, 2026-11-13 (batch 194) | upstream's equivalence for any free loop with the dependent universal property and any descent data; here the kernel's `Circle` and `circle_family D`, which header and ledger now say (no remainder, as for `CircleDescent`) |
| `theories/SyntheticHomotopy/CircleUniversalCover.v` | overstated, reworded | agda-unimath at `75518656`, `universal-cover-circle`, lines 173–620, 2026-11-13 (batch 194) | the four results for the kernel's `Circle`, not any free loop with the dependent universal property, which header and ledger now say (no remainder) |
| `theories/SyntheticHomotopy/ClassifyingSpaceMapsAdjoint.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Maps`, lines 219–243, 2026-11-13 (batch 194) | upstream's statements; header and ledger now give the commit and lines |
| `theories/SyntheticHomotopy/CoeqPushout.v` | differs, says so | agda-unimath at `75518656`, `coequalizers`, lines 61–111, 2026-11-13 (batch 194) | the same span; an equivalence `Coeq f g ≃ Pushout` rather than a construction, as the header says |
| `theories/SyntheticHomotopy/EMSpaceDeloop.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/EMSpace`, lines 248–271 and 384–468, 2026-11-13 (batch 194) | upstream's statements, the homomorphism unbundled |
| `theories/SyntheticHomotopy/EckmannHiltonConcat.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Syllepsis`, lines 282–440, 2026-11-13 (batch 194) | `eh_p_pp_gen`, `eh_pp_p_gen`, `eh_p_pp`, `eh_pp_p` as upstream states them |
| `theories/SyntheticHomotopy/EckmannHiltonNatural.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/Syllepsis`, lines 164–281, 2026-11-13 (batch 194) | the thirteen statements upstream's; upstream's local `whiskerL_pp`, `whiskerR_pp` renamed, as the header says |
| `theories/SyntheticHomotopy/HatcherAcyclic.v` | differs, says so | agda-unimath at `75518656`, `hatchers-acyclic-type`, lines 72–498, and `pointed-universal-property-contractible-types`, lines 118–127, 2026-11-13 (batch 194) | homomorphisms in upstream's primed form, not its commuting squares, as the header says; remainder the map row Acyclic maps and types (c2) |
| `theories/SyntheticHomotopy/SequentialFlattening.v` | overstated, reworded | agda-unimath at `75518656`, `flattening-lemma-sequential-colimits`, lines 150–176 and 198–218, 2026-11-13 (batch 194) | upstream's universal property of the total cocone for any colimiting cocone; here an equivalence out of `Colimit A`, which header and ledger now say; remainder the map row Descent and the flattening lemma (b2) |
| `theories/SyntheticHomotopy/SuspensionPrespectrum.v` | differs, says so | agda-unimath at `75518656`, `suspension-prespectra`, lines 56–75, `sphere-prespectrum`, lines 44–45, `connective-prespectra`, lines 44–57, `connective-spectra`, lines 48–57, 2026-11-13 (batch 194) | connective as level `n` `(n-1)`-connected and the structure map the unit, as the header says (a definition, no remainder); the ledger row now names `is-prop-is-connective-Prespectrum` |
| `theories/SyntheticHomotopy/PiSpheres.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/PiSpheres`, lines 23–48 and 105–107, 2026-11-13 (batch 194) | upstream's statements with `int_group` for `abgroup_Z`, as the header says; the header now gives the commit and lines |
| `theories/SyntheticHomotopy/Syllepsis.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Syllepsis`, lines 442–528, 2026-11-13 (batch 194) | `eh_V_gen` and `eh_V` as upstream states them |
