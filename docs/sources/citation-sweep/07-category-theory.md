# Citation sweep, section 7: Category theory

The sweep's verdicts for the files of section 7 of the concept map
([../../concept-map/07-category-theory.md](../../concept-map/07-category-theory.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- UniMath `Core.Functors`, line 907, `isaprop_essentially_surjective`;
  `Equivalences.Core`, line 207, `adj_equivalence_from_right_adjoint`, and
  line 534, an adjoint equivalence of univalent categories is an equivalence
  on objects; section 7, Equivalences of categories (a). Sort: row
  (Equivalences of categories (a3)) added.
- UniMath `Monoidal.Categories`, line 975, `leftwhiskering_fullyfaithful`:
  `I ⊗ -` is fully faithful; section 7, Monoidal categories (c). Sort: row
  (Monoidal categories (c2)) added.
- UniMath `Monoidal.Functors`, lines 205–245: the inverse laws of a monoidal
  functor; section 7, Monoidal categories (b). Sort: row (Monoidal
  categories (b2)) added.
- UniMath `Limits.Kernels`, line 494, `KernelCompMonic`; `Limits.Zero`, line
  160, `ZIsoToisZero`; section 7, Additive and abelian categories (a). Sort:
  row (Additive and abelian categories (a3)) added.
- UniMath `PreAdditive`, line 244, `PreAdditive_cancel_inv`; section 7,
  Additive and abelian categories (b). Sort: dropped, a group's inverse is
  injective, by `group_inv_inv`; a trivial restatement.
- UniMath `Limits.BinDirectSums`, line 607, a binary product in a
  preadditive category is a direct sum, and line 854, `A ⊕ 0 ≅ A`; section
  7, Additive and abelian categories (c). Sort: row (Additive and abelian
  categories (c2)) added.
- UniMath `Abelian`, line 378, monics have pullbacks, and line 1114, the map
  `CoIm f → Im f` is an isomorphism; section 7, Additive and abelian
  categories (d). Sort: row (Additive and abelian categories (d2)) added.
- UniMath `AbelianPushoutPullback`, lines 75–316: the pushout of a monic is
  monic and a pullback, the pullback of an epi a pushout; `PseudoElements`,
  line 368, monic iff pseudo-injective; `ShortExactSequences`, line 1007,
  `LeftShortExact_Equalizer`; section 7, Additive and abelian categories
  (e). Sort: row (Additive and abelian categories (e2)) added.
- Coq-HoTT `Pointed/Core`, lines 1035–1095: `pointify`, left adjoint to the
  forgetful functor, and `pHom`, `pfmap`; section 7, Wild categories (h).
  Sort: row (Wild categories (h3)) added.
- Coq-HoTT `Categories.Adjoint.HomCoercions`, lines 100–115: the unit's
  universal property is a proposition; section 7, Adjunctions (b). Sort: row
  (Adjunctions (b4)) added.

Leighton, "Notes on better master theorems for divide-and-conquer
recurrences", MIT, 1996-10-09 (batch 54):

- Abramsky and Tzevelekos, arXiv 1102.1313v1, Exercise 76, p. 55: `C` has
  exponentials iff there is a bijection `C(C × A, B) ≅ C(C, B^A)` natural in
  `C`; section 7, the cartesian closed row. Sort: row (Exponentials and
  cartesian closed categories (b)) added.

Batch 98:

- HoTT Book, first edition, section 9.9, p. 332: Lemma 9.9.2, precomposition
  with an essentially surjective and full functor is fully faithful; section
  7, Category theory. Sort: row (The precategory of precategories and the
  exponential laws (b)) added.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Categories/FullyFaithful.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory.Core.Functors`, lines 323, 603–680, 744, 895–905 | upstream's statements, the differences named; the ledger's count was 2000, `wc -l` gives 1399 |
| `theories/Categories/Equivalence.v` | differs, says so | UniMath at `5ed6c6b7`, `Equivalences.Core`, lines 41, 80, 523, `Equivalences.FullyFaithful`, lines 46–115 | upstream has only the mere form of essential surjectivity; the split form is an addition, now named |
| `theories/Categories/EquivalenceFromFF.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Equivalences.Core`, lines 563–832 | cited `isaprop_split_essentially_surjective`, not stated here; only the pointwise lemma is. Header reworded; new absent row (a2) |
| `theories/Categories/Monoidal.v` | differs, says so | UniMath at `5ed6c6b7`, `Monoidal.Categories`, sections 1 and 7, `WhiskeredBifunctors`, lines 51–112 | the record over the skew-monoidal data named; the header now names the section 7 lemmas the map row cites |
| `theories/Categories/CartesianMonoidal.v` | wrong result or page | UniMath at `5ed6c6b7`, `Monoidal.Examples.CartesianMonoidal`, lines 395, 406, 493; `SetCartesianMonoidal` | `SET_cartesian_monoidal` is `CartesianMonoidal`'s section 4, not `SetCartesianMonoidal`, whose `SET_cart_monoidal` is not ported. Header, ledger row (count 635) and map row corrected |
| `theories/Categories/MonoidalFunctor.v` | matches | UniMath at `5ed6c6b7`, `Monoidal.Functors`, lines 94–280, 584–606, 988, 1105, 1226 | upstream's laws, records for sigma types |
| `theories/Categories/MonoidalNat.v` | matches | UniMath at `5ed6c6b7`, `Monoidal.Functors`, lines 1279–1335 | upstream's statements |
| `theories/Categories/MonoidalCoherence.v` | wrong result or page | UniMath at `5ed6c6b7`, `Monoidal.Categories`, lines 727, 769, 989–995, 1099–1163, 1258 | the inverse triangle and pentagon are section 1's, not sections 3, 4 and 6; header, ledger and map row corrected. The credit to Kelly is unread (backlog 2026-11-07) |
| `theories/Categories/ZeroObject.v` | matches | UniMath at `5ed6c6b7`, `Limits.Zero` | upstream's statements; the opposite and the example are additions |
| `theories/Categories/MonicEpi.v` | differs, says so | UniMath at `5ed6c6b7`, `Monics`, `Epis`, `Categories.HSET.MonoEpiIso`, lines 35–36 | upstream's injectivity is an equivalence of types, here an iff; now named, and the map row names the module |
| `theories/Categories/Kernel.v` | wrong result or page | UniMath at `5ed6c6b7`, `Limits.Kernels`, lines 107, 124, 141, 200 | cited `KernelInComp`, not proved here; the lemmas are `KernelEndo_is_identity`, `are_inverses_from_Kernel_to_Kernel`, `KernelOfIdentity`. Header and ledger note 49 corrected; new absent row (a2) |
| `theories/Categories/Cokernel.v` | wrong result or page | UniMath at `5ed6c6b7`, `Limits.Cokernels`, lines 113, 129, 146, 191 | the dual: `CokernelOutComp` cited, not proved; corrected |
| `theories/Categories/Preadditive.v` | matches | UniMath at `5ed6c6b7`, `PrecategoriesWithAbgrops`, `PreAdditive` | upstream's statements |
| `theories/Categories/PreadditiveKernel.v` | wrong result or page | UniMath at `5ed6c6b7`, `PreAdditive`, lines 311–331, `Additive`, lines 470–503 | `PreAdditive`'s section has only `to_inv_isMonic`, `to_inv_isEpi`; the vanishing test is `Additive`'s `to_isMonic`, `to_isEpi`, one direction. Header, ledger row (count 1716) and map row corrected |
| `theories/Categories/DirectSum.v` | matches | UniMath at `5ed6c6b7`, `Limits.BinDirectSums` | upstream's statements |
| `theories/Categories/Additive.v` | differs, says so | UniMath at `5ed6c6b7`, `Additive`, `Limits.BinDirectSums` | a chosen structure where upstream's is mere existence, as the header says; the map row now names `BinDirectSums` |
| `theories/Categories/Abelian.v` | differs, says so | UniMath at `5ed6c6b7`, `Abelian`, lines 63–98, 1040–1355 | over Quince's additive base, as the header says; the image factorisation (1040–1355) is not ported, as map row (d) says |
| `theories/Categories/AbelianKernel.v` | differs, says so | UniMath at `5ed6c6b7`, `Abelian`, lines 834–1030 | upstream's statements, the proof route named |
| `theories/Categories/AbelianPullback.v` | differs, says so | UniMath at `5ed6c6b7`, `AbelianPushoutPullback`, line 227, `PseudoElements`, line 388, `Abelian`, line 806 | as the header says; the ledger's count omitted `PseudoElements` (995, not 373) |
| `theories/Categories/Exact.v` | differs, says so | UniMath at `5ed6c6b7`, `ShortExactSequences`, lines 94, 216, 235, `PseudoElements`, line 415 | `isExactisMonic`, `isExactisEpi` give one direction, the iffs here are additions, now named; ledger note 53 and count (1678) corrected |
| `theories/Categories/ShortExact.v` | wrong result or page | UniMath at `5ed6c6b7`, `ShortExactSequences`, lines 274, 436, 909 | cited `ShortExact_from_isShortExact`, which does not exist; it is `make_ShortShortExact_isKernel`, the monic and epi cases. Corrected |
| `theories/Categories/AbelianEpiStable.v` | wrong result or page | Coq-HoTT at `fd312335`, `WildCat.EpiStable`, line 93 | cited `WildCat.AbEpiStable`, which does not exist; `IsAbEpiStable` is in `WildCat.EpiStable`. Corrected |
| `theories/Categories/FourLemma.v` | overstated, reworded | UniMath at `5ed6c6b7`, `FiveLemma`, lines 387, 442; Coq-HoTT at `fd312335`, `WildCat.HomologicalAlgebra`, lines 39, 82 | said "exact at the inner objects" and named UniMath's five-object lemmas with four isomorphisms as its statements; the file takes four-object rows, three exact pairs and the epis and monics its proof uses, as Coq-HoTT's `weak_four_mono`, `weak_four_epi`. Header and ledger reworded |
| `theories/Categories/FiveLemma.v` | differs, says so | UniMath at `5ed6c6b7`, `FiveLemma`, lines 456, 625 | `f1` epi and `f5` monic where upstream asks isomorphisms, a weaker hypothesis now named |
| `theories/Categories/WildEquivGpd.v` | overstated, reworded | Coq-HoTT at `fd312335`, `WildCat.EquivGpd`, lines 1–252 | said both notions hold fibrewise on Σ-types; only essential surjectivity is an iff, equivalences only fibrewise to total, as upstream. Reworded |
| `theories/Categories/WildZeroGpd.v` | matches | Coq-HoTT at `fd312335`, `WildCat.ZeroGroupoid`, lines 1–141 | upstream's statements |
| `theories/Categories/WildZeroGpdLimits.v` | matches | Coq-HoTT at `fd312335`, the same, lines 143–333 | upstream's statements |
| `theories/Categories/WildMonoidal.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Monoidal`, lines 1–250 | upstream's statements |
| `theories/Categories/WildBraiding.v` | matches | Coq-HoTT at `fd312335`, the same, lines 252–450 | upstream's statements; ledger note 147 now names the cancellations |
| `theories/Categories/WildSymmetricMonoidal.v` | matches | Coq-HoTT at `fd312335`, the same, lines 452–533 | upstream's statements; ledger note 148 said the `_op'` converses wait, they are in `WildMonoidalOp` |
| `theories/Categories/WildMonoidalCoherence.v` | matches | Coq-HoTT at `fd312335`, the same, lines 535–692 | upstream's statements; the credit to Mac Lane and Kelly is upstream's comment (line 537), unread, now said (backlog 2026-11-07) |
| `theories/Categories/WildTwist.v` | matches | Coq-HoTT at `fd312335`, `WildCat.MonoidalTwistConstruction`, lines 1–265 | upstream's statements |
| `theories/Categories/WildTwistMonoidal.v` | matches | Coq-HoTT at `fd312335`, the same, lines 267–438 | upstream's statements |
| `theories/Categories/WildTwistHexagon.v` | overstated, reworded | Coq-HoTT at `fd312335`, the same, lines 440–523 | the statement reverses the first three of four factors, not "moving the first past the next two"; reworded |
| `theories/Categories/WildPType.v` | wrong result or page | Coq-HoTT at `fd312335`, `Pointed/Core`, lines 535–625, 705–718 | cited 535–622, ending inside `is1gpd_pforall`, and 706–719; count 91 non-blank, not 87. Header and ledger corrected; `WildPTypeTwoOne`'s 627–705 is 627–703 (76), corrected with map row (h2) |
| `theories/Categories/WildPTypeEquiv.v` | wrong result or page | Coq-HoTT at `fd312335`, `Pointed/Core`, lines 720–768, 989–1033 | cited 720–767, before its `Defined.`, and 989–1034; count 90, not 89. Corrected; map row (h)'s 176 is 181 |
| `theories/Categories/AdjunctionPath.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Categories.Adjoint.Paths`, lines 1–80 | listed `path_adjunction'`, not stated here; header now names the renamed lemmas |
| `theories/Categories/AdjunctionCompose.v` | matches | Coq-HoTT at `fd312335`, `Categories.Adjoint.Composition.Core`, `Dual` | upstream's statements |
| `theories/Categories/AdjunctionComposeLaws.v` | differs, says so | Coq-HoTT at `fd312335`, `Composition.IdentityLaws`, `AssociativityLaw`, `LawsTactic` | upstream's `left_identity` is `adjunction_compose_id_right` here and the reverse, and associativity is reversed; now named |
| `theories/Categories/AdjunctionHom.v` | wrong result or page | Coq-HoTT at `fd312335`, `Categories.Adjoint.Hom`, lines 58–78, `HomCoercions`, line 154 | ledger note 219 equated `equiv_adjunction_hom` with `equiv_hom_set_adjunction`, which is the bijection for one `c` and `d` from a unit; the equivalence of forms is added. Header and note corrected; new absent row Adjunctions (b3) |
| `theories/Categories/WildEquivCore.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 121 names the changes |
| `theories/Categories/SigmaUnivalent.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 203 names the hypothesis on paths between extra data |
| `theories/Categories/FunctorComposeFunctor.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book, first edition, Lemma 9.9.1, p. 332, rendered 2026-11-08 | `pre_whisker_faithful` is Lemma 9.9.1; note 215 names the closure hypothesis |
| `theories/Categories/Structure.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book, first edition, Definition 9.8.1 and Theorem 9.8.2, p. 329, rendered 2026-11-08 | the notion and the principle as the Book states them; note 226 names the proof routes |
| `theories/Categories/LaxComma.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 230 names the dropped hypothesis and omissions |
| `theories/Categories/LaxCommaLaws.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 231 names the sets-of-functors hypothesis kept for strictness |
| `theories/Categories/WildPreCategory.v` | matches | none | cites no numbered result; says upstream has no such statement |
