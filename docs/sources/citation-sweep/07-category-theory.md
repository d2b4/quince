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

Batch 139 (2026-11-12), UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`:

- UniMath `Core.Univalence`, line 79, `univalent_category_has_groupoid_ob`:
  the objects of a univalent category form a 1-type; section 7, Isomorphisms
  and univalent categories.
- UniMath `catiso`, lines 30 and 504, `isaprop_is_catiso` and `inv_catiso`:
  being an isomorphism of precategories is a proposition; the inverse of one;
  section 7, Equivalences of categories (b).
- UniMath `slicecat`, line 311, `is_left_adjoint_slicecat_to_cat`: with
  binary products, the forgetful functor `C/x → C` is a left adjoint; and
  `coslicecat`, line 209, `weq_z_iso`: isomorphisms in `x/C` are those of `C`
  commuting with the maps from `x`; section 7, Slice, coslice and comma
  categories.
- UniMath `Limits.Terminal`, line 99, `isaprop_Terminal`: in a univalent
  category the type of terminal objects is a proposition; section 7, Terminal
  and initial objects.
- UniMath `DisplayedCats.Fibrations`, line 388,
  `is_isofibration_from_is_fibration`: a cleaving gives an iso-cleaving;
  section 7, Grothendieck fibrations (a).
- UniMath `CategoryTheory.Elements`, lines 38 and 312, `pointed_sets` and
  `is_univalent_cat_of_elems`: pointed sets as a total category; the category
  of elements of a functor on a univalent category is univalent; section 7,
  Presheaves, the category of elements.
- UniMath `CategoryTheory.Presheaf`, lines 124 and 134, `Initial_PreShv` and
  `Pullbacks_PreShv`: presheaves have an initial object and pullbacks;
  section 7, Presheaves.
- UniMath `Adjunctions.Reflections`, lines 302 and 520, `isaprop_reflection`
  and `left_adjoint_weq_reflections`: in a univalent `C` reflections of `d`
  form a proposition; being a right adjoint is equivalent to having
  reflections of every object; section 7, Kan extensions.
- UniMath `RepresentableFunctors.Representation`, line 23,
  `z_iso_Universal_weq`: isomorphic presheaves have equivalent types of
  universal elements; section 7, Presheaves, representable functors.
- Coq-HoTT `WildCat.Universe`, line 74, `hasmorext_core_type`: under Funext,
  the core of the universe has morphism extensionality; section 7, Wild
  categories (a).
- Coq-HoTT `WildCat.Coproducts`, line 54, `cate_cat_coprod_rec`: the
  equivalence from the product of the hom 0-groupoids into the hom
  0-groupoid out of the coproduct; section 7, Wild categories (d).
- Coq-HoTT `Categories.Category.Sigma.OnObjects`, line 73, and
  `Sigma.OnMorphisms`, line 117, `sig_obj_compat` and `sig_mor_compat`: the
  comparison functors commute with the projections, by `idpath`; section 7,
  Constructions on precategories.
- Coq-HoTT `Categories.Category.Prod`, line 37, `isstrict_category_product`:
  the product of strict categories is strict; section 7, Constructions on
  precategories.
- Coq-HoTT `Categories.Functor.Paths`, line 118,
  `isequiv_path_functor_uncurried`, and `Functor.Composition.Laws`, lines 100
  and 125, `triangle` and `pentagon`: paths of functors as an object path and
  a transported morphism path; the triangle and pentagon for the paths of
  functor composition; section 7, The precategory of precategories.
- Coq-HoTT `Categories.Functor.Prod.Universal`, lines 99 and 115,
  `contr_prod_type` and `path_prod`: functors into `A × B` with given
  projections form a contractible type when the functor types are sets, and
  are equal when their projections are; section 7, The precategory of
  precategories.
- Coq-HoTT `Categories.NaturalTransformation.Isomorphisms`, lines 56 and 103,
  `iso_whisker_r` and `idtoiso_whisker_r`: whiskering a natural isomorphism by
  a functor applied first; whiskering `idtoiso` of a path of functors;
  section 7, Pseudofunctors (a).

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
| `theories/Categories/Category.v` | differs, says so | UniMath at `5ed6c6b7`, `Core.Categories`, lines 101–138, 152, 214–237; `opp_precat`; `Categories.HSET.Core`, lines 37–55; `Core.TransportMorphisms`, line 132; `Core.PosetCat`, lines 136–155; HoTT Book, Definition 9.1.1 | hom-sets as a field already named; `poset_to_precategory` is for a poset, here any preorder, now named. Ledger count 1319 left out `TransportMorphisms`; 1474 with it, corrected |
| `theories/Categories/Functor.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Core.Functors`, lines 41–97, 184–188, 548–563; `opp_precat`, line 173 | the header claimed "the monotone maps of preorders as functors", which the file does not define; removed. The rest is upstream's statements |
| `theories/Categories/NaturalTransformation.v` | matches | UniMath at `5ed6c6b7`, `Core.NaturalTransformations`, lines 38–170; `whiskering`, lines 46, 96 | upstream's statements, with hom-sets built in; `isaprop_is_nat_trans` is found by instance search inside `path_nattrans` and not stated as a lemma |
| `theories/Categories/FunctorCategory.v` | matches | UniMath at `5ed6c6b7`, `FunctorCategory`, lines 72–88 | upstream's statements |
| `theories/Categories/ProductCategory.v` | matches | UniMath at `5ed6c6b7`, `ProductCategory`, lines 30–130 | upstream's statements; the delta and tuple functors and `functor_into_product_weq` are not ported, as the header says |
| `theories/Categories/Iso.v` | wrong result or page | UniMath at `5ed6c6b7`, `Core.Isos`, lines 34–43, 422, 437–658; `opp_precat`, lines 134–143; `Core.Univalence`, lines 26, 51 | cited `is_iso`, `iso`, `identity_iso`, upstream's precomposition-equivalence isos; the file ports `is_z_isomorphism`, `z_iso`, `z_iso_comp`. Header and ledger row corrected, `opp_z_iso` added |
| `theories/Categories/Univalent.v` | matches | UniMath at `5ed6c6b7`, `Core.Univalence`, lines 43–93; `Core.PosetCat`, lines 165–183; `Categories.HSET.Univalence`, line 56 | upstream's statements (`is_univalent_poset_to_category`, `is_univalent_HSET`) |
| `theories/Categories/Yoneda.v` | overstated, reworded | UniMath at `5ed6c6b7`, `yoneda`, lines 81–327 | claimed "the Yoneda functor is fully faithful" and cited `yoneda`; the functor is not built, only that `yoneda_mor` is an equivalence on each hom-set. Header, section title, ledger note 23 and map row reworded; remainder row Yoneda (b) |
| `theories/Categories/Adjunction.v` | matches | UniMath at `5ed6c6b7`, `Adjunctions.Core`, lines 67–80, 201–211, 498–515 | upstream's triangle identities and `adjunction_hom_weq`; the identity adjunction is an addition |
| `theories/Categories/Terminal.v` | matches | UniMath at `5ed6c6b7`, `Limits.Terminal`, lines 28–30, 79; `Limits.Initial`, lines 28, 72, 87 | upstream's statements; `iso_terminal` is `z_iso_Terminals`; the examples over sets are additions |
| `theories/Categories/Diagram.v` | matches | UniMath at `5ed6c6b7`, `Limits.Graphs.Diagrams`, lines 25–32; `Graphs.Limits`, lines 51–154, 368; `Graphs.Colimits`, lines 49–151 | upstream's statements; the `PreGraph` shape is named |
| `theories/Categories/Equalizer.v` | differs, says so | UniMath at `5ed6c6b7`, `Limits.Equalizers`, lines 31–44; `Limits.Pullbacks`, lines 42–47 | the commuting equation is a component of the predicate, where upstream takes it as a parameter; the ledger row names this. The examples over sets are additions; no remainder |
| `theories/Categories/CategoryIso.v` | matches | UniMath at `5ed6c6b7`, `catiso`, lines 23–56, 563; `Equivalences.Core`, line 534 | upstream's statements; the proof route by `isotoid` is named |
| `theories/Categories/CategoryEquality.v` | wrong result or page | UniMath at `5ed6c6b7`, `CategoryEquality`, lines 17–251; `catiso`, line 496 | cited `cat_eq_1`, a path step of upstream's chain with no counterpart here; it is now named as such, and `cat_equiv` as the data `catiso_data` lays out |
| `theories/Categories/Slice.v` | matches | UniMath at `5ed6c6b7`, `slicecat`, lines 102–374; HoTT Book, Exercise 9.1 | upstream's statements |
| `theories/Categories/Coslice.v` | matches | UniMath at `5ed6c6b7`, `coslicecat`, lines 51–98 | upstream's statements; the forgetful functor is an addition |
| `theories/Categories/Comma.v` | matches | UniMath at `5ed6c6b7`, `CommaCategories`, lines 217–385 | upstream's statements, the morphism equation written in reverse; the arrow category is an addition |
| `theories/Categories/CartesianMorphism.v` | differs, says so | UniMath at `5ed6c6b7`, `DisplayedCats.StreetFibration`, lines 21–76, 113–225, 692, 829; `Fibrations`, line 366 | `lift_unique_sfib`'s two isomorphisms β₁, β₂ onto a common base are here one isomorphism between the bases; now named; no remainder |
| `theories/Categories/Fibration.v` | wrong result or page | UniMath at `5ed6c6b7`, `DisplayedCats.Fibrations`, lines 162, 342–359, 401; `StreetFibration`, lines 100–109, 401 | cited `is_fibration`, which does not exist; it is `is_cleaving`. `cartesian_lifts_iso` added (over the identity there); `street_fib` merely-exists here, now named. Jacobs's Definition 1.1.3, p. 27, read 2026-11-21 (rendered, the 1999 Elsevier edition): `pf = u` and a Cartesian `f` above `u`, the strict form, as credited |
| `theories/Categories/CodomainFibration.v` | wrong result or page | UniMath at `5ed6c6b7`, `DisplayedCats.Codomain`, lines 138, 228–306 | cited `cod_disp` and `cod_disp_cleaving`, which do not exist; they are `disp_codomain` and `disp_codomain_cleaving`. The credit to Capriotti is not in the module or its history; corrected |
| `theories/Categories/Monad.v` | matches | UniMath at `5ed6c6b7`, `Monads.Monads`, lines 131–148, 400–418, 657 | upstream's laws and bind; the identity monad is an addition |
| `theories/Categories/MonadAlgebra.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Monads.MonadAlgebras`, lines 41–228 | claimed the adjunction's monad "has T as its functor" (`forget_free_is_T`, a path of functors); only the objectwise `free_forget_monad_functor` is proved. Reworded; remainder row Monads (b) |
| `theories/Categories/Kleisli.v` | differs, says so | UniMath at `5ed6c6b7`, `Monads.KleisliCategory`, lines 30–205 | `Kleisli_adjunction_monad_eq` (a path of monads) is stated componentwise, and the adjunction is given by unit and counit; both named; remainder row Monads (b) |
| `theories/Categories/Exponential.v` | wrong result or page | UniMath at `5ed6c6b7`, `Exponentials`, lines 99–275; `Limits.BinProducts`, lines 157–254 | the file curries out of `c × a`, which is upstream's `_alt` forms (`exp_lam_alt`, `exp_beta_alt`); it cited the `a × c` forms. Corrected |
| `theories/Categories/CartesianClosed.v` | differs, says so | UniMath at `5ed6c6b7`, `Exponentials`, lines 60–107, 990; `Categories.HSET.Structures`, lines 94, 121 | the adjunction is for `- × a` (`constprod_functor2`), where `is_exponentiable` uses `a × -`, and `Exponentials` is a universal property per pair; now named; remainder row Cartesian closed (b) |
| `theories/Categories/Presheaf.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory.Presheaf`, lines 63, 104, 129, 158; `FunctorCategory`, line 545 | `nat_trafo_z_iso_if_pointwise_z_iso` holds for any target; here the target is sets, with equivalences as the pointwise isos, now named in the header; remainder row Presheaves (b). The ledger count 429 was Presheaf only; with FunctorCategory (626) it is 1055 |
| `theories/Categories/Elements.v` | wrong result or page | UniMath at `5ed6c6b7`, `CategoryTheory.Elements`, lines 308–346, 575–706 | `cat_of_elems_mor_eq`, `reflects_isos_cat_of_elems_forgetful` and `cat_of_elems_on_nat_trans` exist only inside a comment (575–706); the live reflection is `is_z_iso_cat_of_elems`. Header and ledger note 37 reworded |
| `theories/Categories/Representable.v` | matches | UniMath at `5ed6c6b7`, `RepresentableFunctors.Representation`, lines 17–45, 100–130, 245, 270 | upstream's statements; the comparison with initial objects and uniqueness through it are named as additions |
| `theories/Categories/Reflection.v` | matches | UniMath at `5ed6c6b7`, `Adjunctions.Reflections`, lines 46–172, 243, 319, 448 | upstream's statements; universal property as `Contr`, named |
| `theories/Categories/Coreflection.v` | matches | UniMath at `5ed6c6b7`, `Adjunctions.Coreflections`, lines 112–165, 243, 319, 448 | upstream's statements; sections 1–2 come from Reflection at the opposite functor, named |
| `theories/Categories/KanExtension.v` | differs, says so | UniMath at `5ed6c6b7`, `LeftKanExtension`, lines 213, 655; `RightKanExtension`, lines 52–56 | `lan_precomposition_are_adjoints` assumes `Colims D`; here a Kan extension of every functor is the hypothesis, now named in the header and ledger note 40; remainder row Kan extensions (b) |
| `theories/Categories/LanSets.v` | wrong result or page | UniMath at `5ed6c6b7`, `LeftKanExtension`, lines 61, 102, 177, 213, 324, 655 | cited `lan_nat_trans` (functoriality in `F`), not proved here; the factorisation is the universal property from the counit of `lan_precomposition_are_adjoints`. Header reworded |
| `theories/Categories/RanSets.v` | differs, says so | UniMath at `5ed6c6b7`, `RightKanExtension`, lines 52–56, 150 | upstream's lemma assembles every coreflection into the adjunction; here one functor's coreflection, which `global_ran_adjunction` assembles. Now named; remainder row Kan extensions (b) |
| `theories/Categories/WildCore.v` | differs, says so | Coq-HoTT at `fd312335`, `WildCat.Core`, lines 7–145, 377–475 | every law restated in diagrammatic order and the whiskering sides renamed, both named; `IsGraph`/`Is01Cat` are `Hom`/`CatId`/`CatComp` |
| `theories/Categories/WildStrong.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Core`, lines 288–311, 357–365 | upstream's statements in WildCore's order; the rename `path_hom` to `path_mor` is named |
| `theories/Categories/WildInitialTerminal.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Core`, lines 329–351, 667–690 | upstream's statements; the renames `IsWildInitial`/`IsWildTerminal` are named |
| `theories/Categories/WildBasepointFunctor.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Core`, lines 695–722 | upstream's statements |
| `theories/Categories/WildGroupoid.v` | differs, says so | Coq-HoTT at `fd312335`, `WildCat.Core`, lines 155–285, 490–658 | mirrored names are named; the movement lemmas are the kernel's twelve, so upstream's `gpd_moveL_hM` and `gpd_moveL_Mh` are absent, now named in ledger note 115; remainder row Wild categories (two movement lemmas) |
| `theories/Categories/WildPaths.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Paths`, lines 13–76 | upstream's statements; graph structure as definitions and the morphism extensionality addition are both named; ledger note 116's stale "left for (b)" corrected |
| `theories/Categories/WildOpposite.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Opposite`, lines 6–122; `WildCat.Induced`, lines 18–76 | upstream's statements; the stale "`hasequivs_induced` waits for (b)" corrected to `WildEquivInstances` in header and ledger note 117 |
| `theories/Categories/WildUniverse.v` | wrong result or page | Coq-HoTT at `fd312335`, `WildCat.Universe`, lines 7–149 | cited upstream `[isterminal_unit_type]`; upstream's name is `isterminal_unit`. Header corrected, the renames named, `hasmorext_core_type` marked not ported (ledger note 118) |
| `theories/Categories/WildSum.v` | wrong result or page | Coq-HoTT at `fd312335`, `WildCat.EmptyCat`, `UnitCat`, `Sum`, lines 6–83 | header claimed a 0-groupoid instance in all three; `Sum` has none. `is0gpd_sum` is now named as new |
| `theories/Categories/WildProd.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Prod`, lines 9–287 | upstream's statements; the bifunctor square and composite agree with upstream once read diagrammatically; ledger note 119's stale "left for (b)" corrected |
| `theories/Categories/Continuity.v` | overstated, reworded | Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.1, printed p. 158, read 2026-11-12 | the theorem has two halves, `F` preserves colimits and `G` limits; only `G`'s is stated. Header and ledger note 154 now say so; remainder row Adjoint functor theorems (a2) |
| `theories/Categories/WeaklyInitial.v` | differs, says so | Leinster, arXiv:1612.09375v2, Lemma A.1, printed p. 172, read 2026-11-12 | the limit of the family's full diagram and equalizers out of it are the hypotheses, where Leinster takes a complete locally small category; weak initiality mere, so no choice; both named |
| `theories/Categories/Under.v` | overstated, reworded | Leinster, arXiv:1612.09375v2, Corollary 2.3.7, printed p. 63; Lemma A.2, printed p. 172, read 2026-11-12 | of Corollary 2.3.7 one step, initial objects of `(d ⇒ G)` are reflections (`Reflection` assembles the adjoint); of Lemma A.2 completeness under `d`, not that the projection creates limits. Header and ledger note 156 reworded; remainder row Adjoint functor theorems (b2) |
| `theories/Categories/GeneralAdjoint.v` | wrong result or page | Leinster, arXiv:1612.09375v2, Theorem 6.3.10, printed p. 162; appendix A, printed pp. 171–173, read 2026-11-12 | the statement is Theorem 6.3.10's, weakly initial sets of `(d ⇒ G)` given as mere solution sets, named; the appendix's proof of the theorem ends on p. 173, not p. 172; corrected |
| `theories/Categories/LimitMonic.v` | matches | Riehl, *Category Theory in Context*, 2nd ed., author's PDF, section 4.7, printed pp. 178–179, read 2026-11-12 | the facts the section uses: the intersection's map to `c` monic (stated there without proof, the legs by Lemma 1.2.11(ii)), equalizers and pullbacks of monics in the proof of Lemma 4.7.11 |
| `theories/Categories/SpecialInitial.v` | differs, says so | Riehl, 2nd ed., author's PDF, Lemma 4.7.11, printed p. 179, read 2026-11-12 | "every collection of subobjects has an intersection" is given by completeness and a well-powering, as the page suggests; uniqueness by a split equalizer, not minimality; named |
| `theories/Categories/SpecialAdjoint.v` | differs, says so | Riehl, 2nd ed., author's PDF, Theorem 4.7.10, printed p. 178, and its proof, p. 179, read 2026-11-12 | the intersections hypothesis is a well-powering by subobject representatives, and the coseparating family is indexed by a type no larger than the hom-types; named |
| `theories/Categories/WildPiSigma.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Forall`, lines 1–56; `WildCat.Sigma`, lines 1–54 | upstream's statements, composition diagrammatic; `is0functor_functor_sigma_id` drops upstream's unused `Is01Cat` hypotheses. The count of 110 is right (56 + 54) |
| `theories/Categories/WildEquiv.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Equiv`, lines 12–275 | upstream's statements in diagrammatic order (note 120); `cate_issect'` and `catie_adjointify'` checked field by field |
| `theories/Categories/WildEquivMove.v` | matches | Coq-HoTT at `fd312335`, the same, lines 278–425 | upstream's statements; the cancellations are renamed for the diagrammatic composite, and the header and note 120 say so. The move lemmas keep upstream's names and statements |
| `theories/Categories/WildEquivFunctor.v` | matches | Coq-HoTT at `fd312335`, the same, lines 427–503 | upstream's statements |
| `theories/Categories/WildEquivInstances.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Equiv`, lines 88–107; `Universe`, lines 60–82; `Prod`, lines 66–92; `Induced`, lines 76–89 | upstream's statements. The count of 1267 is right (719 + 170 + 287 + 91) |
| `theories/Categories/WildSquare.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Square`, lines 1–165 | upstream's statements; the square is the same 2-cell, and the whiskerings and moves were checked one by one |
| `theories/Categories/WildPointed.v` | matches | Coq-HoTT at `fd312335`, `WildCat.PointedCat`, lines 1–115 | upstream's statements |
| `theories/Categories/WildNatTrans.v` | differs, says so | Coq-HoTT at `fd312335`, `WildCat.NatTrans`, lines 14–210 | `trans_prewhisker` is only for a non-dependent codomain; upstream's takes `F G : forall x, C x`. Note 125 names this; remainder row Wild categories (dependent prewhiskering). `is1natural_homotopic` and `_op` need only `Hom A` where upstream needs `Is01Cat` |
| `theories/Categories/WildNatEquiv.v` | matches | Coq-HoTT at `fd312335`, the same, lines 212–370 | upstream's statements |
| `theories/Categories/WildFunctorCat.v` | matches | Coq-HoTT at `fd312335`, `WildCat.FunctorCat`, lines 1–215; `Graph`, lines 1–28; `Category`, lines 1–29 | upstream's statements; `hasequivs_fun01` needs only `Hom A` where upstream needs `Is01Cat A`. The count of 272 is right |
| `theories/Categories/WildBifunctor.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Bifunctor`, lines 1–283 | upstream's statements; the two coherence fields swap names, as the header and note 128 say |
| `theories/Categories/WildBifunctorCompose.v` | matches | Coq-HoTT at `fd312335`, the same, lines 284–502 | upstream's statements |
| `theories/Categories/WildTwoOneCat.v` | matches | Coq-HoTT at `fd312335`, `WildCat.TwoOneCat`, lines 1–79; `Paths`, lines 76–126; `Universe`, lines 149–170 | upstream's laws mirrored; the pentagon, triangle, `bifunctor_coh_comp` and unitor fields were checked against the mirror. The count of 375 is right |
| `theories/Categories/WildYoneda.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Yoneda`, lines 1–231, 404–479 | upstream's statements |
| `theories/Categories/WildYonedaZeroGpd.v` | matches | Coq-HoTT at `fd312335`, the same, lines 232–403, 480–547 | upstream's statements |
| `theories/Categories/WildAdjoint.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Adjoint`, lines 1–236 | upstream's statements, with unit and counit renamed as the header says; the triangles and helpers were checked against the mirror |
| `theories/Categories/WildAdjointBuild.v` | matches | Coq-HoTT at `fd312335`, the same, lines 238–408 | upstream's statements; composition drops upstream's `HasEquivs B` (note 137); `adjunction_postcomp` also drops `HasEquivs C, D` and `Is01Cat J`, which nothing names |
| `theories/Categories/WildProducts.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Products`, lines 9–231, 1004–1057 | upstream's statements; `opyon_0gpd z p` is upstream's `yon_0gpd p z` (note 138) |
| `theories/Categories/WildBinProducts.v` | matches | Coq-HoTT at `fd312335`, the same, lines 233–440, 564–572, 1024–1069 | upstream's statements |
| `theories/Categories/WildBinProductsFunctor.v` | matches | Coq-HoTT at `fd312335`, the same, lines 442–620 | upstream's statements; upstream's `is0functor_cat_binprod_corec_l`, `_r` type the varying map as `z $-> y`, `z $-> x`; Quince's have the general type, now named in note 140 |
| `theories/Categories/WildBinProductsSym.v` | matches | Coq-HoTT at `fd312335`, the same, lines 621–790 | upstream's statements; note 141 said the braiding and associator wait on node 14, but they are in `WildBinProductsAssoc`; corrected |
| `theories/Categories/WildCoproducts.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Coproducts`, lines 1–140, 400–454 | upstream's statements |
| `theories/Categories/WildBinCoproducts.v` | matches | Coq-HoTT at `fd312335`, the same, lines 143–309, 330–381, 419–447 | upstream's statements; note 143 said the associator and monoidal instances wait on node 14, but they are in `WildBinCoproductsMonoidal`; corrected |
| `theories/Categories/WildPullbacks.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Pullbacks`, lines 1–244 | upstream's statements; `cat_pb_eta` is an addition, and the header names it |
| `theories/Categories/WildEpiStable.v` | matches | Coq-HoTT at `fd312335`, `WildCat.EpiStable`, lines 1–85, 278–324 | upstream's statements; note 145 said `IsAbEpiStable` and `CatIsAbExact` wait on node 16, but they are in `WildAbEpiStable` ([168]); corrected |
| `theories/Categories/WildBinProductsAssoc.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Products`, lines 668–893 | upstream's statements in diagrammatic order; the right unitor via `Build_NatEquiv'`, the global braiding and the named left unitor are named in the header |
| `theories/Categories/WildBinProductsMonoidal.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Products`, lines 895–1002 | upstream's pentagon, hexagon (`hexagon_identity`, here `hexagon_binprod`) and two monoidal instances; the proof by tactic is named |
| `theories/Categories/WildMonoidalOp.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Monoidal`, lines 489–533 | upstream's `ismonoidal_op'`, `issymmetricmonoidal_op'`; `left_unitor_op'`, `right_unitor_op'` named as new (upstream has only `associator_op'`, `braiding_op'`) |
| `theories/Categories/WildBinCoproductsMonoidal.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Coproducts`, lines 312–402 | upstream's statements in diagrammatic order; `cate_coprod_assoc` named as not restated |
| `theories/Categories/WildMonoidObject.v` | matches | Coq-HoTT at `fd312335`, `Algebra.Categorical.MonoidObject`, lines 14–162 | upstream's classes and comonoid laws, mirrored; `associator_op_inv` and the two unitor analogues named |
| `theories/Categories/WildMonoidObjectOp.v` | matches | Coq-HoTT at `fd312335`, `Algebra.Categorical.MonoidObject`, lines 164–199 | upstream's `mo_co_op`, `cmo_coco_op` |
| `theories/Categories/WildMonoidEnriched.v` | matches | Coq-HoTT at `fd312335`, `Algebra.Categorical.MonoidObject`, lines 200–317 | upstream's laws as 2-cells turned into paths, with a global `IsMonoid` where upstream uses local operational classes, named; `mo_preserved` as upstream |
| `theories/Categories/WildDisplayed.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Displayed`, lines 8–159 | upstream's classes mirrored; `DGpdHom` is `DHom` and the whisker sides follow `WildCore`'s naming, both named |
| `theories/Categories/WildDisplayedTotal.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Displayed`, lines 161–329 | upstream's statements; `isgraph_total`/`is01cat_total` split into `hom_total`, `catid_total`, `catcomp_total`, named |
| `theories/Categories/WildDisplayedFunctor.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Displayed`, lines 331–517 | upstream's statements; the local `pointwise_prod` is a definition here, named |
| `theories/Categories/WildDisplayedEquiv.v` | matches | Coq-HoTT at `fd312335`, `WildCat.DisplayedEquiv`, lines 10–158 | upstream's class and inverse laws, mirrored |
| `theories/Categories/WildDisplayedEquivCompose.v` | matches | Coq-HoTT at `fd312335`, `WildCat.DisplayedEquiv`, lines 160–290 | upstream's statements; `dcompose_catie_isretr`, `_issect` named as additions |
| `theories/Categories/WildDisplayedEquivLaws.v` | wrong result or page | Coq-HoTT at `fd312335`, `WildCat.DisplayedEquiv`, lines 292–437; `WildCat.Equiv`, lines 407–419 | the header said upstream's `dcate_inv_compose` is `dcate_inv_compose'` here; Quince's `dcate_inv_compose` has upstream's statement, and `dcate_inv_compose'` (over `cate_inv_compose'`) is an addition. Header reworded |
| `theories/Categories/WildDisplayedEquivMaps.v` | matches | Coq-HoTT at `fd312335`, `WildCat.DisplayedEquiv`, lines 439–557 | upstream's statements |
| `theories/Categories/WildAbGroup0Gpd.v` | matches | Coq-HoTT at `fd312335`, `WildCat.AbEnriched`, lines 20–250 | upstream's laws with Hierarchy's `Plus`/`Zero`/`Neg`, named; the equivalences are `cate_adjointify`, not `Cat_IsBiInv` instances, and `inv_0gpd` is `neg_op_0gpd`, as ledger note 166 says |
| `theories/Categories/WildAbEnriched.v` | matches | Coq-HoTT at `fd312335`, `WildCat.AbEnriched`, lines 254–344 | upstream's statements in diagrammatic order (`precomp_inv`'s arguments renamed to fit the others); the preadditive example named as Quince's own |
| `theories/Categories/WildAbEpiStable.v` | matches | Coq-HoTT at `fd312335`, `WildCat.EpiStable`, lines 93–277 | upstream's statements; tactics not ported, named |
| `theories/Categories/WildFourLemma.v` | matches | Coq-HoTT at `fd312335`, `WildCat.HomologicalAlgebra`, lines 15–119, 480–557 | upstream's hypotheses and conclusions, squares mirrored |
| `theories/Categories/WildDiagramLemmas.v` | matches | Coq-HoTT at `fd312335`, `WildCat.HomologicalAlgebra`, lines 343–476, 559–658 | upstream's statements; the credit to Janelidze and Vitale is upstream's comment (line 420), the paper unread (backlog 2026-11-12) |
| `theories/Categories/WildThreeByThree.v` | matches | Coq-HoTT at `fd312335`, `WildCat.HomologicalAlgebra`, lines 123–339 | upstream's six statements with the same hypotheses; the credit to Mac Lane's *Homology* is upstream's comment (line 121), the book unread (backlog 2026-11-12) |
| `theories/Categories/WildBabyDragon.v` | matches | Coq-HoTT at `fd312335`, `WildCat.HomologicalAlgebra`, lines 662–816 | upstream's record (fields renamed `dragon_*`, named) and lemmas |
| `theories/Categories/WildPTypeTwoOne.v` | matches | Coq-HoTT at `fd312335`, `Pointed.Core`, lines 627–703 | upstream's two instances, fields mirrored; ledger count 76 is the range's non-blank lines, as note 300 says |
| `theories/Categories/SigmaCategory.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Categories.Category.Sigma.Core`, `Sigma.OnObjects`, lines 18–40, `Sigma.OnMorphisms`, lines 18–183, `Subcategory.Full`, `Subcategory.Wide` | the header said `sig_mor_eq` holds by conversion, but no comparison of the `Unit`-object Σ-precategory with the wide one is stated. Reworded, with ledger note 202; remainder row Constructions on precategories (Σ comparisons); ledger count 422, `wc -l` of the five gives 414, corrected |
| `theories/Categories/SigmaCategoryIso.v` | differs, says so | Coq-HoTT at `fd312335`, `Categories.Category.Sigma.OnObjects`, lines 43–73 | `sig_obj_eq` (two paths of functors) is a `Catiso` here, named; `sig_functor_obj_inv` is not defined explicitly; remainder row Constructions on precategories (Σ comparisons) |
| `theories/Categories/SumCategory.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Categories.Category.Sum`, `Categories.Functor.Sum`, lines 33–93, `Categories.NaturalTransformation.Sum` | involution claimed "on objects and morphisms, by conversion": objects need a path, morphisms stated only for `C`'s; `swap_involutive` not stated. Header, docstring and ledger note 204 reworded; remainder row Constructions on precategories (Σ comparisons) |
| `theories/Categories/StrictCategory.v` | wrong result or page | Coq-HoTT at `fd312335`, `Categories.Category.Strict`, lines 1–21, `DiscreteCategory`, lines 1–12, `IndiscreteCategory`, lines 1–70; HoTT Book, Definition 9.6.1 | cited the HoTT Book's "definition 9.1.13" for strict categories; 9.1.13 is not it, the definition is Definition 9.6.1. Header corrected. The declarations are upstream's |
| `theories/Categories/SectionCategory.v` | matches | Coq-HoTT at `fd312335`, `Categories.CategoryOfSections.Core`, lines 22–63 | the same statements, built with `full_subcategory`, a sigma type for upstream's record (named), so `section_of_functor_sig'` needs no counterpart |
| `theories/Categories/FunctorPath.v` | differs, says so | Coq-HoTT at `fd312335`, `Categories.Functor.Paths`, lines 27–161, `Functor.Composition.Laws`, lines 20–64 | the path is built from pointwise object paths and an `idtomor` square, not by transporting the morphism action; named. The unit and associativity laws are upstream's, read diagrammatically; no remainder |
| `theories/Categories/ProdCategory.v` | matches | Coq-HoTT at `fd312335`, `Categories.Category.Prod`, lines 16–42, `Functor.Prod.Core`, lines 20–92, `Functor.Prod.Universal`, lines 30–117, `NaturalTransformation.Prod`, lines 18–60 | `unique` is stated in its eta form `prod_pair_eta`, equivalent by path induction; the product and induced functors and transformations are upstream's |
| `theories/Categories/CatPrecategory.v` | differs, says so | Coq-HoTT at `fd312335`, `Categories.Cat.Core`, lines 24–68, `InitialTerminalCategory.Core`, `.Functors`, `.NaturalTransformations`, `DualFunctor`, lines 24–60 | the initial and terminal objects are the empty and unit precategories only; the involution is `opposite_opposite` plus a conversion, not upstream's path of functors; both named; remainder row Precategory of precategories (general initial/terminal, paths of functors) |
| `theories/Categories/ProductLaws.v` | differs, says so | Coq-HoTT at `fd312335`, `Categories.ProductLaws`, lines 17–133 | upstream's laws as pairs of paths; `0` and `1` are the empty and unit precategories, where upstream allows any initial or terminal category; named; remainder row as for `CatPrecategory` |
| `theories/Categories/ExponentialLaws.v` | differs, says so | Coq-HoTT at `fd312335`, `ExponentialLaws.Law0`, lines 27–95, `Law1.Functors`, `Law1.Law`, lines 22–45, `Law2.Law`, lines 41–43, `Law3.Law`, lines 28–30 | the empty and unit precategories stand for any initial or terminal category; named. `law00` is `law0` at the empty precategory; remainder row as for `CatPrecategory` |
| `theories/Categories/ExponentialCurry.v` | matches | Coq-HoTT at `fd312335`, `ExponentialLaws.Law4.Functors`, lines 73–168, `Law4.Law`, lines 18–55 | upstream's `(C1 → (C2 → D)) ≅ (C1 × C2 → D)`, in the same variable order |
| `theories/Categories/FunctorPointwise.v` | matches | Coq-HoTT at `fd312335`, `Functor.Pointwise.Core`, lines 51–75, `Functor.Pointwise.Properties`, lines 62–100, `NaturalTransformation.Pointwise`, lines 36–58 | upstream's statements, read diagrammatically; the `whiskerL`/`whiskerR` renaming is named |
| `theories/Categories/AdjunctionPointwise.v` | matches | Coq-HoTT at `fd312335`, `Categories.Adjoint.Pointwise`, lines 36–154 | `pointwise_l` and `pointwise_r` as stated upstream; the units are written by component |
| `theories/Categories/AdjunctionMate.v` | matches | Coq-HoTT at `fd312335`, `Adjoint.Functorial.Parts`, lines 31–76, `Adjoint.Functorial.Laws`, lines 99–112, 189–205 | the mates and pasting laws are upstream's, the associators absorbed by diagrammatic composition; `equiv_mate` named as an addition |
| `theories/Categories/AdjunctionConjugate.v` | differs, says so | Coq-HoTT at `fd312335`, `Adjoint.Functorial.Parts`, lines 56–86, `Adjoint.Functorial.Laws`, lines 65–74, 134–162, 226–235 | the `_nondep` identity and composition laws as upstream (order reversed, diagrammatic); the dependent `left_identity_of` is not stated separately, as the header says; remainder row Adjunctions (dependent identity laws) |
| `theories/Categories/AdjunctionFunctorial.v` | matches | Coq-HoTT at `fd312335`, `Adjoint.Functorial.Core`, lines 25–58 | `left_functor_nondep` and `right_functor_nondep` over `full_subcategory` for `sig_obj` |
| `theories/Categories/GroupoidCategory.v` | matches | Coq-HoTT at `fd312335`, `GroupoidCategory.Core`, lines 12–69, `.Morphisms`, lines 13–19, `.Dual`, lines 11–12; HoTT Book, Example 9.1.16 | upstream's statements; the path to the opposite goes through a categorical isomorphism, named |
| `theories/Categories/GroupoidCat.v` | matches | Coq-HoTT at `fd312335`, `Categories.CategoryOfGroupoids`, lines 1–24 | `groupoid_cat` as upstream; `functor_groupoid_map` named as an addition |
| `theories/Categories/FundamentalPregroupoid.v` | matches | Coq-HoTT at `fd312335`, `FundamentalPreGroupoidCategory`, `HomotopyPreCategory`, line 43; HoTT Book, Examples 9.1.17, 9.1.18 | the Book's and upstream's constructions; the groupoid comparison named as an addition |
| `theories/Categories/FunctorUnitors.v` | wrong result or page | Coq-HoTT at `fd312335`, `NaturalTransformation.Composition.Laws`, lines 106–170, `NaturalTransformation.Isomorphisms`, lines 44–65 | cited `iso_whisker_r`; `iso_post_whisker` (`s ; K`, which is `K ∘ s`) is upstream's `iso_whisker_l`. Header and ledger row corrected; ledger count 198 covered only `Composition.Laws`, with `Isomorphisms` `wc -l` gives 347 |
| `theories/Categories/Pseudofunctor.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Pseudofunctor.Core`, lines 154–181, `Pseudofunctor.RewriteLaws`, lines 87–135, `InitialTerminalCategory.Pseudofunctors`, lines 16–57 | called the empty precategory's pseudofunctor "unique", proved neither here nor upstream; header and docstring reworded. The laws match upstream's, read diagrammatically. ledger count 462 included the umbrella file `Pseudofunctor.v`, which the row does not list; the three named modules give 448, corrected |
| `theories/Categories/PseudofunctorCat.v` | matches | Coq-HoTT at `fd312335`, `Pseudofunctor.Identity`, lines 42–70, `Pseudofunctor.FromFunctor`, lines 92–145 | `identity` and `pseudofunctor_of_functor` as stated upstream |
| `theories/Categories/PseudonaturalTransformation.v` | differs, says so | Coq-HoTT at `fd312335`, `PseudonaturalTransformation.Core`, lines 191–222 | the two coherence laws are restated with the inverses moved across, read diagrammatically, checked equivalent for the identity law; named; no remainder |
| `theories/Categories/Grothendieck.v` | matches | Coq-HoTT at `fd312335`, `Grothendieck.PseudofunctorToCat`, lines 22–49 | `Pair`, the morphisms, `compose` and `identity` as upstream, diagrammatic; `path_grothmor` named as an addition |
| `theories/Categories/GrothendieckLaws.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Grothendieck.PseudofunctorToCat`, lines 182–290, `Grothendieck.ToCat`, lines 1–31, `DependentProduct`, lines 1–46 | stated that `Elements` is the discrete-fibre case; no file proves that comparison, and the header now says so. The laws, `category`, `pr1`, `ToCat` and `dependent_product` are upstream's |
| `theories/Categories/Profunctor.v` | matches | Coq-HoTT at `fd312335`, `Profunctor.Core`, `Profunctor.Identity`, `Profunctor.Representable`, `HomFunctor`, lines 28, 55–58 | upstream's definitions; composition diagrammatic; the additions are named |
| `theories/Categories/ChainCategory.v` | matches | Coq-HoTT at `fd312335`, `Categories.ChainCategory`, lines 29–88, `NatCategory`, lines 15–41 | `omega`, `chain`, strictness and univalence as upstream; the `nat_category` difference is named |
| `theories/Categories/SimplicialSets.v` | matches | Coq-HoTT at `fd312335`, `Categories.SimplicialSets`, lines 33–48, `SemiSimplicialSets`, lines 27–39 | upstream's definitions over `induced_precategory` and `wide_subcategory`; the additions are named |
