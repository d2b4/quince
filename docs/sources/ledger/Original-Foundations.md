# Original: hierarchy, numbers, reals, order theory, combinatorics, number theory, category theory, type theory, synthetic homotopy theory and experiments

Rows for the original files (no upstream proof) under `theories/Smoke.v`, `theories/Hierarchy/`, `theories/Numbers/`, `theories/Reals/`, `theories/OrderTheory/`, `theories/Combinatorics/`, `theories/NumberTheory/`, `theories/Categories/`, `theories/TypeTheory/`, `theories/SyntheticHomotopy/`, `theories/Experiments/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Smoke.v` | original |
| `theories/Hierarchy/OrderStructures.v` | original (structure records for the order and lattice predicates; mechanical) |
| `theories/Hierarchy/AlgebraStructures.v` | original (structure records for the algebra and ordered-algebra predicates; mechanical) |
| `theories/Hierarchy/RangeSum.v` | original [1] |
| `theories/Hierarchy/DiagonalSum.v` | original over `Hierarchy/RangeSum` [2] |
| `theories/Combinatorics/ListSum.v` | original [3] |
| `theories/Combinatorics/ListSumMap.v` | original [4] |
| `theories/Combinatorics/ListConcat.v` | original [5] |
| `theories/Combinatorics/ListMap2.v` | original [6] |
| `theories/Combinatorics/Permutation.v` | original [7] |
| `theories/Hierarchy/Power.v` | original [8] |
| `theories/Combinatorics/Binomial.v` | original [9] |
| `theories/Combinatorics/Counting.v` | original [10] |
| `theories/Combinatorics/FinArith.v` | original [11] |
| `theories/Combinatorics/FinSumPermute.v` | original (`sum_fin` invariant under permutations, over the kernel's `fin_equiv_hfiber`) |
| `theories/Combinatorics/FiniteSum.v` | original [12] |
| `theories/Combinatorics/FiniteSumRing.v` | original [13] |
| `theories/Combinatorics/FiniteSumTypes.v` | original [69] |
| `theories/Combinatorics/FiniteProduct.v` | original over `Combinatorics/FiniteSum` and `FiniteSumTypes`; statement shapes from Mathlib [165] |
| `theories/Combinatorics/FinSearch.v` | original [70] |
| `theories/Reals/Sum.v` | original [14] |
| `theories/OrderTheory/KnasterTarski.v` | original [15] |
| `theories/OrderTheory/GaloisConnection.v` | original [16] |
| `theories/OrderTheory/ClosureOperator.v` | original [17] |
| `theories/OrderTheory/CompleteLatticeDCPO.v` | original [18] |
| `theories/Numbers/IntRing.v` | original (Stdlib `ring` for `Int` through a decidable Prop-valued equality; axiom-free) |
| `theories/Numbers/IntSign.v` | original (Boolean sign tests on `Int`, invariant under a positive factor; cancellation, antisymmetry) |
| `theories/Numbers/RationalsOrder.v` | original [19] |
| `theories/Numbers/RationalsOrderedField.v` | original (strict order, strictly ordered ring, decidable trichotomy, `isorderedfield_Q`, apartness) |
| `theories/Numbers/RationalsConstructive.v` | original [20] |
| `theories/Numbers/RationalsTactic.v` | original [21] |
| `theories/Numbers/Cuts.v` | original [22] |
| `theories/Numbers/RationalsArchimedean.v` | original (a bound for a fraction by integer cases written through `of_nat`, `Q_archimedean`, `Q_archimedean_scaled`) |
| `theories/Numbers/CutsApprox.v` | original [23] |
| `theories/Numbers/CutsAdd.v` | original (addition with locatedness by approximation, negation and zero; HoTT Book 11.2 definitions, statements only) |
| `theories/Numbers/CutsAddLaws.v` | original [24] |
| `theories/Numbers/RationalsMinMax.v` | original [25] |
| `theories/Numbers/QIntervals.v` | original [26] |
| `theories/Numbers/CutsBox.v` | original (boxes of witnesses, corners above and below, `min4`, `max4`, `corners_disjoint` through a common point) |
| `theories/Numbers/CutsBoxDecide.v` | original (`box_close`, `box_decide`: a coarse box bounds the sides, a narrow box inside it decides) |
| `theories/Numbers/CutsMult.v` | original (`cut_mult` through corner products after the HoTT Book 11.2, statement only; `cut_mult_comm`, `cut_one`) |
| `theories/Numbers/CutsSep.v` | original [27] |
| `theories/Numbers/CutsMultLaws.v` | original (the multiplication laws through `triple_point`, each a separation at one common point) |
| `theories/Numbers/CutsOrder.v` | original [28] |
| `theories/Numbers/CutsOrderAlg.v` | original (monotone addition, `0 < 1`, positive and non-negative products, `cut_archimedean`) |
| `theories/Numbers/CutsInv.v` | original [29] |
| `theories/Numbers/CutsInvLaw.v` | original (`cut_mult_inv_pos` by separation at witness points) |
| `theories/Numbers/CutsRing.v` | original [30] |
| `theories/Numbers/CutsField.v` | original [31] |
| `theories/Numbers/CutsComplete.v` | original [32] |
| `theories/Numbers/CutsApart.v` | original (apartness and the full pseudo-order of cuts, after the HoTT Book 11.2.1, statements only; `cut_not_lt_le`, `cut_neg_pos`, `cut_sub_pos`, `cut_mult_lt_l` moved from `CutsField`) |
| `theories/Numbers/CutsMinMax.v` | original (`cut_min`, `cut_max` and the lattice order; HoTT Book Definition 11.2.7, statement only) |
| `theories/Numbers/CutsApartRing.v` | original (strong extensionality of addition and multiplication, the latter through the first half of Theorem 11.2.4 by a box's signs; HoTT Book 11.2.1, statements only) |
| `theories/Numbers/CutsConstructiveField.v` | original (`cut_recip` by a match on the apartness, Theorem 11.2.4 as `cut_apart_zero_iff_invertible`, `IsField` and `IsConstructiveOrderedField` under `Univalence` alone; HoTT Book 11.2.1, statements only) |
| `theories/Numbers/CutsRationals.v` | original (Lemma 11.2.2 as `lower_iff_Q_cut_lt` and `upper_iff_lt_Q_cut`, shifting by a rational cut, `Q_cut` a ring map with `Q_cut_neg`, `Q_cut_mult` by the box's corner bounds, `of_int_cut`; HoTT Book 11.2.1, p. 379, statements only) |
| `theories/Numbers/CutsConstructiveReals.v` | original (`cof_of_Q_cut`, closeness by rational points, Theorem 11.2.6 as `iscofarchimedean_cut`, the limit of Definition 11.2.10 and Theorem 11.2.12 built as the Book builds it, its closeness through `cut_approx`, and `IsConstructiveReals Cut` under `Univalence` alone; HoTT Book 11.2.1-11.2.2, pp. 379-381, statements only) |
| `theories/Numbers/LocatorScale.v` | original (`locator_transport`, rational multiples `locator_scale` by the sign of the rational, the product bounds `cof_mult_lt_mult`, `mult_lt_cof_mult` and the identity `mult_shift`; Coq-HoTT `Analysis/Locator.v` at `fd312335`, whose `locator_times` is aborted, for the statement only) |
| `theories/Numbers/LocatorTimes.v` | original (`locator_times_pos` by tight bounds of a width fixed by upper bounds, `locator_times` by shifting both factors to positive ones; Coq-HoTT `Analysis/Locator.v` at `fd312335`, statement only) |
| `theories/Hierarchy/OrderedField.v` | original [33] |
| `theories/Hierarchy/OrderedSquares.v` | original [34] |
| `theories/Numbers/DecFieldTactic.v` | original [35] |
| `theories/Numbers/OfInt.v` | original [36] |
| `theories/Numbers/OfQ.v` | original [37] |
| `theories/Numbers/OfQOrder.v` | original [38] |
| `theories/Numbers/LinearForm.v` | original [39] |
| `theories/Numbers/LinearTerm.v` | original [40] |
| `theories/Numbers/LinearConstraint.v` | original [41] |
| `theories/Numbers/FourierMotzkin.v` | original [42] |
| `theories/Numbers/RationalsReduce.v` | original [43] |
| `theories/Numbers/LinarithSound.v` | original [44] |
| `theories/Numbers/Monomial.v` | original [148] |
| `theories/Numbers/LinarithPoly.v` | original [149] |
| `theories/Numbers/LinarithPolyCheck.v` | original [150] |
| `theories/Numbers/LinarithAtoms.v` | original [151] |
| `theories/Numbers/Linarith.v` | original [45] |
| `theories/Numbers/LinarithTests.v` | original [46] |
| `theories/Experiments/SpecEquiv.v` | original |
| `theories/Reals/Axioms.v` | original [47] |
| `theories/Reals/Derived.v` | original (the derived ring and order laws, `Rle` a proposition; split from `Reals/Axioms` on 2026-10-23, known defect S2-11) |
| `theories/Reals/Order.v` | original (decidable paths and non-zero from order are the ordered-field lemmas at `R`) |
| `theories/Reals/Inequalities.v` | original [48] |
| `theories/Reals/Pow.v` | original [49] |
| `theories/Reals/MinMax.v` | original [50] |
| `theories/Reals/Parts.v` | original [71] |
| `theories/Reals/Abs.v` | original (`Rabs` by the sign; Stdlib `Rbasic_fun` names) |
| `theories/Reals/AbsTriangle.v` | original (the triangle inequalities; Stdlib `Rbasic_fun` names) |
| `theories/Reals/Dist.v` | original (`Rdist x y := Rabs (x - y)`; Stdlib `Rfunctions` names; two half steps, `Rdist_halves`, since S5-7) |
| `theories/Reals/Completeness.v` | original [51] |
| `theories/Reals/Archimedean.v` | original (the terms `/ INR (S n)` eventually below any positive `eps`; Stdlib `RIneq`, `Rlimit` names) |
| `theories/Reals/Ring.v` | original (axiom-free since 2026-10-17: `Req` by decidable cases) |
| `theories/Numbers/IntAbs.v` | original (`int_abs : Int -> nat` and its laws; statement list from Stdlib `Z.abs_nat`, `Zabs2Nat`) |
| `theories/NumberTheory/IntDivides.v` | original [52] |
| `theories/NumberTheory/IntGcd.v` | original (the gcd as the kernel's `nat_gcd` of absolute values; statement list from Stdlib `Zis_gcd`, `Z.gcd_*`) |
| `theories/NumberTheory/IntBezout.v` | original [53] |
| `theories/Combinatorics/PermutationCons.v` | original [54] |
| `theories/NumberTheory/PrimeDivides.v` | original [55] |
| `theories/NumberTheory/InfinitePrimes.v` | original [56] |
| `theories/NumberTheory/PrimeFactorization.v` | original (the kernel's existence of factorisations over `list_prod`, uniqueness up to `Permutation`, axiom-free) |
| `theories/NumberTheory/IntMod.v` | original [57] |
| `theories/NumberTheory/IntModUnits.v` | original (units of `zmod n` are the classes coprime to `n`; shape from Mathlib `ZMod.isUnit_iff_coprime`) |
| `theories/NumberTheory/IntModField.v` | original [58] |
| `theories/NumberTheory/IntResidue.v` | original (least residues, computing; statement list from Stdlib `Z.mod_pos_bound`, `Z.mod_unique`) |
| `theories/NumberTheory/IntModFinite.v` | original [59] |
| `theories/NumberTheory/Totient.v` | original [60] |
| `theories/NumberTheory/Euler.v` | original [61] |
| `theories/Combinatorics/ListNoDup.v` | original (lists without repetition; statement list from Stdlib `NoDup`, `Permutation_NoDup`) |
| `theories/NumberTheory/WilsonResidues.v` | original [62] |
| `theories/NumberTheory/Wilson.v` | original [63] |
| `theories/NumberTheory/IntCRT.v` | original, section 9's `ChineseRemainder` specialised [64] |
| `theories/NumberTheory/IntModCRT.v` | original [65] |
| `theories/Combinatorics/FinInjective.v` | original over the kernel's `fin_transpose_last_with` and `unfunctor_sum_l`; statement shape from [66] |
| `theories/Hierarchy/Subsets.v` | original over `HPropLattice`, `CompleteLattice` and the lattice classes [67] |
| `theories/Hierarchy/DecField.v` | original over `Hierarchy/Field` [68] |
| `theories/TypeTheory/Rewriting.v` | original over `Combinatorics/GraphPaths` [72] |
| `theories/TypeTheory/RewritingDiamond.v` | original over `TypeTheory/Rewriting` [73] |
| `theories/TypeTheory/NormalForm.v` | original over `TypeTheory/Rewriting` and `OrderTheory/WellFounded` [74] |
| `theories/TypeTheory/Newman.v` | original over `TypeTheory/NormalForm` [75] |
| `theories/TypeTheory/Binding.v` | original [76] |
| `theories/TypeTheory/Substitution.v` | original over `TypeTheory/Binding` [77] |
| `theories/TypeTheory/TermSet.v` | original over `TypeTheory/Binding` and the kernel's `Types.IWType` [78] |
| `theories/TypeTheory/TermAlgebra.v` | original over `TermSet`, `Categories/FunctorAlgebra` and `ProductCategory` [79] |
| `theories/TypeTheory/SyntaxMonad.v` | original over `Substitution`, `TermSet` and `Categories/RelativeKleisli` [80] |
| `theories/Categories/PointwiseLan.v` | original over `Categories/KanExtension` [81] |
| `theories/Categories/PointwiseLanSets.v` | original over `LanSets` and `PointwiseLan` [81] |
| `theories/Categories/LanSkewMonoidal.v` | original over `PointwiseLan` and `SkewMonoidal` [82] |
| `theories/Categories/RelativeSkewMonoid.v` | original over `RelativeMonad`, `SkewMonoid` and `LanSkewMonoidal` [83] |
| `theories/Categories/RelativeSkewRoundTrip.v` | original over `RelativeSkewMonoid` [83] |
| `theories/TypeTheory/SyntaxSkewMonoid.v` | original over `SyntaxMonad` and `Categories/RelativeSkewMonoid` [84] |
| `theories/Categories/RelativeModuleConstructions.v` | original over `RelativeModule` and `RelativeMonadMor` [85] |
| `theories/TypeTheory/SyntaxModule.v` | original over `SyntaxMonad` and `Categories/RelativeModuleConstructions` [86] |
| `theories/TypeTheory/SignatureMorphism.v` | original over `Substitution` and `Categories/RelativeMonadMor` [87] |
| `theories/TypeTheory/CwF.v` | original over `Categories/Elements` and `Terminal` [88] |
| `theories/TypeTheory/CwFFamilies.v` | original over `CwF` [89] |
| `theories/TypeTheory/CwFSimple.v` | original over `CwF`, `Categories/BinProduct` and `Presheaf` [90] |
| `theories/TypeTheory/NaturalModel.v` | original over `CwF` and `Categories/NaturalTransformation` [91] |
| `theories/TypeTheory/NaturalModelCwF.v` | original over `NaturalModel`, `CwF` and `Categories/Elements` [92] |
| `theories/TypeTheory/NaturalModelRoundTrip.v` | original over `NaturalModelCwF` and `Categories/Presheaf` [92] |
| `theories/TypeTheory/NaturalModelUniverse.v` | original over `NaturalModel` and `Categories/Yoneda` [93] |
| `theories/TypeTheory/NaturalModelPullback.v` | original over `NaturalModel`, `Categories/Yoneda` and `Equalizer` [94] |
| `theories/TypeTheory/TypeCategory.v` | original over `CwF` and `Categories/Equalizer` [95] |
| `theories/TypeTheory/TypeCategoryOfModel.v` | original over `TypeCategory` and `NaturalModel` [96] |
| `theories/TypeTheory/TypeCategoryLift.v` | original over `TypeCategory` and `Categories/Equalizer` [97] |
| `theories/TypeTheory/SectionTerms.v` | original over `TypeCategoryLift` and `Categories/NaturalTransformation` [98] |
| `theories/TypeTheory/ModelOfTypeCategory.v` | original over `SectionTerms`, `NaturalModel` and `TypeCategoryOfModel` [99] |
| `theories/TypeTheory/TermStructure.v` | original over `NaturalModel`, `TypeCategoryOfModel` and `ModelOfTypeCategory` [100] |
| `theories/TypeTheory/TermStructurePath.v` | original over `TermStructure` [101] |
| `theories/TypeTheory/TermStructureIso.v` | original over `TermStructurePath` and `ModelOfTypeCategory` [102] |
| `theories/TypeTheory/TypeCategoryEquiv.v` | original over `TermStructureIso` [103] |
| `theories/TypeTheory/ComprehensionTypeCat.v` | original over `ComprehensionCat`, `TypeCategoryLift` and `Categories/ElementsFibration` [104] |
| `theories/TypeTheory/CwFUnit.v` | original over `CwF` [105] |
| `theories/TypeTheory/CwFIdentity.v` | original over `CwF` [106] |
| `theories/TypeTheory/CwFFamiliesUnitId.v` | original over `CwFFamilies`, `CwFUnit` and `CwFIdentity` [107] |
| `theories/TypeTheory/CwFWeaken.v` | original over `CwF`, `CwFFamilies` and `NaturalModelCwF` [108] |
| `theories/TypeTheory/CwFSigma.v` | original over `CwFWeaken` [109] |
| `theories/TypeTheory/CwFFamiliesSigma.v` | original over `CwFFamilies` and `CwFSigma` [110] |
| `theories/TypeTheory/CwFPi.v` | original over `CwFWeaken` and `NaturalModelCwF` [111] |
| `theories/TypeTheory/CwFFamiliesPi.v` | original over `CwFFamilies` and `CwFPi` [112] |
| `theories/TypeTheory/CwFUniverse.v` | original over `CwFUnit` and `CwFWeaken` [113] |
| `theories/TypeTheory/CwFUniverseHierarchy.v` | original over `CwFUniverse` [114] |
| `theories/TypeTheory/CwFFamiliesUniverse.v` | original over `CwFFamiliesUnitId` and `CwFUniverseHierarchy` [115] |
| `theories/TypeTheory/CwFUniverseCodes.v` | original over `CwFPi` and `CwFUniverse` [166] |
| `theories/TypeTheory/CwFUniverseSigma.v` | original over `CwFSigma` and `CwFUniverseCodes` [168] |
| `theories/TypeTheory/CwFUniverseStr.v` | original over `CwFUniverse`, `CwFUniverseCodes` and `CwFUniverseSigma` [205] |
| `theories/TypeTheory/CwFFamiliesUniverseCodes.v` | original over `CwFFamiliesPi`, `CwFFamiliesSigma`, `CwFFamiliesUniverse` and `CwFUniverseSigma` [167] |
| `theories/TypeTheory/CwFCalculus.v` | original [169], [176], [178], [181], [184], [202] |
| `theories/TypeTheory/CwFCalculusBoundary.v` | original over `CwFCalculus` [170], [202] |
| `theories/TypeTheory/CwFTermClasses.v` | original [171] |
| `theories/TypeTheory/CwFTermCategory.v` | original over `CwFCalculusBoundary` and `CwFTermClasses` [172], [203] |
| `theories/TypeTheory/CwFTermTypes.v` | original over `CwFTermCategory` [173], [203] |
| `theories/TypeTheory/CwFTermTerms.v` | original over `CwFTermTypes` [174], [203] |
| `theories/TypeTheory/CwFTermModel.v` | original over `CwF` and `CwFTermTerms` [175], [203] |
| `theories/TypeTheory/CwFTermUnitId.v` | original over `CwFUnit`, `CwFIdentity` and `CwFTermModel` [177], [203] |
| `theories/TypeTheory/CwFTermPi.v` | original over `CwFWeaken` and `CwFTermModel` [179], [203] |
| `theories/TypeTheory/CwFTermLam.v` | original over `CwFPi` and `CwFTermPi` [180], [184], [203] |
| `theories/TypeTheory/CwFTermSigma.v` | original over `CwFSigma` and `CwFTermPi` [182], [184], [203] |
| `theories/TypeTheory/CwFTermProj.v` | original over `CwFSigma`, `CwFTermPi` and `CwFTermSigma` [183], [184], [203] |
| `theories/TypeTheory/CwFTelescope.v` | original over `CwF` [185] |
| `theories/TypeTheory/CwFInterp.v` | original over `CwFCalculus`, `CwFTelescope` and the structures of `CwFUnit`, `CwFIdentity`, `CwFPi`, `CwFSigma` and `CwFUniverseStr` [185], [205] |
| `theories/TypeTheory/CwFSound.v` | original over `CwFInterp` [186], [206] |
| `theories/TypeTheory/CwFSoundSub.v` | original over `CwFSound`, `CwFWeaken` and `NaturalModelCwF` [186], [206] |
| `theories/TypeTheory/CwFSoundUnitId.v` | original over `CwFSoundSub` and the structures of `CwFUnit`, `CwFIdentity` [187], [206] |
| `theories/TypeTheory/CwFSoundPi.v` | original over `CwFSoundSub`, `CwFWeaken` and the structure of `CwFPi` [187], [206] |
| `theories/TypeTheory/CwFValueSigma.v` | original over `CwFSound`, `CwFWeaken` and the structure of `CwFSigma`; split from `CwFSoundSigma` 2026-10-28 (S17-4) [188], [206] |
| `theories/TypeTheory/CwFSoundSigma.v` | original over `CwFSoundPi`, `CwFValueSigma` and the structure of `CwFSigma` [188], [206] |
| `theories/TypeTheory/CwFValueUniv.v` | original over `CwFSoundUnitId` and the structures of `CwFUniverseStr` [206] |
| `theories/TypeTheory/CwFSoundUniv.v` | original over `CwFValueUniv` and the structures of `CwFUniverseStr` [207] |
| `theories/TypeTheory/CwFSoundCodes.v` | original over `CwFSoundPi`, `CwFValueSigma`, `CwFSoundUniv` and the codes of `CwFUniverseCodes`, `CwFUniverseSigma` [207] |
| `theories/TypeTheory/CwFSoundness.v` | original over `CwFSound`, `CwFSoundSub`, `CwFSoundUnitId`, `CwFSoundPi`, `CwFSoundSigma`, `CwFSoundUniv` and `CwFSoundCodes` [188], [206], [207] |
| `theories/TypeTheory/CwFTermInterp.v` | original over `CwFSoundness`, `CwFTermTypes` and `Hierarchy/UniqueChoice` [189], [208] |
| `theories/TypeTheory/CwFTermInterpSub.v` | original over `CwFTermInterp`, `CwFTermTerms` and `CwFTermUnitId` [189], [208] |
| `theories/TypeTheory/CwFTermInterpLaws.v` | original over `CwFTermInterpSub` and `CwFTermModel` [190], [208] |
| `theories/TypeTheory/CwFTermMor.v` | original over `CwFTermInterpLaws` and `CwFMorphism` [190], [208] |
| `theories/TypeTheory/CwFMorUnitId.v` | original over `CwFMorphism`, `CwFUnit` and `CwFIdentity` [191] |
| `theories/TypeTheory/CwFTermMorUnitId.v` | original over `CwFTermMor`, `CwFMorUnitId` and `CwFTermUnitId` [191], [212] |
| `theories/TypeTheory/CwFMorPi.v` | original over `CwFMorphism` and `CwFPi` [192] |
| `theories/TypeTheory/CwFTermMorPi.v` | original over `CwFTermMor`, `CwFMorPi` and `CwFTermLam` [192], [212] |
| `theories/TypeTheory/CwFMorSigma.v` | original over `CwFMorphism`, `CwFMorPi`, `CwFTransport`, `CwFWeaken` and `CwFSigma` [193] |
| `theories/TypeTheory/CwFTermMorSigma.v` | original over `CwFTermMor`, `CwFMorSigma` and `CwFTermProj` [193], [212] |
| `theories/TypeTheory/CwFTermMorUniv.v` | original over `CwFTermMor`, `CwFMorUniv`, `CwFMorUnivCodes`, `CwFValueUniv` and `CwFTermUniv` [209] |
| `theories/TypeTheory/CwFTermMorUnivCodes.v` | original over `CwFTermMorUniv`, `CwFTermInterpLaws` and `CwFTermUnivCodes` [209] |
| `theories/TypeTheory/CwFMorAgree.v` | original over `CwFMorphism`, `CwFTransport`, `CwFMorUnitId` and `CwFMorSigma` [194] |
| `theories/TypeTheory/CwFMorAgreeExt.v` | original over `CwFMorAgree`, `CwFWeaken` and `CwFMorSigma` [194] |
| `theories/TypeTheory/CwFMorAgreeUnitId.v` | original over `CwFMorAgree`, `CwFMorUnitId`, `CwFUnit` and `CwFIdentity` [195] |
| `theories/TypeTheory/CwFMorAgreePi.v` | original over `CwFMorAgreeExt`, `CwFMorPi` and `CwFPi` [195] |
| `theories/TypeTheory/CwFMorAgreeSigma.v` | original over `CwFMorAgreeExt`, `CwFMorSigma` and `CwFSigma` [195] |
| `theories/TypeTheory/CwFTermAgree.v` | original over `CwFMorAgree`, `CwFTermModel` and `CwFCalculusBoundary` [196], [210] |
| `theories/TypeTheory/CwFTermAgreeSub.v` | original over `CwFTermAgree`, `CwFMorAgreeExt` and `CwFWeaken` [196], [210] |
| `theories/TypeTheory/CwFTermAgreeUnitId.v` | original over `CwFTermAgree`, `CwFMorAgreeUnitId` and `CwFTermUnitId` [197], [210] |
| `theories/TypeTheory/CwFTermAgreePi.v` | original over `CwFTermAgree`, `CwFMorAgreePi` and `CwFTermLam` [197], [210] |
| `theories/TypeTheory/CwFTermAgreeSigma.v` | original over `CwFTermAgree`, `CwFMorAgreeSigma` and `CwFTermProj` [197], [210] |
| `theories/TypeTheory/CwFTermAgreeCtx.v` | original over `CwFTermAgree` and `CwFCalculusBoundary` [198], [210] |
| `theories/TypeTheory/CwFTermAgreeUniv.v` | original over `CwFTermAgree`, `CwFMorAgreeUniv`, `CwFMorAgreeUnivCodes` and `CwFTermUnivCodes` [210], [211] |
| `theories/TypeTheory/CwFTermUnique.v` | original over `CwFTermAgreeSub`, `CwFTermAgreeUnitId`, `CwFTermAgreePi`, `CwFTermAgreeSigma` and `CwFTermAgreeCtx`, mirroring `CwFSoundness` [198], [211] |
| `theories/TypeTheory/CwFTermInitial.v` | original over `CwFTermUnique`, `CwFTermMorUnitId`, `CwFTermMorPi` and `CwFTermMorSigma` [198], [211] |
| `theories/TypeTheory/CwFTermUniqueUniv.v` | original over `CwFTermUnique` and `CwFTermAgreeUniv` [211] |
| `theories/TypeTheory/CwFMorPath.v` | original over `CwFMorAgree` and `Categories/FunctorPath` [199] |
| `theories/TypeTheory/CwFTermContr.v` | original over `CwFTermInitial` and `CwFMorPath` [199] |
| `theories/TypeTheory/CwFTermInitialUniv.v` | original over `CwFTermUniqueUniv`, `CwFTermMorUniv`, `CwFTermMorUnivCodes` and `CwFMorPath`, mirroring `CwFTermContr` [212] |
| `theories/TypeTheory/CwFMorUniv.v` | original over `CwFMorphism` and `CwFUniverse` [200] |
| `theories/TypeTheory/CwFMorAgreeUniv.v` | original over `CwFMorAgree`, `CwFMorUniv` and `CwFUniverse` [200] |
| `theories/TypeTheory/CwFMorUnivCodes.v` | original over `CwFMorUniv`, `CwFUniverseCodes` and `CwFUniverseSigma` [201] |
| `theories/TypeTheory/CwFMorAgreeUnivCodes.v` | original over `CwFMorAgreeUniv` and `CwFMorUnivCodes` [201] |
| `theories/TypeTheory/CwFTermUniv.v` | original over `CwFUniverse`, `CwFTermModel` and `CwFTermUnitId` [204] |
| `theories/TypeTheory/CwFTermUnivCodes.v` | original over `CwFUniverseCodes`, `CwFUniverseSigma`, `CwFTermLam`, `CwFTermProj` and `CwFTermUniv` [204], [205] |
| `theories/TypeTheory/PresheafTypes.v` | original over `Categories/Presheaf` and `Elements` [116] |
| `theories/TypeTheory/PresheafTerms.v` | original over `PresheafTypes` [117] |
| `theories/TypeTheory/PresheafCwF.v` | original over `CwF` and `PresheafTerms` [118] |
| `theories/TypeTheory/CwFMorphism.v` | original over `CwF` [119] |
| `theories/TypeTheory/CwFFamiliesMorphism.v` | original over `CwFMorphism` and `CwFFamiliesUniverse` [120] |
| `theories/TypeTheory/CwFRenaming.v` | original over `CwF` and `SyntaxMonad` [121] |
| `theories/TypeTheory/UnitypedTuples.v` | original over `CwFRenaming` and `CwFWeaken` [122] |
| `theories/TypeTheory/CwFRenamingInitial.v` | original over `CwFMorphism`, `CwFTransport` and `UnitypedTuples` [123] |
| `theories/TypeTheory/CwFTransport.v` | original over `CwFMorphism` and `CwFWeaken` [124] |
| `theories/TypeTheory/SimplyTyped.v` | original over `CwF` and `CwFRenaming` [125] |
| `theories/TypeTheory/FreeSCwF.v` | original over `SimplyTyped` [126] |
| `theories/TypeTheory/SimplyTypedTuples.v` | original over `FreeSCwF` and `CwFTransport` [127] |
| `theories/TypeTheory/FreeSCwFInitial.v` | original over `CwFMorphism` and `SimplyTypedTuples` [128] |
| `theories/TypeTheory/SimpleTypes.v` | original [129] |
| `theories/TypeTheory/SimpleLambda.v` | original over `SimpleTypes` and `FreeSCwF` [130] |
| `theories/TypeTheory/SimpleLambdaSubst.v` | original over `SimpleLambda` [131] |
| `theories/TypeTheory/CwFArrow.v` | original over `SimplyTyped` and `CwFWeaken` [132] |
| `theories/TypeTheory/SimpleConversion.v` | original over `SimpleLambdaSubst` [133] |
| `theories/TypeTheory/SimpleLambdaQuot.v` | original over `SimpleConversion` [134] |
| `theories/TypeTheory/SimpleNormal.v` | original over `SimpleLambda` and `Binding`'s `LamTree`, following Abel, Habilitationsschrift [215] |
| `theories/TypeTheory/SimpleNbEModel.v` | original over `SimpleNormal`, following Abel, Habilitationsschrift, and Fiore (PPDP 2002) [216] |
| `theories/TypeTheory/SimpleNbE.v` | original over `SimpleNbEModel` and `SimpleLambdaQuot` [216] |
| `theories/TypeTheory/SimpleNbESound.v` | original over `SimpleNbE`, following Abel, Habilitationsschrift [217] |
| `theories/TypeTheory/Reducibility.v` | original over `CwF` and `Categories/Glue`, following Coquand, arXiv 1810.09367v1 [218] |
| `theories/TypeTheory/ReducibilityCwF.v` | original over `Reducibility`, `CwFWeaken` and `CwFMorphism`, following Coquand, arXiv 1810.09367v1 [219] |
| `theories/TypeTheory/ReducibilityPi.v` | original over `ReducibilityCwF` and `CwFPi`, following Coquand, arXiv 1810.09367v1 [220] |
| `theories/TypeTheory/ReducibilityLam.v` | original over `ReducibilityPi` and `CwFMorPi`, following Coquand, arXiv 1810.09367v1 [221] |
| `theories/TypeTheory/CartesianCube.v` | original over `SyntaxMonad`, `RelativeKleisli` and `FinArith`, following Buchholtz and Morehouse, arXiv 1701.08189v2 [222] |
| `theories/TypeTheory/CubicalSet.v` | original over `CartesianCube`, `Presheaf` and `Yoneda`, following Buchholtz and Morehouse, arXiv 1701.08189v2 [223] |
| `theories/Categories/RelativeKleisliMor.v` | original over `RelativeMonadMor` and `RelativeKleisli`, following Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 [224] |
| `theories/TypeTheory/MonotoneBool.v` | original over `Hierarchy/FinSets`, following Buchholtz and Morehouse, arXiv 1701.08189v2 [225] |
| `theories/TypeTheory/DedekindCube.v` | original over `MonotoneBool`, `CubicalSet` and `RelativeKleisliMor`, following Buchholtz and Morehouse, arXiv 1701.08189v2 [225] |
| `theories/TypeTheory/DeMorganBool.v` | original over `MonotoneBool`, following Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1 [226] |
| `theories/TypeTheory/DeMorganCube.v` | original over `DeMorganBool`, `DedekindCube` and `RelativeKleisliMor`, following Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, and Buchholtz and Morehouse, arXiv 1701.08189v2 [227] |
| `theories/TypeTheory/LatticeTerm.v` | original over `MonotoneBool` and `DedekindCube`, following Buchholtz and Morehouse, arXiv 1701.08189v2 [228] |
| `theories/Categories/ObjectPower.v` | original over `BinProduct`, `Terminal` and `CartesianMonoidal` [229] |
| `theories/TypeTheory/CubeUniversal.v` | original over `CartesianCube` and `Categories/ObjectPower`, following Angiuli et al., MSCS 31(4) (2021) [229] |
| `theories/TypeTheory/CubeSieve.v` | original over `CartesianCube`, following Orton and Pitts, arXiv 1712.04864v4 [230] |
| `theories/TypeTheory/CubeCofibration.v` | original over `CubeSieve`, following Angiuli et al., MSCS 31(4) (2021), and Orton and Pitts, arXiv 1712.04864v4 [230] |
| `theories/TypeTheory/PresheafLift.v` | original over `PresheafCwF` and `CwFWeaken`, following Hofmann (1997) [231] |
| `theories/TypeTheory/PresheafSigma.v` | original over `PresheafLift`, following Hofmann (1997) [231] |
| `theories/TypeTheory/PresheafSigmaPair.v` | original over `PresheafSigma` and `CwFSigma`, following Hofmann (1997) [231] |
| `theories/TypeTheory/LambdaCwF.v` | original over `SimpleLambdaQuot` and `CwFArrow` [135] |
| `theories/TypeTheory/CwFArrowLaws.v` | original over `CwFArrow` and `CwFWeaken` [136] |
| `theories/TypeTheory/LambdaInterp.v` | original over `CwFArrowLaws`, `SimplyTypedTuples` and `SimpleConversion` [137] |
| `theories/TypeTheory/LambdaCwFMor.v` | original over `LambdaInterp`, `LambdaCwF` and `CwFMorphism` [138] |
| `theories/TypeTheory/FreeLambdaMor.v` | original over `FreeSCwF`, `LambdaCwF` and `CwFMorphism` [139] |
| `theories/TypeTheory/LambdaCwFInitial.v` | original over `LambdaCwFMor`, `FreeLambdaMor` and `FreeSCwFInitial` [140] |
| `theories/Hierarchy/CompleteField.v` | original [141] |
| `theories/Reals/Model.v` | original [142] |
| `theories/Numbers/CutsModel.v` | original [143] |
| `theories/Numbers/OfQConstructive.v` | original over `Numbers/OfQ` [144] |
| `theories/Numbers/ConstructiveReals.v` | original over `Numbers/OfQConstructive` [145] |
| `theories/Numbers/ApproxIVTSteps.v` | original [146] |
| `theories/Numbers/ApproxIVT.v` | original over `Numbers/ConstructiveReals` and `ApproxIVTSteps` [147] |
| `theories/Numbers/BinIntRing.v` | original over `Numbers/BinIntLaws` and `BinIntAssoc` [153] |
| `theories/Categories/WildPreCategory.v` | original over `Categories/Category`, `Functor`, `WildCore` and `WildPaths` [150] |
| `theories/Categories/AbelianEpiStable.v` | original over `Categories/AbelianPullback`, `Exact`, `WildPreCategory`, `WildPullbacks`, `WildAbEnriched` and `WildAbEpiStable` [152] |
| `theories/Categories/Continuity.v` | original over `Categories/Diagram`, `Chain`, `Adjunction` and `AdjunctionMate`, following Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.1, printed p. 158 [154] |
| `theories/Categories/WeaklyInitial.v` | original over `Categories/Diagram`, `Equalizer` and `Terminal`, following Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Lemma A.1, printed p. 172 [155] |
| `theories/Categories/Under.v` | original over `Categories/Comma`, `Continuity` and `Reflection`, following Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Corollary 2.3.7, printed p. 63, and Lemma A.2, printed p. 172 [156] |
| `theories/Categories/GeneralAdjoint.v` | original over `Categories/Under`, `WeaklyInitial` and `Reflection`, following Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.10, printed p. 162, and appendix A [157] |
| `theories/Categories/LimitMonic.v` | original over `Categories/Diagram`, `Equalizer` and `MonicEpi`, following Riehl, *Category Theory in Context*, 2nd ed., author's PDF, section 4.7, printed pp. 178-179 [158] |
| `theories/Categories/SpecialInitial.v` | original over `Categories/LimitMonic`, `WeaklyInitial` and `Continuity`, following Riehl, *Category Theory in Context*, 2nd ed., author's PDF, Lemma 4.7.11, printed p. 179 [159] |
| `theories/Categories/SpecialAdjoint.v` | original over `Categories/SpecialInitial`, `Under` and `Reflection`, following Riehl, *Category Theory in Context*, 2nd ed., author's PDF, Theorem 4.7.10, printed p. 178, and its proof, printed p. 179 [160] |
| `theories/Categories/Glue.v` | original over `Categories/Comma` and `Terminal` [213] |
| `theories/Categories/GlueProducts.v` | original over `Categories/Glue`, `BinProduct` and `Exponential` [213] |
| `theories/Categories/GlueExponential.v` | original over `Categories/GlueProducts` and `CartesianClosed` [213] |
| `theories/Categories/PresheafExponential.v` | original over `Categories/Presheaf` and `CartesianClosed`, following Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.20, printed p. 166 [214] |
| `theories/Combinatorics/SimpleGraph.v` | original (simple graphs on `Fin n`, the handshake lemma; statements after Mathlib `Combinatorics.SimpleGraph.DegreeSum`) |
| `theories/Combinatorics/GraphDelete.v` | original (deleting an edge; statements after Mathlib `Combinatorics.SimpleGraph.DeleteEdges`) |
| `theories/Combinatorics/GraphReach.v` | original over `Combinatorics/GraphPaths` (reachability, decidable by induction on edges) |
| `theories/Combinatorics/GraphComponents.v` | original (components counted by least vertices, not Mathlib's quotient) |
| `theories/Combinatorics/Forests.v` | original (restated: acyclic as every edge a bridge, Mathlib's `isAcyclic_iff_forall_isBridge`) |
| `theories/Combinatorics/GraphWalks.v` | original (walks as a start and a list; crossings and the parity of a walk's degree, after Mathlib `Combinatorics.SimpleGraph.Trails` `IsTrail.even_countP_edges_iff`) |
| `theories/Combinatorics/GraphWalkSplice.v` | original (vertices on a walk, splitting and splicing; after Mathlib `Combinatorics.SimpleGraph.Walk.Decomp`) |
| `theories/Combinatorics/GraphTrails.v` | original (trails, Eulerian walks and the remainder graph; after Mathlib `Combinatorics.SimpleGraph.Trails` and agda-unimath `graph-theory.eulerian-circuits-undirected-graphs`) |
| `theories/Combinatorics/EulerParity.v` | original (the degrees and reach forced by an Eulerian walk; Mathlib `IsEulerian.even_degree_iff`, `card_odd_degree`, `connected_of_forall_not_isIsolated`) |
| `theories/Combinatorics/EulerTrail.v` | original (a trail from the parity of the degrees, closed trails in even graphs; Hierholzer) |
| `theories/Combinatorics/Eulerian.v` | original (Euler's theorem, the converse Mathlib's `Trails` leaves as a TODO; Hierholzer's splicing) |
| `theories/Combinatorics/FinSubsets.v` | original (subsets of `Fin k` as maps to `Bool`: sizes, unions and intersections, splits by a test, search over all subsets; after Mathlib `Data.Finset.Card`) |
| `theories/Combinatorics/FinSubsetsCard.v` | original (the size of a Boolean subset of `Fin k` as the kernel's `fcard` of its members, through `Counting`'s `indicator`; shape of Mathlib `Finset.card_eq_sum_ones`) |
| `theories/Combinatorics/HallCondition.v` | original (neighbourhoods, Hall's condition, decided; systems of distinct representatives give it) |
| `theories/Combinatorics/HallRemove.v` | original (one of two members of a set can be removed keeping Hall's condition, by submodularity of the neighbourhood sizes) |
| `theories/Combinatorics/Hall.v` | original (Hall's theorem by induction on the total size, also with the condition by `fcard`; statement after Mathlib `Combinatorics.Hall.Finite`, whose proof by tight sets is not followed) |
| `theories/Combinatorics/Ramsey.v` | original (homogeneous subsets inside a subset; Erdős–Szekeres's bound `nat_choose (s + t) s` by induction through a member's neighbours and non-neighbours; agda-unimath `univalent-combinatorics.ramsey-theory` states Ramsey sets without proofs, Mathlib has no finite graph Ramsey theorem) |
| `theories/Combinatorics/RamseyFive.v` | original (a test checked on all subsets of `Fin m`, homogeneity tested by search; the 5-cycle has no triangle and no independent triple, so `R(3, 3) = 6`) |
| `theories/Combinatorics/ClassCount.v` | original (the kernel's `finadd` split along a decidable predicate, a sum of multiples of `d` a multiple of `d`; a finite type counted by the classes of a decidable equivalence relation, its solitary points being the one-point classes; shapes from Mathlib `Finset.sum_filter_add_sum_filter_not` and the counting step of `MulAction.card_modEq_card_fixedPoints`, read at `56a00585`; a decidable subset as large as its superset is all of it, added 2026-10-22 for Sylow's theorems) |
| `theories/NumberTheory/PrimitiveRoot.v` | original (a unit modulo a prime `p` of order `p − 1` whose powers are every unit, and every non-zero residue a power of one residue, from `Algebra/CyclicUnits` and `Totient`; statement from Mathlib `ZMod.isCyclic_units_prime` in `RingTheory.ZMod.UnitsCyclic`, read at `56a00585`) |
| `theories/NumberTheory/LegendreEuler.v` | original (for an odd prime `p`, `(a/p) ≡ a^(p/2)`, the symbol multiplicative, `(−1/p) = (−1)^(p/2)`, and `−1` a square exactly when `p/2` is even, from `Algebra/EulerCriterion` and the distinct classes of `−1`, `0`, `1`; statements from Mathlib `legendreSym.eq_pow`, `legendreSym.mul`, `legendreSym.at_neg_one`, `ZMod.exists_sq_eq_neg_one_iff` in `NumberTheory.LegendreSymbol.Basic`, read at `56a00585`) |
| `theories/NumberTheory/GaussFold.v` | original (Gauss's count `μ`, the residues of `ak` folded into `1, …, p/2`, `ak ≡ ±f(k)`, and the fold a permutation of `Fin (p/2)` through `Combinatorics/FinInjective`; statements from Mathlib `ZMod.gauss_lemma` and `Ico_map_valMinAbs_natAbs_eq_Ico_map_id` in `NumberTheory.LegendreSymbol.GaussEisensteinLemmas`, read at `56a00585`) |
| `theories/NumberTheory/GaussLemma.v` | original (Gauss's lemma `(a/p) = (−1)^μ`, by Gauss's product over `Fin (p/2)` with `Combinatorics/FinSumPermute`, then `LegendreEuler`; statement from Mathlib `ZMod.gauss_lemma` in `NumberTheory.LegendreSymbol.GaussEisensteinLemmas`, read at `56a00585`) |
| `theories/NumberTheory/LegendreTwo.v` | original (restated: `(2/p) = (−1)^(p/2 − p/2/2)` for Mathlib's `χ₈ p`; Gauss's count for `a = 2`; `2` a square exactly when the exponent is even; statements from Mathlib `legendreSym.at_two`, `ZMod.exists_sq_eq_two_iff` in `NumberTheory.LegendreSymbol.QuadraticReciprocity`, read at `56a00585`) |
| `theories/NumberTheory/FloorSum.v` | original (a floor `⌊c/d⌋` as the count of `j ≤ g` with `dj ≤ c`; Eisenstein's sum `Σ ⌊ak/p⌋`; the tactic `nat_cring`, natural-number identities through `int_of_nat` and `cring_paths`; the lattice-point count `Σ ⌊qk/p⌋ + Σ ⌊pj/q⌋ = (p/2)(q/2)` by double counting with `sum_fin_swap`; statements from Mathlib `ZMod.div_eq_filter_card`, `ZMod.sum_mul_div_add_sum_mul_div_eq_mul` in `NumberTheory.LegendreSymbol.GaussEisensteinLemmas`, read at `56a00585`) |
| `theories/NumberTheory/Eisenstein.v` | original (Eisenstein's lemma `(a/p) = (−1)^(Σ ⌊ak/p⌋)` for odd `a`, from Gauss's lemma and the identity `aS + 2B = pT + S + μp` summed over the folds of `GaussFold`; statement from Mathlib `ZMod.eisenstein_lemma` in `NumberTheory.LegendreSymbol.GaussEisensteinLemmas`, read at `56a00585`) |
| `theories/NumberTheory/Reciprocity.v` | original (quadratic reciprocity for distinct odd primes, `(q/p)(p/q) = (−1)^((p/2)(q/2))` and `(q/p) = (−1)^((p/2)(q/2)) (p/q)`, by Eisenstein's lemma and the lattice-point count; statements from Mathlib `legendreSym.quadratic_reciprocity`, `quadratic_reciprocity'` in `NumberTheory.LegendreSymbol.QuadraticReciprocity`, read at `56a00585`, whose proof by Gauss sums is not followed) |
| `theories/NumberTheory/NatSqrt.v` | original (the integer square root by stepping up from `0`, `r² ≤ n < (r + 1)²`; a prime is not a square, so `⌊√p⌋² < p`; statements from Mathlib `Nat.sqrt_le'`, `Nat.lt_succ_sqrt'` in `Mathlib.Data.Nat.Sqrt`, read at `56a00585`) |
| `theories/NumberTheory/Thue.v` | original (a pigeonhole for maps `Fin n → Fin k`, `k < n`, through `Combinatorics/FinInjective` and the kernel's `leq_inj_finite`; Thue's lemma, `u ≡ xv (mod p)` with `\|u\|, \|v\| ≤ ⌊√p⌋`, not both `0`, by the pairs of `Fin (m + 1) × Fin (m + 1)` through `Combinatorics/FinArith`) |
| `theories/NumberTheory/TwoSquares.v` | original (Fermat's two-squares theorem for a prime with `p/2` even, from a square root of `−1` by `LegendreEuler` and Thue's lemma; statement from Mathlib `Nat.Prime.sq_add_sq` in `NumberTheory.SumTwoSquares`, read at `56a00585`, whose proof through the Gaussian integers is not followed) |
| `theories/SyntheticHomotopy/HomotopyLESGroups.v` | original (the connecting map of the long exact sequence of homotopy groups a homomorphism from `π_2` on, as `ploops_fun` of a map, and the sequence exact as groups at its inner places; Coq-HoTT's `PiLES` stops at pointed sets) |
| `theories/Hierarchy/DependentChoice.v` | original [161] |
| `theories/Hierarchy/ClassicalOrderedField.v` | original [162] |
| `theories/Hierarchy/LatticeHom.v` | original [163] |
| `theories/Hierarchy/ListPairs.v` | original [164] |

Notes:

1. (folds, sums and products over the naturals below n under the monoid, semiring, ring and ordered-ring classes, with the exchange of two range folds, splitting after the first terms and growth with the length (since S5-4), subtracting a constant from each term (since S5-5); shapes from Mathlib `Finset.sum_range_*`)
2. (the enumeration `diag_pair` of `nat * nat` by diagonals, the inverse of Cantor's pairing `diag_index`, surjective and injective; `tri`; a range fold split into blocks; the fold over the first `tri D` pairs equal to the fold of row folds, over a commutative monoid)
3. (folds, sums and products on the kernel's lists; range folds as list folds over `seq`; `sum_fin` over the kernel's `Fin`)
4. (sums of mapped lists: extensionality under `InList`; under a semiring the pointwise sum, left and right scalar multiples and the constant map, after Mathlib's `List.sum_map_add`, `List.sum_const`)
5. (`list_concat` on the kernel's lists, its `app` and `list_map` laws, the sum of a flattened list under a monoid; `flat_map` with its `list_map` and membership laws, once for `Topology/CompactProduct` and `MDP/PmfFunctor`, since S12-7 (2026-10-22); `for_all_app` moved to `Hierarchy/ListPairs` by the S14-5 fix, 2026-10-24)
6. (two laws of the kernel's `list_map2` with truncating defaults: a second-argument map is a `list_map`, a post-composed function factors out)
7. (the inductive `Permutation` relation on the kernel's lists and the invariance of length, membership, maps, concatenation, reversal and commutative folds; proofs structural so they compute; statement list of Rocq Stdlib `Lists.Permutation`, nothing copied)
8. (`npow` under `Mult`, `One`, preserved by any map preserving products and one, and its laws under the monoid, semiring and ordered-ring classes; shapes from Mathlib `Monoid.npow` and its `pow_*` lemmas)
9. (the binomial theorem under `IsSemiRing` and a commutative multiplication, by Pascal's rule, which the kernel's `nat_choose` satisfies by computation; the row sum of Pascal's triangle; shape of Mathlib `add_pow`)
10. (the kernel's `finadd` is `sum_fin`; cardinalities of decidable subsets of `Fin n` as sums of indicators; shapes from Mathlib `Fintype.card_sigma`, `Finset.card_eq_sum_ones`)
11. (sums, products and sigmas of `Fin` types as `Fin` of the sum, product and `sum_fin`, by induction from the kernel's rearrangements; the statements are UniMath's `weqfromcoprodofstn`, `weqfromprodofstn`, `weqstnsum1`)
12. (`fsum` over a finite type by `merely_rec_hset` through any enumeration, with its extension, zero and sum laws; since 2026-10-19 a family vanishing away from one point sums to its value there; since 2026-10-20 a double sum may be taken in either order, `sum_fin_swap` and `fsum_swap` moved from `Algebra/PairSums` and `LinearAlgebra/FunSum`; since 2026-10-20 a sum of `n` copies of `x` is `npow x n`, moved from `Algebra/FiniteAbelianPower`)
13. (in a ring a constant factor comes out of `sum_fin` and `fsum` on either side, and sums commute with negation and difference; in an ordered ring sums are monotone, non-negative on non-negative terms and bound each such term; 2026-10-20, from the copies in `Algebra/Matrix`, `LinearAlgebra/PermSum`, `Analysis/Taylor2`, `Analysis/VectorBounds`, `LinearAlgebra/EuclideanNorm`, `Probability/FiniteSpace` and `MDP/FiniteSelect`; shapes from Mathlib `Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Finset.single_le_sum`; a constant sums to `of_nat n` times itself, from the copies in `Probability/FiniteSpace` and `Topology/Hilbert`, 2026-10-20, shape from `Finset.sum_const`; a sum of non-negative terms is zero only when each term is, moved from `LinearAlgebra/EuclideanNorm` 2026-10-21, shape from `Finset.sum_eq_zero_iff_of_nonneg`)
14. (`sum_f_R0` and the Stdlib `PartSum` names the StatProofBook route uses, each one application of RangeSum; nothing copied)
15. (least and greatest fixpoints of a monotone endomap of a complete lattice; shapes from Mathlib `Order.FixedPoints`)
16. (adjunctions between `IsPartialOrder` carriers; monotonicity, unit and counit, triple identities, uniqueness of each adjoint, identity, composition, the opposite order; shapes from Mathlib `Order.GaloisConnection`)
17. (closure and kernel operators, closed elements, both from a Galois connection, the connection of a closure operator onto its closed elements; shapes from Mathlib `Order.Closure`)
18. (the `sup` of a complete lattice is a least upper bound in `DCPOs`' sense, so a complete lattice is a DCPO; 2026-10-20)
19. (comparison tests on fractions descended to `Q` by `Quotient_rec2`; the orders decidable by computation; total order, ordered ring)
20. (the rationals as a constructive ordered field of HoTT Book section 11.2, through `isconstructiveorderedfield_decidable`, with the meet and join of `RationalsMinMax`)
21. (Stdlib `ring` and `field` for `Q` through a decidable Prop equality, after `Numbers/IntRing` and `Reals/Ring`; the midpoint and density)
22. (two-sided Dedekind cuts after the HoTT Book's definition 11.2.1, statements only; paths of cuts under Univalence, the cuts a set, the rational cuts)
23. (the HoTT Book's approximation lemma for cuts, statement only: locatedness stepped by induction and the Archimedean property)
24. (commutativity and associativity through sums of predicates, unit by roundedness, inverses by approximation, each a `path_cut`)
25. (mixed strict and non-strict order lemmas on Q for transitivity, rewriting, products by a factor of known sign, inverses, min and max, its lemmas on sums and negation removed on 2026-10-20 for `linarith` (defect S2-5); the strict-order helpers moved here from `CutsApprox` and `CutsAdd`; since 2026-10-20 the nine that `Hierarchy/OrderedRing`, `OrderedField` and `OrderedSquares` prove generically are those lemmas at Q, and `Q_min` and `Q_max` are `dec_min` and `dec_max` at Q, a lattice order)
26. (a product of interval points lies above and below corner products, by sign cases; `prod_bound`; `diff_bound` over a box)
27. (`cut_eq_sep`: equality of cuts from separation by roundedness and locatedness; `below_point`, `above_point`; common points of witness intervals)
28. (`cut_lt` by a rational between, `cut_le` by inclusion of lower predicates, after the HoTT Book 11.2, statements only; irreflexive, transitive, cotransitive, partial order, rational cuts)
29. (reciprocal lemmas on Q; `cut_inv_pos` for a cut above zero, after the HoTT Book 11.2, statement only; locatedness at the reciprocals)
30. (operation and order instances on `Cut`; the abelian group, multiplicative monoid and commutative ring under Univalence; `Q_cut_plus`, `of_nat_cut`)
31. (under the section hypotheses `ExcludedMiddle` and `Univalence`: trichotomy, the inverse, a decidable field and an Archimedean strictly ordered ring; since S2-13 (2026-10-24) an application of `Hierarchy/ClassicalOrderedField` to `CutsConstructiveField`, where it first built the inverse by cases on the cuts' own lemmas; `Print Assumptions` of `cuts_model` unchanged, only the kernel's gated axioms)
32. (under `ExcludedMiddle`: completeness in the shape of `Reals/Completeness`; the bound's predicates decided to `Unit` or `Empty` to stay in the cuts' universe without resizing)
33. (mixed transitivity, the sign of a difference, sums of positive elements, decidable paths from trichotomy, positivity of inverses; Mathlib's `lt_of_lt_of_le`, `sub_pos`, `inv_pos` for the statement list)
34. (differences, monotone multiplication, the product of two non-negative increasing pairs (since S5-7), squares in an ordered field; Mathlib's `sub_nonneg`, `mul_self_nonneg`, `mul_self_eq_zero`, `abs_le_of_sq_le_sq`, `mul_le_mul` for the statement list), added 2026-10-18 for section 11's inner products
35. (Stdlib `ring` and `field` for any commutative ring or decidable field with decidable paths, generic in the carrier after `Numbers/IntRing` and `Reals/Ring`; a registering section unsets universe polymorphism)
36. (`of_int` into any ring by the sign, the ring-map laws by the kernel's `Int_ind`, monotone and injective into a strictly ordered ring; statement list of Coq-HoTT `Classes.interfaces.integers` and Mathlib's `Int.cast`)
37. (fraction identities as chains of the field laws in a polymorphic section (by `dec_field` in a monomorphic one until 2026-10-21); `of_Q` into any ordered field by `Quotient_rec` with the ring-map laws and inverses, the latter by uniqueness of inverses; statement list of Coq-HoTT `Classes.interfaces.rationals` and Mathlib's `Rat.cast`)
38. (`of_Q` strictly monotone, reflecting both orders and injective; statement list of Coq-HoTT `Classes.orders.fields`, `Classes.theory.rationals` and Mathlib's `Rat.cast_strictMono`)
39. (linear forms over `Q` as a constant and a coefficient list, their operations and denotation in an ordered field through `of_Q`, the ring identities as chains of the ring laws in a polymorphic section (by `dec_ring` in a monomorphic one until 2026-10-21); shape of Rocq Stdlib `micromega/RingMicromega`, `EnvRing` only)
40. (the syntax of linear terms, its denotation and normalisation to a linear form with soundness, inverses of atom-free terms as constants; shape of Stdlib `EnvRing`'s `PExpr`, `norm_aux_spec` only)
41. (strict and non-strict constraints over linear forms, positive combinations and the contradiction test, with soundness; the certificate idea of Rocq Stdlib `micromega/Fourier`, `RingMicromega`'s `checker` only)
42. (Fourier-Motzkin elimination over `Q`, the refutation sound in any ordered field; coefficients reduced by `Numbers/RationalsReduce` after every step; examples computed by conversion; soundness only)
43. (a fraction divided by the gcd of numerator and denominator, the candidate kept only when a cross-multiplied test passes; `Q_reduce` the identity on `Q`, so the unary integers of a long computation stay small)
44. (hypotheses as pairs of linear terms, the reflective soundness theorem, negation of the goal by trichotomy; Rocq Stdlib `Lra`'s design in outline only)
45. (the tactic `linarith` over any `IsOrderedField`: Ltac reification whose denotation is the goal up to conversion, atoms for inverses of non-constant terms and, before a third attempt that distributes products over sums (2026-10-22), for products of two non-constant factors, the check by `vm_compute`; the user interface of Rocq Stdlib `Lra`, the name of Mathlib's `linarith`; no plugin)
46. (eighteen lemmas of `Reals/Order` and `Reals/Inequalities` restated over any ordered field and each proved by one `linarith`, with examples of scalars and atoms, halves and thirds as inverses of constants, and quarters in several hypotheses; products distributed over sums, monomials up to the order of their factors, 2026-10-22)
47. (since 2026-10-17 one structure axiom, `IsArchimedeanField R`, and eight for the type and operations; the laws of Stdlib's `Raxioms.v` are projections under Stdlib's names)
48. (positivity and cancellation lemmas, opposites, two-sided addition (with `Rplus_le_lt_compat` since S5-7) and right multiplication, the non-negative square, after Stdlib's RIneq names; since 2026-10-19 the statements that `Hierarchy/OrderedRing`, `OrderedField` and `OrderedSquares` prove generically are those lemmas at `R`)
49. (since 2026-10-17 a facade: `pow` is `Hierarchy/Power`'s `npow` at `R`, the Rocq Stdlib `Rfunctions` names projections; Bernoulli's inequality)
50. (`Rmax`, `Rmin` as `Hierarchy/DecidablePseudoOrder`'s `dec_max`, `dec_min` at `R`, with `R`'s lattice order and lattice as instances; Stdlib `Rbasic_fun` names; `clamp lo hi y` with its bounds, fixed points and monotonicity (since S5-6))
51. (stub: one axiom, `completeness`, Stdlib `Raxioms` shape over `R -> HProp` with truncated boundedness and inhabitation; `is_upper_bound` and `is_lub` abbreviate `Hierarchy/CompleteField`'s predicates at `R` since 2026-10-22)
52. (integer divisibility is the kernel's `NatDivides` on absolute values, decidable by computation; statement list from Stdlib `Zdivide_dec`, `Zdivide_antisym`, `Zdivide_bounds`)
53. (Bézout from the kernel's `nat_bezout`, computing; Gauss's lemma; statement list from Stdlib `Zis_gcd_bezout`, `rel_prime_bezout`, `Gauss`, `rel_prime_mult`)
54. (a member's other elements and the permutation onto them, computing; statement from Stdlib `Permutation_cons_app` with `in_split`)
55. (Euclid's lemma for list products; statement list from Stdlib `prime_mult`, `prime_rel_prime`, `rel_prime_prime`, `prime_div_prime`)
56. (`prime_gt` a prime above every natural by a prime divisor of `n! + 1`, computing; `primes_unbounded`; Euclid, Elements IX.20)
57. (`zmod n` the quotient ring by `multiples_of n`, its operations named for inference; paths decided by a Boolean test descended by `Quotient_rec2`, without Univalence; its additive group is `Algebra/Cyclic`'s `cyclic n`; shapes from Mathlib `ZMod.intCast_eq_intCast_iff_dvd_sub`)
58. (inverses by Bézout, well defined on classes; a decidable field for a prime modulus, a field under Funext for the apartness `x <> y`; inverses compute)
59. (`zmod n` equivalent to `Fin n` by residues, its cardinality by computation, its units finite; statement list from Mathlib `ZMod.card`)
60. (the totient by counting, computing, and the count of units; statement list from Mathlib `Nat.totient`, `ZMod.card_units_eq_totient`, `Nat.totient_prime`)
61. (powers of classes; through `Algebra/RingUnits`' group of units, Euler's and Fermat's theorems; statement list from Mathlib `ZMod.pow_totient`, `ZMod.pow_card_sub_one_eq_one`)
62. (the classes of `m, ..., 1` as a list without repetition of the nonzero classes, with product the class of `m!`; the product computes)
63. (Wilson's theorem at `zmod p`, the list of nonzero residues given to `Algebra/WilsonField`'s theorem for any decidable field; statement from Mathlib `ZMod.wilsons_lemma`)
64. (the solution the Bézout combination, unique, computing; statement list from Stdlib `ZArith.Znumtheory`, Mathlib `Int.chineseRemainder`)
65. (the ring equivalence of `zmod (m n)` with the product by least residues; no Univalence; the inverse computes; statement from Mathlib `ZMod.chineseRemainder`)
66. Mathlib `Finite.injective_iff_bijective`; a map moving no index down is the identity, added 2026-10-18 for triangular determinants
67. (subsets `X -> HProp` with the pointwise meet, join, top, bottom and type-indexed suprema, inclusion, the complement under Funext (moved from `Topology/Compact` on 2026-10-18), preimages, extensionality under Univalence; statement list from UniMath `Topology.Prelim`)
68. (inverses in a decidable field without `Funext`: two-sided and unique, division by a nonzero element cancels and is the unique solution (moved from `LinearAlgebra/BackSubstitution` on 2026-10-20), nonzero, involutive, `/ 1 = 1`, `-1 <> 0`; with decidable paths, an untruncated zero-product law and `y * y = 1` gives `y = 1` or `y = -1`; shapes from Coq-HoTT `Classes.theory.dec_fields` and Mathlib `inv_inv`, `mul_self_eq_one_iff`. Replaces Wilson's `zmod p`-only lemmas, known defect 1 of the section 10 review)
69. (`fsum` along an equivalence `Y <~> X`, over `X + Y`, over `X * Y` and over a contractible type, and one term of `sum_fin` picked out, in any commutative monoid; moved on 2026-10-20 from `LinearAlgebra/FunSum` and `PermSum`, where they were proved over a commutative ring; shapes from Mathlib `Fintype.sum_equiv`, `Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Finset.add_sum_erase`; `Bool` finite as `Unit + Unit` and a sum over it its two terms, the instance moved on 2026-10-28 from `Algebra/SylowSet`)
70. (a decidable predicate on `Fin m` holds at a least index found by search or fails everywhere; moved on 2026-10-20 from `LinearAlgebra/LinearSystem`, and `LinearAlgebra/Elimination`'s `search_nonzero` is now an instance)
71. (`pos_part y := Rmax y 0` and `neg_part y := pos_part (- y)`, non-negative, `y` their difference, bounded by `|y|`, `neg_part y = (|y| - y) / 2`; Folland, section 2.1. Added on 2026-10-20 for S6-13: `Probability/Etemadi` had defined the parts by an indicator and `Measure/CondExpOrder` the negative part of a map by `Rmax`; `Measure/IntegralLinear`'s `Rmax_parts` became `pos_part_minus_neg_part` here)
72. (reduction and conversion as `gpaths` of a relation and of its symmetric closure, with steps kept; joinability carrying its common reduct; confluence, semi-confluence and Church-Rosser equivalent, semi-confluence to Church-Rosser by `gpaths_ind` along the conversion; 2026-10-20; Klop, "Term rewriting systems: a tutorial", CWI Note CS-N8701 (1987), Definition 1.1 and Proposition 1.2, pages 2 and 3 of the note)
73. (the diamond property, subcommutativity and Huet's strong confluence, each giving the next; strong confluence to semi-confluence by a strip along the reduction keeping a reduct reached in at most one step; Rosen's invariance of confluence under equal reductions; Hindley-Rosen for two confluent commuting relations, through the diamond property of `↠_R ∪ ↠_S`; 2026-10-20; Klop, CS-N8701, Definition 1.1 (iii), (v), Exercise 1.7 (1), (2), (10), pages 2, 6 and 7)
74. (normal forms carried with their reductions; strong normalisation as accessibility of the converse; CR gives NF gives UN, and UN with WN gives CR; SN with decidable reducibility gives WN by `wf_ind`, the normal form computing; under CR and WN conversion is equality of normal forms, decidable over decidable paths; 2026-10-20; Klop, CS-N8701, Definition 1.3 (i)-(v) and Theorem 1.6 (i), (iii), pages 3 and 5)
75. (local confluence; Newman's lemma by Huet's well-founded induction on the source of the peak; Hindley's system `a ← b ⇄ c → d` locally confluent and not confluent; complete systems with decidable reducibility decide conversion, parity under subtracting two as the computing Example; 2026-10-20; Klop, CS-N8701, Definition 1.1 (iv), Theorem 1.6 (ii) and Figure 3, pages 2, 5 and 6; Huet, J. ACM 27 (1980), for the proof)
76. (binding signatures as a type of operations with arities and binding depths; terms an inductive family over `Fin` scopes, arguments a function of their position; renaming with its lifting under binders, extensional and functorial; the λ-calculus an instance read back as de Bruijn trees, since function-valued arguments do not compare by conversion; 2026-10-21; Altenkirch, Chapman and Uustalu, "Monads need not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Example 2.4, page 5)
77. (simultaneous substitution lifted under binders by weakening; the three relative monad laws, renaming as substitution by variables, the four renaming and substitution fusion lemmas each lifted by induction on the number of binders; instantiation commuting with substitution; 2026-10-21; Altenkirch, Chapman and Uustalu, Definition 2.1, page 4, and Example 2.4, page 5)
78. (terms coded as trees of the kernel's indexed W-type, labelled by a scope with a variable or an operation; the index map a first projection with set fibres, so `istrunc_iwtype` makes the trees sets, and the terms a retract of them; 2026-10-21)
79. (the signature functor and `V + Σ` on `nat`-indexed families of sets; the terms the initial algebra, the fold by structural recursion; scopes discrete, renaming not the presheaf action; 2026-10-21; Fiore, Plotkin and Turi, LICS 1999, section 2, equation (10) and Theorem 2.1, page 5 of the authors' PDF)
80. (scopes and renamings a precategory included into sets by `Fin`; the terms a relative monad on it, the laws `Substitution`'s, its functor renaming, its Kleisli category scopes and substitutions; 2026-10-21; Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, Example 2.4, page 5, and section 2.3, page 8)
81. (Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, section 3.1, page 12: the coend form of the left Kan extension by injections and cocone maps, with uniqueness in place of the laws `[ι] = id` and `f ∘ [θ] = [f ∘ θ]`; that it gives a `LeftKan`, and the instance for sets from `LanSets`, added; 2026-10-21)
82. (the same, section 3.2 and Theorem 3.1, pages 12-13: `[A, C]` skew-monoidal under the substitution tensor, for a pointwise extension of every functor; 2026-10-21)
83. (the same, Theorem 3.4 (1)-(3), page 16, (3) in `RelativeSkewRoundTrip`; the bijection a path from relative monads and back, an isomorphism of skew-monoids with identity components the other way; Theorem 3.5 not ported; 2026-10-21)
84. (the same, Theorem 3.4 applied to Example 2.4, page 5, for any signature; the multiplication on a class is substitution by computation; 2026-10-21)
85. (Ahrens, "Modules over relative monads for syntax and semantics", arXiv 1107.5252v3, Definitions 19, 21 and 23, page 10; the product over any index type in sets, not binary; 2026-10-21)
86. (the same, Definitions 25, 27, 32, 34 and 35, pages 11-13, for the relative monad on `Fin` in sets in place of `Δ : Set -> Pre`; the representation is the operations as module morphisms, with no record of representations; 2026-10-21)
87. (the same, Definitions 6 and 39, pages 7 and 14; signature morphisms, maps of operations and positions with matching binders, and the sum of signatures, added; 2026-10-21)
88. (Castellan, Clairambault and Dybjer, "Categories with families: unityped, simply typed, dependently typed", arXiv 1904.00827v2, Definition 1, pages 6-7; restated: the `Fam`-valued presheaf is a presheaf of types with terms a functor on its category of elements, and the unique existence of substitution extension an equivalence; UniMath `CategoryTheory.CategoriesWithFamilies.CatsWithFams` read for comparison; 2026-10-21)
89. (the same, section 2.2, pages 6-7, the standard model; restated: relative to a universe `(U, El)` in sets, since the families `Γ -> Set` do not form a set; 2026-10-21)
90. (the same, Definitions 9 and 15, pages 17 and 22: the simply typed cwf of a category with a terminal object and chosen binary products, its types a constant presheaf; 2026-10-21)
91. (Awodey, "Natural models of homotopy type theory", arXiv 1406.3219v4, Definition 1 (page 2), Definition 3 (page 5) and the equations of page 4; restated: representability is a chosen structure, as Awodey assumes from page 5, and its pullback condition pointwise, an equivalence onto pairs of a substitution and an element over it; the pairing equations hold for any one fibre; 2026-10-21)
92. (the same, Proposition 2, page 5, stated there without proof: a natural model with a terminal object gives a cwf in the form of `TypeTheory/CwF`, terms of `A` the fibre of the typing over `A`, and a cwf gives a natural model, terms the total presheaf; both round trips keep types and comprehension and are naturally isomorphic on terms, not equal, which would need univalence; 2026-10-21)
93. (the same, page 3: the Yoneda image of `Ũ -> U` for a universe of sets `(U, El)` in sets; 2026-10-21)
94. (the same, Definition 1 and square (1), page 2: the pointwise condition is the pullback in presheaves of the Yoneda square, elements read as maps from representables; 2026-10-21)
95. (Ahrens, Lumsdaine and Voevodsky, "Categorical structures for type theory in univalent foundations", arXiv 1705.04310v2, Definitions 3.2, 3.3, 3.4 and 3.8, pages 6-8; restated: a split type-category in the regrouped form of Construction 3.10, an object extension structure with a q-morphism structure; the map `Δ` between extensions by equal types by path induction; 2026-10-21)
96. (the same, Definition 3.11 and Construction 3.13, pages 8-9, and the uniqueness half of Construction 3.17, which needs no univalence: the q-morphisms of a natural model by pairing, their pullback squares and split laws, and the compatible q-morphism structures contractible; 2026-10-21)
97. (Ahrens, Lumsdaine and Voevodsky, arXiv 1705.04310v2, Definitions 3.2 and 3.8, pages 6-8, read for the lemmas Construction 3.15, page 9, leaves to the formalization: the lift through a q-morphism square and maps into `Γ'.f*A` determined by their two composites; `Δ` composing by concatenation; 2026-10-21)
98. (the same, Construction 3.15, page 9: terms the pairs of a type and a section of its projection, substitution by lifting through the q-morphism squares; the functor laws from the split laws, which the paper leaves to the formalization; 2026-10-21)
99. (the same, Construction 3.15, page 9: the generic term the pair of `π_A*A` and the diagonal; representability, compatibility with the q-morphisms, and by `compatible_qmor_unique` the round trip on split type-categories, the observation the paper credits to Hofmann (1997, §§3.1, 3.2); no univalence; 2026-10-21)
100. (Ahrens, Lumsdaine and Voevodsky, arXiv 1705.04310v2, Definitions 3.5 and 3.11, pages 7-8, and Problem 3.16, page 9: term-structures over an object extension, a natural model the pair of the two, compatibility with q-morphisms; restated with the representability of `NaturalModel` and the object part fixed; 2026-10-21)
101. (the same, Construction 3.17, page 9, the step that relies on univalence: isomorphic term-structures are equal, by induction on the contractible type of families of sets with equivalences; 2026-10-21)
102. (the same, Construction 3.17, page 9: a term-structure compatible with a q-morphism structure is isomorphic to its section terms, so the compatible term-structures are contractible under Univalence; 2026-10-21)
103. (the same, Problems 3.16 and 3.18 and Constructions 3.17 and 3.19, page 9: term-structures and q-morphism structures over an object extension equivalent, the functions those of Constructions 3.13 and 3.15; natural models and split type-categories equivalent, ending at natural models rather than categories with families; 2026-10-21)
104. (Ahrens and Lumsdaine, "Displayed Categories", LMCS 15(1) (2019), arXiv 1705.04296v4, Problem 6.3 and Construction 6.4, pp. 20:13–14, crediting Blanco (1991), Theorem 2.3, for a category with attributes inducing a comprehension category over its types as a discrete fibration; Jacobs (1999), Exercise 10.4.6, p. 622, the nearest there; checked against both (S17-3); the statement here, q-morphism structures equivalent to comprehension maps over the elements fibration with the extension and projection fixed, and its proof are original; 2026-10-21)
105. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 25, page 36, and Definition 11, page 20: the isomorphism of the terms with the terminal presheaf stated as contractibility; 2026-10-21)
106. (the same, Definition 24, page 35: "a = a' and c = r" stated as the contractibility of the pairs (a', c); the equivalence of terms with paths and the stability of r, the remark after the definition, proved; 2026-10-21)
107. (the same, Definitions 24 and 25, for the families model of section 2.2 over a universe given codes for the unit and identity types as hypotheses; 2026-10-21)
108. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 26, page 36: the substitutions ⟨γ ∘ p, q⟩ and ⟨id, a⟩ it uses, and the equation s · ⟨id, a⟩ = ⟨id, a[s]⟩ · s⁺ that the stability of pairing needs, proved by comparing projections and terms; and Definition 28, page 40: ⟨id, q⟩ · p⁺ = id, which the η law needs; 2026-10-21)
109. (the same, Definition 26, page 36, with the equations of Definition 12: the term formers and the β and η equations stated as pairing an equivalence, the isomorphism of the paragraph after the definition; fst stable under substitution proved; 2026-10-21)
110. (the same, Definition 26, for the families model of section 2.2 over a universe given codes for dependent sums as hypotheses; 2026-10-21)
111. (the same, Definition 28, page 40, with the equations of Definition 22: abstraction stated as an equivalence, the isomorphism of the paragraph after the definition, and application defined as λ⁻¹(c)[⟨id, a⟩]; β, η and the stability of application proved; 2026-10-21)
112. (the same, Definition 28, for the families model of section 2.2 over a universe given codes for dependent function types as hypotheses; 2026-10-21)
113. (Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages, section 2.1.6, pages 12-13, rules U-F and El-F, as a type in every context and a decoding of its terms, both stable under substitution; Definition 3.20, page 36, the closed type Prop with Prf over it, shown to give such a universe; 2026-10-21)
114. (the same, section 2.1.6, page 13, a universe closed under another universe, and page 17, the sequence of universes of ECC, each containing a code for the one before; restated: lifts of codes to the next universe, keeping their decodings, added; 2026-10-21)
115. (the same, Definition 3.20, for the families model of Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2, over a universe of sets; the concrete codes for nat, the unit type and the universes, with levels, are this file's; 2026-10-21)
116. (Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages, section 4.1, page 45: Ty(Γ) the presheaves over the category of elements of Γ and σ{f} the composite with the functor of elements of f; restated: the presheaves take values in the codes of a universe of sets, so that the types in a context form a set; 2026-10-21)
117. (the same, section 4.1, page 45: terms as compatible families M_I(γ), substituted by composition; 2026-10-21)
118. (the same, section 4.1, page 45: the presheaf Γ.σ, p(σ), the variable v_σ and ⟨f, M⟩_σ; the verifications the source leaves as "straightforward expansions of the definitions" carried out; 2026-10-21)
119. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 4, pages 9-10: the Fam-valued natural transformation stated as maps of types and terms with F(A[γ]) = (F A)[F γ] and F(a[γ]) = (F a)[F γ]; the equalities of objects F 1 = 1 and F(Γ·A) = FΓ·FA stated as paths, along which (F p, F q) is (p, q); identity and composition defined, the category laws not proved; 2026-10-21)
120. (the same, Definition 4, for the families model of section 2.2 over a universe of sets, along a map of codes; 2026-10-21)
121. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 5, pages 10-11: a ucwf stated as a cwf whose types are contractible; Construction 2 of Proposition 1, page 12: the renamings the opposite of `SyntaxMonad`'s scopes, terms the variables; 2026-10-21)
122. (the same, section 3.1, pages 11-12: the contexts sⁿ(0), the tuples ⟨a_1, ..., a_n⟩, the projections π^m_i and π^m_i[⟨a_1, ..., a_m⟩] = a_i; terms read with their types; 2026-10-21)
123. (the same, Proposition 1, page 12: existence of the strict morphism, and uniqueness on contexts, terms and substitutions along paths of contexts in place of the contractibility of the type of morphisms; 2026-10-21)
124. (no statement from a source: carrying types, terms and substitutions along paths of contexts, for the uniqueness halves of [123] and [128]; moved out of `CwFRenamingInitial` 2026-10-21)
125. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 4.1 and Definition 9, page 17: a simply typed cwf one whose presheaf of types is constant, stated as the substitution of closed types along the empty substitution being an equivalence; 2026-10-21)
126. (the same, the second construction in the proof of Proposition 4, page 18: contexts lists of base types, substitutions tuples of typed variables, var(i)[(a_1, ..., a_n)] = a_i; lists grow at the head; 2026-10-21)
127. (the same, section 4.1, pages 17-18, with the tuples and projections of section 3.1, pages 11-12, at closed types interpreting the base types; 2026-10-21)
128. (the same, Proposition 4, page 18: the strict morphism from the free one preserving the interpretation, and uniqueness on types, contexts, terms and substitutions along paths of contexts; the target need not be simply typed; 2026-10-21)
129. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Proposition 7, page 27: the types over a set B with A ⇒ B; a set by HoTT's `ishset_hrel_subpaths` on the codes of paths, after the HoTT Book, section 2.12 and Theorem 7.2.2; 2026-10-21)
130. (the same, Construction 2 of Proposition 7, page 28: the terms var, λ, ap over lists of types, variables `FreeSCwF.fvar`; renaming with the law shapes of `Binding`; 2026-10-21)
131. (the same, page 28: substitution with λ(b)[γ] = λ(b[⟨γ ∘ p, q⟩]) and ap(c, a)[γ] = ap(c[γ], a[γ]), and b[⟨id, a⟩]; the law shapes of `Substitution`; 2026-10-21)
132. (the same, Definition 22 and Remark 8, pages 26-27: λ and ap with their substitution laws, β and η, as λ an isomorphism Tm(− · A, B) ≅ Tm(−, A ⇒ B) natural in the context, on closed types; 2026-10-21)
133. (the same, Construction 2 of Proposition 7, page 28: the equivalence relation generated by β and η, here closed under λ and ap; stability under renaming and substitution; 2026-10-21)
134. (the same, page 28: the terms quotiented by βη-conversion, HoTT's set quotient; substitution of classes through representatives of finitely many variables; 2026-10-21)
135. (the same, Proposition 7, Construction 2, page 28: the construction of Proposition 4 over the quotient terms, substitutions functions on variables, with the ⇒-structure; 2026-10-21)
136. (the same, Definition 22, pages 26-27: ap(c, a)[γ] = ap(c[γ], a[γ]) and λ(ap(c[p], q)) = c, derived from the equivalence; weakening by a closed type as in `CwFWeaken`; 2026-10-21; terms of closed types along paths, commuting with application, added with [140])
137. (the same, Proposition 7, pages 27-28: the interpretation of types, contexts and terms over an interpretation of the base types; substitution lemma and soundness for β and η; 2026-10-21)
138. (the same, Definition 22 and Proposition 7, pages 27-28: the strict morphism preserving ⇒-structure, F(A ⇒ B) = F A ⇒ F B and F(ap(c, a)) = ap(F c, F a), and the interpretation; 2026-10-21)
139. (the same, Proposition 4 and Construction 2, pages 18 and 28: the strict morphism from the free scwf over the simple types to the λ-terms, a variable to its class; 2026-10-21)
140. (the same, Definition 22 and Proposition 7, page 27: any strict morphism from the λ-terms preserving ⇒, application and the base types agrees with the interpretation, along the paths of contexts of `FreeSCwFInitial`; abstraction by η; 2026-10-21)
141. (complete ordered fields `IsCompleteField`, completeness as in `Reals/Completeness`; the order `lt_or_eq` that `Reals/Axioms` defines as `Rle`, and the transfer of an Archimedean or complete field to it by trichotomy; the record `RealsModel`, one field per axiom of `Reals/Axioms` and `Reals/Completeness`; the predicates' `IsHProp` instances and uniqueness over an antisymmetric order, moved from `Reals/Completeness` on 2026-10-22; statement of completeness from the HoTT Book, section 11.2)
142. (the axioms of `R` as a `RealsModel`, each field the axiom itself; `Rle` is `lt_or_eq` by conversion)
143. (the cuts' Archimedean field moved to `lt_or_eq`, `cut_completeness` restated over `Hierarchy/CompleteField`'s bounds, and the cuts as a `RealsModel`, `cuts_model`; HoTT Book section 11.2, statements only)
144. (`cof_of_Q`, the rationals in any constructive ordered field, a fraction to `of_int n / of_int d` as in `Numbers/OfQ`; zero, one, sums, negatives, differences, products, positivity both ways and strict monotonicity; agreement with `of_Q` on a decidable ordered field; HoTT Book (first edition) section 11.2, the paragraph before Theorem 11.2.8, statement only; 2026-10-21)
145. (closeness without an absolute value, the Archimedean property by rationals, the class `IsConstructiveReals`; since 2026-10-23 (known defect S2-10) the closeness is the premetric `closeness_cof`, an Archimedean field a premetric space (separated and rounded by rationals), and Cauchy approximations and limits those of `Numbers/Premetric`, so limits are unique by `approx_limit_unique` and the class is a proposition; the constant approximation; `Q` Archimedean, its closeness `Numbers/PremetricQ`'s; HoTT Book (first edition) Definitions 11.2.7 and 11.2.10, the paragraph before Theorem 11.2.8 and section 11.3.4, statements only; 2026-10-21)
146. (values starting below `η`, ending above `0` and rising by less than `η` at each step merely have one within `η` of `0`, by cotransitivity along a finite walk; a meet moves by at most `c` under translation by `c ≥ 0`; HoTT Book (first edition) Exercise 11.13, page 424, its hint; 2026-10-21)
147. (the approximate intermediate value theorem on `[a, b]` in any Archimedean constructive ordered field, uniform continuity with rational moduli, the partition `(a + i δ) ⊓ b`; HoTT Book (first edition) Exercise 11.13, page 424, statement only, there on `[0, 1]`; 2026-10-21)
148. (monomials as lists of variable numbers, their comparison and sorting, moved from `Algebra/CRingNormal`, and their product in a commutative ring, moved from `Algebra/CRingTactic`, 2026-10-22, so that `linarith` uses the same monomials)
149. (a linear term expanded into monomials with rational coefficients, the expansion of `Algebra/CRingNormal` with coefficients and no cancelling, and its value in an ordered field)
150. (a precategory a strong wild 1-category with path 2-cells and morphism extensionality; a strong wild 1-category, or a wild 1-category with path 2-cells, with hom-sets a precategory; the round trip under `Funext`; functors of precategories as wild 1-functors; `idtomor` as `Hom_path`. Asked for by the Coq-HoTT inventory, which has no such statement upstream)
150. (hypotheses expanded and read as linear over a table of their monomials, and the reflective soundness theorem `linarith_poly_sound` of that check)
151. (the atoms of `linarith`, moved from `Numbers/Linarith` on 2026-10-22 when that file passed the length guideline)
152. (an abelian precategory, with paths as 2-cells, an abelian epi-stable wild category: `AbelianPullback`'s pullback as a wild pullback, the pullback of an epi epi; `IsEpi` and `IsMonic` as `Epic` and `Monic`; `IsExact` and `CatIsAbExact` each from the other through covers. Fixed known defect S7-9 of 2026-10-22, so `FourLemma` derives from `WildFourLemma`)
153. (the operation classes over Coq-HoTT's binary integers and `IsCommutativeRing BinInt` from their laws, section 32's Binary integers (a), 2026-10-23)
154. (cones mapped by a functor, preserving limits, continuity and completeness; a right adjoint continuous, the factorisations matched through the hom-set equivalence rather than Leinster's representables; Adjoint functor theorems (a), 2026-10-23)
155. (the equalizer as the limit of a parallel pair; weakly initial families and their full diagrams; the limit of such a diagram initial given equalizers out of it, Leinster's Lemma A.1 without choosing the map from the family; Adjoint functor theorems (a), 2026-10-23)
156. (the category under `d` as the comma of the functor at `d` from the unit precategory; its initial objects the reflections of `d`; the limit under `d` from a limit of the projection that `G` preserves, Leinster's Lemma A.2, whose proof Leinster leaves as an exercise; Adjoint functor theorems (b), 2026-10-23)
157. (solution sets as mere factorisations through a family indexed in the hom universe; the general adjoint functor theorem through the initial-object lemma under `d`, with no choice; the converse from the units and right adjoints' continuity; Adjoint functor theorems (b), 2026-10-23)
158. (an equalizer monic; the pullback of a monic monic; wide cospans and their limits, the cospan's limit a pullback, the intersection of monics monic into the codomain; facts Riehl's proof of Lemma 4.7.11 uses unproved; Adjoint functor theorems (c1), 2026-10-23)
159. (coseparating families; well-powerings as families of monics, indexed in the hom universe, merely representing every monic; the intersection of all subobjects of the product of a coseparating family initial in a complete category, uniqueness by splitting the equalizer rather than Riehl's minimality, existence mere and then the centre; Adjoint functor theorems (c1), 2026-10-23)
160. (monics under `d` those whose part in `C` is monic, preservation through the kernel pair taken under `d` by Lemma A.2 rather than through `G`'s image of it; the well-powering under `(c, f)` indexed by a representative and a factorisation of `f`; the coseparating family `(k j, f)` over every `f : d -> G (k j)`; the special adjoint functor theorem through the initial-object lemma under `d`, with no choice; Adjoint functor theorems (c2), 2026-10-23)
161. (dependent choice as a hypothesis class over a carrier, as `HasTrChoice` is over its index in `Hierarchy/Projective`; its staged form from the class at `nat * A`, and countable choice from that; `Unit` an instance; the principle as the nLab page "dependent choice" (revision of 2025-12-10) states it; for section 12's Baire category theorem, 2026-10-24)
162. (a constructive ordered field with a decidable `<` an `IsOrderedField`: the apartness from zero decided through `<`, the inverse the reciprocal there and zero elsewhere, `≤` products from `PseudoOrderedRing.pseudo_mult_nonneg`, trichotomy by deciding both strict orders and tightness; under `ExcludedMiddle` every constructive ordered field; the converse of `Hierarchy/DecidablePseudoOrder`; for S2-13, 2026-10-24)
163. (bounded-lattice homomorphisms, which preserve complements between Boolean algebras; finite meets along a list, of which `Topology/CompactProductTop`'s meets of subsets are now the instance at `X -> HProp`; the Boolean prime ideal theorem as the hypothesis class `HasPrimeFilters`, a family with nonzero finite meets sent to `true` by a homomorphism into `Bool`, shared with section 27's Hahn–Banach (b); Gehrke and van Gool, arXiv:2203.03286v5, Lemma 3.9 and Theorem 3.10, p. 54, read on the rendered page; Stone's representation theorem (a), 2026-10-24; finite joins along a list, dually, of which `Topology/Ultrafilter`'s joins of subsets are now the instance, with Stone's representation theorem (b), 2026-10-24)
164. (`for_all` across implication, pairs, concatenation and `list_map`, both ways; `pairs_map f xs ys` with `for_all` across it; `fin_list`, the entries of a `Fin m`-indexed family, last first, with `for_all` and membership read back; one copy of what `Numbers/FourierMotzkin`, `Optimization/ListBounds` and `Farkas`, `Combinatorics/ListConcat` and `Tensor/ExteriorWords` each kept, by the S14-5 fix, 2026-10-24)
165. (products over a finite type in a commutative ring, as `fsum` in the multiplicative monoid: along equivalences, one factor split off, multiplicative; the distributive law `Σ_{m : ∀x, B x} Π_x f x (m x) = Π_x Σ_b f x b`, by induction over `Fin n` and precomposition with an enumeration; the shapes of Mathlib's `Finset.prod_mul_distrib` and `Finset.prod_univ_sum`; 2026-10-28)
166. (Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages, section 2.1.6, page 13: rule U-Π with its term formers λ̂ and Âpp (U-Π-I, U-Π-E, U-Π-C), and rule U-Π-Ty, El(Π̂(S, T)) = Π s : El(S). El(T); restated: U-Π-Ty as a path of types over a Π-structure of `CwFPi`, the term formers derived from it; the reading is the hint's of 2026-10-21, not rechecked on 2026-10-28; 2026-10-28)
167. (the same, for the families model of Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2, over a universe of sets; restated: the code formers on the universe enter as hypotheses, as in `CwFFamiliesPi`; 2026-10-28)
168. (the same, page 13, rules U-Π and U-Π-Ty with Σ in place of Π: the page states no rule for Σ, so the rule is this file's analogue over a Σ-structure of `CwFSigma`; 2026-10-28)
169. (Castellan, Clairambault and Dybjer, "Categories with families: unityped, simply typed, dependently typed", arXiv 1904.00827v2, section 5.1.2, pages 31-34: the raw syntax (p. 32), the per rules (p. 32), the preservation, congruence and conversion rules (p. 33) and the base type rule (p. 34), read in the rendered pages; restated: one constructor per rule in a mutual inductive family in Type0; 2026-10-28)
170. (the same rules; the boundary lemmas, conversion and context inversion are this file's, the paper states none; 2026-10-28)
171. (classes of a partial equivalence relation as a set quotient, with membership; no source states it; it serves the term model of Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 6, p. 34; 2026-10-28)
172. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 6, p. 34: the objects `T_0` and the hom-sets `T([Γ], [Δ])` of the term model, read in the PDF text; restated: relations between classes ask for some member of each class, and the identity and `⟨⟩` are classes chosen by `Hierarchy/UniqueChoice`'s `iota`, since a member of a class is only merely given; 2026-10-28)
173. (the same, p. 34: the types `Ty^T([Γ])` of the term model and their substitution; 2026-10-28)
174. (the same, p. 34: the terms `Tm^T([Γ], [A])` of the term model; restated: substitution in a class of terms is chosen by `iota`, since its type is a class; 2026-10-28)
175. (the same, p. 34: the cwf `T`, with the base type; the freeness the theorem also states, with its proof referred to the authors' earlier papers, is not proved; 2026-10-28)
176. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43: rules for the unit type and extensional identity types added to the calculus; the paper does not display them and refers to the authors' earlier paper, so the rules are this file's, written for the structures of Definitions 24-25, pp. 35-36; 2026-10-28)
177. (the same, Theorem 10, p. 43, with Definitions 24-25, pp. 35-36: the `N₁`- and `Iₑₓₜ`-structures on the cwf `T` of Theorem 6; restated: the identity type and reflexivity are classes chosen by `iota`; 2026-10-28)
178. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43: rules for Π added to the calculus; the paper does not display them, so the rules are this file's, written for the Π-structure of Definition 28, p. 40, with an inverse `λ⁻¹` of abstraction in place of application; 2026-10-28)
179. (the same, Theorem 10, p. 43, with Definition 28, p. 40: the type former `Π` on the cwf `T` of Theorem 6, stable under substitution along the weakening; restated: `Π` is a class chosen by `iota`; 2026-10-28)
180. (the same: abstraction, its inverse and the Π-structure on `T`; restated: `λ` and `λ⁻¹` are classes chosen by `iota`; 2026-10-28)
181. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43: rules for Σ added to the calculus; the paper does not display them, so the rules are this file's, written for the Σ-structure of Definition 26, p. 36, with projections `fst` and `snd` inverse to pairing; 2026-10-28)
182. (the same, Theorem 10, p. 43, with Definition 26, p. 36: the instantiation `⟨id, a⟩` on the cwf `T` of Theorem 6, the type former `Σ`, stable under substitution along the weakening, and pairing; restated: `Σ` and pairing are classes chosen by `iota`; 2026-10-28)
183. (the same: the projections and the Σ-structure on `T`; restated: `fst` and `snd` are classes chosen by `iota`; 2026-10-28)
184. (the same calculus, annotated: `λ_A(b)`, `λ⁻¹_B(c)`, `⟨a, b⟩_B`, `fst_{A,B} c` and `snd_{A,B} c`, so that each raw term determines its type, for the partial interpretation of row (e3c2b); the paper's raw syntax (p. 32) has no Π or Σ, and the annotations are this repository's; the term model's classes take members of the annotations too; 2026-10-28)
185. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as the map row cites it, not read for this batch: the partial interpretation of raw syntax by recursion on it; here at semantic telescopes rather than objects, with terms inferring their types; 2026-10-28)
186. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as the map row cites it, not read for this batch: soundness of the partial interpretation by induction on derivations; here one closure lemma per rule of a category with families, each from one equation of the cwf, with no substitution lemma, explicit substitution making each conversion rule one equation; the assembled theorem waits for the type formers' rules, row (e3c2d); 2026-10-28)
187. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as the map row cites it, not read for this batch: soundness of the partial interpretation, for the rules of the unit, extensional identity and Π types; one closure lemma per rule, each from one equation of the structure, the weakening `γ⁺` having `cwf_weaken` as its value by definition; 2026-10-28)
188. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as the map row cites it, not read for this batch: soundness of the partial interpretation, for the rules of Σ-types, the instantiation `⟨id, a⟩` having `cwf_inst` as its value by definition; then the theorem that every derivable judgment is sound, by one mutual `Fixpoint` over the four judgment families sending each rule to its closure lemma; 2026-10-28)
189. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as the section 17 hint records its reading: the term model initial among cwfs with the unit, extensional identity, Π and Σ structures; here its first step, the classes of the term model sent to telescopes, types, morphisms and terms of any such cwf, each the unique value of the partial interpretation at its members, by soundness and unique choice; Hofmann (1997), Theorem 3.35, for the route, not read; 2026-10-28)
190. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 189, with Definition 4, pp. 9-10, the strict morphisms of `CwFMorphism`: the maps of note 189 commute with composition, substitution and comprehension, each by the value of the partial interpretation at a member of `γ ∘ δ`, `A[γ]`, `a[γ]` or `Γ.A`, and so form a strict morphism from the term model; its preservation of the structures is row (e3c3b2); 2026-10-28)
191. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, pp. 35-36: a strict cwf-morphism preserves an `Iext`- or Σ-structure when it maps the source's components to the target's on the nose; Theorem 10, p. 43: the base type `o` preserved on the nose; read in the PDF's text layer; here the base type, unit and identity, with `tt` and `refl` then preserved as terms of a contractible type and of a proposition; 2026-10-28)
192. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 5.3.1, p. 40, after Definition 28: a strict cwf-morphism preserves a Π-structure when it maps every component of the source's to the target's on the nose; Theorem 10, p. 43; the page rendered and read; here Π and λ along the morphism's path `F (Γ.A) = F Γ . F A`, with application then preserved since λ is an equivalence; 2026-10-28)
193. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 5, p. 36, after Definition 26: a strict cwf-morphism preserves a Σ-structure when it maps the source's structure to the target's on the nose; Theorem 10, p. 43; the page rendered and read; here Σ and pairing, the pair's second term carried along `F ⟨id, a⟩ = ⟨id, F a⟩`, proved for any strict morphism from `cm_ext_pq`, with `fst` then preserved; 2026-10-28)
194. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, p. 10: "Small cwfs and strict cwfs-morphisms form a category", the page rendered and read; Theorem 10, p. 43, initiality, whose uniqueness half these files begin; here agreement of two strict morphisms into a cwf whose objects form a set, the reading of "small" taken, closed under the operations of a cwf and a preserved base type; 2026-10-28)
195. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 194; here the agreement of two strict morphisms closed under the unit, identity, Π and Σ types and their terms, for morphisms preserving those structures in the sense of notes 191 to 193; `fst` and `snd` agree because pairing is injective; 2026-10-28)
196. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 194; here agreement of two strict morphisms from the term model at raw members of classes, the motives of the induction over the judgments, moved along derivable equalities and closed under the operations of a cwf and the base type; 2026-10-28)
197. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 194; here the agreement at members of note 196 closed under the unit, identity, Π and Σ types and their terms, for morphisms preserving the term model's structures; 2026-10-28)
198. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 194; here the uniqueness half, up to agreement: two strict morphisms from the term model preserving the structures agree at every class of contexts, types, substitutions and terms, by one mutual induction over the judgments whose context motive carries the agreement of every type in the context; every such morphism agrees with `term_cwf_mor`; a path of strict morphisms is row (e3c3c4); 2026-10-28)
199. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 194; here the uniqueness half as a path: two strict morphisms into a cwf whose objects form a set are equal when they agree at every object, type, substitution and term, the functors by `path_functor`; preserving each structure is a proposition; so the structure-preserving strict morphisms from the term model form a contractible type centred at `term_cwf_mor`, the term model initial; 2026-10-28)
200. (Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, rules U-F and El-F, as note 113; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, pp. 35-36 and Theorem 10, p. 43, as notes 191 and 194; here a strict morphism preserving a Tarski universe on the nose, `U` and `El` of the moved code, which neither source states, and two such morphisms agreeing at `U` and at `El` of an agreeing code; 2026-10-28)
201. (Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, page 13, rule U-Π, as note 166, and its analogue for Σ, as note 168, with the code of the unit type of `CwFUniverse` (note 113); Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, pp. 35-36 and Theorem 10, p. 43, as notes 191 and 194; here a strict morphism preserving the codes of the unit, Π and Σ on the nose, which neither source states, and two such morphisms agreeing at the unit code and at the Π and Σ codes of agreeing codes; 2026-10-28)
202. (Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, rules U-F, El-F and U-Π, as notes 113 and 166, and the analogue for Σ, as note 168; here those rules, with a code of the unit type, written as rules of the calculus of note 169 behind a flag whose value `false` gives that calculus unchanged; the source states them as rules of its calculus, without a flag; 2026-10-28)
203. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 6, page 34, as notes 172-175, and the unit, identity, Π and Σ structures on it; here the term model built at either value of the flag of note 202, so at `true` over the calculus with a universe; the source builds it once, for its calculus; 2026-10-28)
204. (Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, rules U-F, El-F and U-Π and the analogues for the unit type and Σ, as note 202; on the term model of note 203 at `true`, Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 6, page 34; here `U` is the class of the raw universe, `El t` and the codes of Π and Σ are chosen by unique choice from the raw `El a`, `Π̂(a, b)` and `Σ̂(a, b)` of members, and each rule's premise `u = true` is `idpath`; neither source builds a universe on the term model; 2026-10-28)
205. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as note 185, unchecked, and section 2.1.6, pages 12-13, rules U-F, El-F and U-Π and the analogues for the unit type and Σ, as note 202; here the partial interpretation of note 185 reads `U`, `El` and the codes from a universe with codes given as a partial value, and at the value defined nowhere is the interpretation of note 185 unchanged; the source interprets its calculus once, for a model with the structures it names; 2026-10-28)
206. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as note 185, unchecked, with the universe of section 2.1.6 as note 202; here the soundness statements and closure lemmas of notes 186-188 over the interpretation of note 205 at any partial universe with codes, and the values of `U`, `El a` and the codes where that universe is defined; the source proves soundness once, for its calculus; 2026-10-28)
207. (Hofmann, "Syntax and semantics of dependent types" (1997), Theorem 3.35, as note 185, unchecked, and section 2.1.6, pages 12-13, rules U-F, El-F and U-Π and the analogues for the unit type and Σ, as note 202; here each universe rule of note 202 is sound where the partial universe of note 205 has a value, and the soundness theorem of note 188 is one fixpoint at either value of the flag, sound at `true` in a model with a universe with codes; the source proves soundness once, for its calculus; 2026-10-28)
208. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as notes 189 and 190; here the maps on classes and the strict morphism from the term model, built at either value of the flag of note 202 from the soundness of note 207, so at `true` from the term model with a universe into a cwf with a universe with codes; the source builds them once, for its calculus; 2026-10-28)
209. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as notes 191-193, with Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, as note 202; here the strict morphism of note 208 at `true` preserves the universe, `El` and the codes of the unit, Π and Σ on the nose, in the sense of notes 200 and 201, each by the value of the partial interpretation at a member compared with the values of note 206; neither source states it; 2026-10-28)
210. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as notes 196-198, with Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, as note 202; here the agreement at members of notes 196-198 holds at either value of the universe flag, and at `true` the universe, `El` and the codes of the unit, Π and Σ agree where their parts do, for two strict morphisms preserving the universe and the codes in the sense of notes 200 and 201; neither source states it; 2026-10-28)
211. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as note 198, with Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, as note 202; here the uniqueness of note 198 holds at either value of the universe flag, the universe rules going to the closure of note 210 under their premise `u = true`, and at `true` two strict morphisms preserving the structures, the universe and its codes agree at every class; neither source states it; 2026-10-28)
212. (Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43, as notes 191-193 and 199, with Hofmann, "Syntax and semantics of dependent types" (1997), section 2.1.6, pages 12-13, as note 202; here the preservation of notes 191-193 holds at either value of the universe flag, and at `true` the strict morphism of note 208 preserving the structures, the universe and its codes (note 209) is, by note 211, the centre of a contractible type of such morphisms; neither source states it; 2026-10-28)
213. (Fiore, "Semantic analysis of normalisation by evaluation for typed lambda calculus", PPDP 2002, pp. 9-10, as the section 17 hint records its reading: gluing along a functor into presheaves; here Artin gluing along any functor is the comma category `(id ↓ F)`, and over sets, for a functor preserving binary products, the glued category's products are pointwise and its exponential is the pullback of sets of an element of `F (Γ ⇒ Δ)` and a map over it, the textbook construction written from memory; 2026-10-28)
214. (Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.20 and the discussion before it, printed pp. 165-166, read in the rendered PDF: for any small category the presheaf category is cartesian closed, with `Z^Y(A) = Â(H_A × Y, Z)`; here that set of natural transformations is written as the natural families `hom d c -> A d -> B d`, and the universal property is checked directly rather than through Leinster's colimits of representables; 2026-10-29)
215. (Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, Habilitationsschrift, LMU München, Figure 2.3, printed p. 11, read in the rendered PDF: normal terms `Γ ⊢ v ⇇ T` and neutral terms `Γ ⊢ u ⇉ T` for System T; here without the natural numbers and the recursor, a neutral term being normal at a base type only; the injectivity of erasure to untyped de Bruijn trees and the decidable paths it gives are not in the source; 2026-10-29)
216. (Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, Habilitationsschrift, LMU München, section 2.3, printed p. 11, read in the rendered PDF: `⟦N⟧ = Nf`, reflection, reification and `nf(t) = ↓(⟦t⟧(↑Γ))`, the "preliminary" algorithm with set-theoretic functions; here base types hold neutral terms (normal forms being η-long) and, after Fiore, PPDP 2002, pp. 9-10, as the section 17 hint records its reading, an arrow holds the families over renamings natural in the context, the presheaf exponential, so that evaluation respects η; Fiore's properties (1) and (3); the proofs are not in either source; 2026-10-29)
217. (Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, Habilitationsschrift, LMU München, section 2.6, printed pp. 15-16, read in the rendered PDF: the Kripke logical relation `Γ ⊢ t : T ® a` by induction on `T`, its sandwich between reflection and reification, its extension to substitutions and environments, and the fundamental lemma giving `Γ ⊢ t = nf(t) : T`; here the base case relates a term to a neutral term it converts to, without quantifying over context extensions, closure under renaming being a lemma, and the arrow case quantifies over all renamings; Fiore's property (2), as the section 17 hint records it; the decidability of βη-conversion and of paths in terms up to conversion, and their equivalence with normal forms, follow and are not in the source; 2026-10-29)
218. (Coquand, "Canonicity and normalization for dependent type theory", arXiv 1810.09367v1, section 3, p. 4, read in the rendered PDF: the reducibility model `M*`, a context `Γ` with a family of sets `Γ'(ρ)` over `ρ ∈ |Γ|`, types `A, A'` with `A'ρρ' : |Aρ| -> U_n` and substitution `A'(σ, σ')νν' = A'(σν)(σ'νν')`, elements `a, a'` with `a'ρρ' ∈ A'ρρ'(aρ)`; here a family over `|Γ|` is given by its total set `X` and a map `ξ : X -> hom 1 Γ`, so contexts are the Artin gluing of the global sections functor (the comma form the section 17 hint records after Kaposi, Huber and Sattler, FSCD 2019, section 4), the predicate at `x` is on closed terms of `A[ξ x]`, read along the square of a morphism, and codes lie in a universe `(U, El)` of sets so that types form a set; the functor laws are not in the source; 2026-10-29)
219. (Coquand, "Canonicity and normalization for dependent type theory", arXiv 1810.09367v1, read in the rendered PDF: section 3, p. 4, the extension `(Γ, Γ').(A, A') = Γ.A, (Γ.A)'` with `(Γ.A)'(ρ, u)` the pairs `ρ', u'` with `ρ' ∈ Γ'(ρ)` and `u' ∈ A'ρρ'(u)`, `p'(ρ, u)(ρ', u') = ρ'` and `q'(ρ, u)(ρ', u') = u'`; Theorem 3.1, p. 5, that `M*` is a model; section 4, p. 5, that the first projection `M* -> M` is a map of models; here the total set of the extension is the triples `(x, t, w)` over `⟨ξ x, t⟩`, the terminal object is `Categories/Glue`'s `glue_terminal` at `1`, and the universal property, which the source leaves to checking, is proved by an inverse `red_pair`; the projection is a strict `CwFMor`; 2026-10-29)
220. (Coquand, "Canonicity and normalization for dependent type theory", arXiv 1810.09367v1, section 3.1, p. 4, read in the rendered PDF: `Π* (A, A') (B, B') = Π A B, (Π A B)'` with `(Π A B)'ρρ'(w)` the set `Π(u ∈ |Aρ|) Π(u' ∈ A'ρρ'(u)) B'(ρ, u)(ρ', u')(app(w, u))`; here that set is a code, over hypotheses `pic` (Π over a code) and `tmc` (a code for the closed terms of a closed type), the predicate is stated once over closed data `(X, Y)`, `Y : Ty (1.X)`, and the substitution law, which Theorem 3.1, p. 5, leaves to checking, is proved along a path of that data (`path_clsig`, from `cwf_weaken_comp`); 2026-10-29)
221. (Coquand, "Canonicity and normalization for dependent type theory", arXiv 1810.09367v1, section 3.1, pp. 4–5, read in the rendered PDF: `λ*(b, b') = λb, (λb)'` with `(λb)'ρρ'uu' = b'(ρ, u)(ρ', u')`, which is in `B'(ρ, u)(ρ', u')(app((λb)ρ, u)) = B'(ρ, u)(ρ', u')(b(ρ, u))` (p. 5); here `(λb)'` is built through a decoding `El_pic` of the Π codes, abstraction is a composite of equivalences, the source's `app*` is its inverse, and the stability of abstraction, which Theorem 3.1, p. 5, leaves to checking, is proved by moving witnesses along a path of the closed data (`transport_red_pi_wit`); 2026-10-29)
222. (Buchholtz and Morehouse, "Varieties of cubical sets", arXiv 1701.08189v2 (RAMiCS 2017), Definition 2, p. 6, read in the rendered PDF: `C_(a,b)(T)` is the syntactic category of a theory `T` in the language `L_(a,b)`; with all structural rules and no operations, Proposition 2 (p. 6) makes the theory of `[0, 1]` that of `2`, so a term in `n` names is a name or `0` or `1` and distinct terms are not identified. Angiuli et al., MSCS 31(4) (2021), p. 427, read in the PDF text: the Cartesian cube category is the free finite product category on an interval object. Bezem, Coquand and Huber, TYPES 2013, p. 109, footnote 2, read in the PDF text: finite sets with maps `I -> J + 2`, the Kleisli category of the monad `I + 2`.) Here the dimension terms are a relative monad on `SyntaxMonad.fin_functor` and the cube category the opposite of its `rel_kleisli`, so its laws are the monad laws. Faces, degeneracies and the diagonal are explicit tuples through `fin_punch` and `fin_skip`; the hom-sets decide equality by induction on the length; the product of `m` and `n` is `m + n` through `FinArith.equiv_fin_add`.
223. (Buchholtz and Morehouse, arXiv 1701.08189v2, Definition 2, p. 6, read in the rendered PDF: a cube category is the syntactic category of a theory, so cubical sets are presheaves on it and the representable on one name is the interval; Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), p. 109, read in the PDF text: an element of `X(I)` is an `I`-cube, the interval the Yoneda image of one name.) `cube_cat_of` takes any relative monad on `Fin` to the opposite of its Kleisli category; the interval is `std_cube 1`, its endpoints the constant terms, told apart at `0` names.
224. (Altenkirch, Chapman and Uustalu, "Monads need not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 2.3, p. 8, for the Kleisli category, as in note [80].) `rel_kleisli_mor` sends `k` to `k · α_b`; its identity law is the unit law of the morphism and its composition law the bind law, through `relmonadmor_eta` and `relmonadmor_bind`.
225. (Buchholtz and Morehouse, arXiv 1701.08189v2, Definition 2 and Proposition 2, p. 6, read in the rendered PDF: for a language strictly smaller than `L_(wec,∨∧')`, the theory of `[0, 1]` equals the theory of `2 = {0, 1}`; so with all structural rules and `∨`, `∧`, `0`, `1`, two terms are identified exactly when their functions `2^n -> 2` agree.) The terms are represented here by the monotone functions `(Fin n -> Bool) -> Bool`, which contain the term functions; that every monotone function is a term function (the disjunctive normal form) is map row (b3), not proved here. Substitution is composition, so the relative monad laws hold by `path_sigma_hprop` and computation; decidable equality splits on the last variable. The faces and connections' laws are `x ∧ 1 = x`, `x ∧ 0 = 0`, `x ∨ 0 = x`, `x ∨ 1 = 1`, `x ∧ x = x ∨ x = x`.
226. (Cohen, Coquand, Huber and Mörtberg, "Cubical type theory: a constructive interpretation of the univalence axiom", TYPES 2015, arXiv 1611.02108v1, section 3, p. 3, read in the rendered PDF: the interval is the free de Morgan algebra on the names, a bounded distributive lattice with an involution `1 - r` satisfying `1 - 0 = 1`, `1 - 1 = 0` and de Morgan's laws, and "as a distributive lattice, it can be described as the free distributive lattice generated by symbols `i` and `1 - i`"; `(1 - r) ∧ r ≠ 0` in general.) The terms are represented by the monotone functions of a valuation `v` of the names and a valuation `w` of their reversals, so that they are the lattice terms in `2n` names as in note [225] (that every monotone function is a term is `LatticeTerm`'s `lt_eval_nf`, proved for the lattice terms in `n` names; for the de Morgan terms it would apply at the `2n` literals, which is not formalized); reversal is `(1 - t)(v, w) = ¬ t(¬ w, ¬ v)`, the dual term with each name and its reversal exchanged. Substitution sends the reversed name to the reversed term, and its laws hold up to `negb (negb b) = b`. Decidable paths apply `decidablepaths_bvec_fun` twice, so the decision computes; `dm_not_kleene` checks that Kleene's law fails.
227. (Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.1, p. 17, read in the PDF text: `Hom(J, I)` is a map `I -> dM(J)`, with identities and composition inherited from the Kleisli category of `dM`; Buchholtz and Morehouse, arXiv 1701.08189v2, p. 7, read in the rendered PDF: `C_dM`, de Morgan algebras satisfying the laws of Table 1 except Kleene's law, is the basis of Cohen et al.'s model.) `demorgan_cube` is `cube_cat_of dm_relmonad`; the inclusion from `dedekind_cube` is `rel_kleisli_mor` on `dlat_to_dm`, whose laws hold by computation. Reversal of the interval exchanges the endpoints and satisfies `(x ∧ y)' = x' ∨ y'` as an equation of cube morphisms.
228. (Buchholtz and Morehouse, arXiv 1701.08189v2, Definition 2 and Proposition 2, p. 6, read in the rendered PDF as for note [225]: the cube category is the syntactic category of the theory of the interval, which without reversal is the theory of `2`; the proof there separates points by cuts and gives no normal form.) The normal form is original: Shannon's expansion on the last name, `f = f₀ ∨ (x ∧ f₁)`, which holds because `f₀ ≤ f₁` by monotonicity, in place of the disjunctive normal form that map row (b3) named. `mbf_nf` computes (`mbf_nf_var`). With `lt_eval_nf`, `lt_eval` is onto, so every morphism of `dedekind_cube` is a tuple of terms (`dcube_hom_terms`), identified when they agree on `2`, and composition is substitution (`dcube_comp_terms`).
229. (Angiuli, Brunerie, Coquand, Harper, Hou and Licata, "Syntax and models of Cartesian cubical type theory", MSCS 31(4) (2021), section 1.2, p. 427, and p. 462, read in the rendered PDF: the Cartesian cube category is "the free finite product category on an interval object" with maps `0, 1 : 1 -> I`; the paper gives no proof.) The universal property is stated in two halves. Existence: for a bipointed object `I` of a precategory with a terminal object and binary products, `cube_interp` reads `[n]` as the power `I^n` of `Categories/ObjectPower` and a term as a projection or a constant; it preserves the terminal object and binary products and sends the generic endpoints to the given ones (`cube_interp_end`). Uniqueness up to isomorphism: any functor `G` from the cubes with `G [0]` terminal compares naturally with the reading of `G [1]` (`cube_compare`), and the comparison is invertible at each cube when `G` sends the projections of `[n]` to a power of `G [1]` (`isiso_cube_compare`). That hypothesis stands in for "`G` preserves finite products", from which it would follow by induction on `n`, but `[n + 1]` and `[S n]` differ only propositionally, so the step is left out.
230. (Orton and Pitts, "Axioms for modelling cubical type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 8.3, p. 28, read in the PDF text: `Ω_dec` is the subpresheaf of decidable sieves; Angiuli et al., MSCS 31(4) (2021), Proposition 2, p. 462, read in the rendered PDF: `Ω_dec` is closed under `=_I`, `∨`, `∧` and `∀x : I` when the hom-sets into `I` have decidable equality.) Membership is `Bool`-valued, so `DSieve` is a set by `issig` alone. `∀` over the last name is membership of the lift `cube_lift f` by a fresh name; `ds_holds_forall` shows it equals the sheaf-theoretic `∀`, holding at every extension `⟨g ∘ f, s⟩`. The paper's proof of closure under `∀` goes through decidable images, not used here.
231. (Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages, section 4.2, page 46, the locator the section 17 hint records; not re-read on 2026-10-29, when the preprint could not be fetched: the presheaf model has Σ-types, defined pointwise.) Over a universe `(U, El)` with codes `sigc u b` decoded by `El_sigc` as pairs, as in `CwFFamiliesSigma`, `Σ(A, B)` at `(I, γ)` is the code of the pairs `(x, y)` with `x ∈ A(I, γ)` and `y ∈ B(I, (γ, x))`, acting by `A` on `x` and by `B` along the lifted morphism `psh_lift` on `y`. Substitution is checked first with the computing weakening `psh_wk`, `(δ, x) ↦ (s δ, x)`, then moved to `cwf_weaken` by `psh_weaken_eq`. Every path between codes in the proofs is reached through `path_ishprop`, since `U` and each `El u` are sets (`transport_El_sigc`, `cpsh_mor_ext_transport`); 2026-10-29.
