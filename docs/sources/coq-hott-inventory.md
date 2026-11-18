# Coq-HoTT's re-prove directories, module by module

The inventory the owner's decision of 2026-10-21 asked for: port all of
Coq-HoTT's re-prove directories (`docs/standards/kernel.md`: `Classes`,
`Algebra`, `Categories`, `WildCat`, `Sets`, `Analysis`, `Misc`), in
dependency order, as nodes of the [concept map](../concept-map.md) rather
than by source. The owner's words: "in quince can we prioritize porting
from coq-hott? it seems like these should be easy to port and quickly
growing the library could leave us with useful tools later on", then
"what about adding everything but in the order you suggest". Read at commit `fd312335d7949eb2b29aa33ad8552d5f49018a32`
(the pin in [ledger/Coq-HoTT.md](ledger/Coq-HoTT.md)), 2026-10-21: 360
modules, about 66,000 lines. The aggregator files at the root of
Coq-HoTT's `theories/` (`Classes.v`, `Algebra.v`, `WildCat.v` and the
like) only re-export, and are not counted.

Every module is in exactly one of three places:

- **Covered**: a Quince file already holds its content, named in the
  Coq-HoTT ledger or in the map row given.
- **Existing node**: its subject is a present node whose files state its
  main results in Quince's shape; what is missing is auxiliary lemmas,
  ported when a later file needs them. Nothing is scheduled.
- **New node**: an absent row of the map, listed below in the order the
  [selection rule](../process/selecting-sources.md) takes them.

Counts: 338 covered, 17 in existing nodes, 5 in 3 new nodes (since
2026-10-22, when nodes 1 to 11, (c) to (c3) of node 12, and nodes 13
to 28 landed; `WildCat/SetoidRewrite`, blocked, is counted in node 12).
Modules are named by their path under Coq-HoTT's `theories/`.

## How WildCat relates to section 7

Section 7's `PreCategory` is UniMath's shape: hom-types are sets and the
laws hold as paths. Coq-HoTT's `WildCat` grades structure by classes
(`IsGraph`, `Is01Cat`, `Is0Gpd`, `Is1Cat`, `Is1Cat_Strong`), with 2-cells
that need not be paths, so that the universe with homotopies, pointed
types and groupoids are instances. The two are not two copies of one
notion: a precategory is a strong wild 1-category whose 2-cells are the
paths of its hom-sets, and a wild 1-category with set-valued homs and
path 2-cells is a precategory. WildCat (a) proves both directions, so
section 7's results apply to wild categories of that kind. The wild
files keep the names `Categories/Wild*` and are ported only for what
section 7 cannot state: hom-types that are not sets. Section 7's own
notions (functors, natural transformations, Yoneda, adjunctions,
products) are not restated for wild categories with set homs.

## Covered

- `Hierarchy/Operations`, `Notations`, `Orders`, `Apartness`, `Monoid`,
  `Ring`, `Field`, `DecField`, `ApartRing`, `ConstructiveField`,
  `PseudoOrder`, `PseudoOrderedRing`, `LatticeOfOrder`,
  `ConstructiveOrderedField`, `DecidablePseudoOrder`, `OrderedRing`,
  `HPropLattice`, `BoundedLattice` (the `Bool` instance), `Lattice` and
  its neighbours: `Classes/interfaces/canonical_names`,
  `Classes/interfaces/abstract_algebra`, `Classes/interfaces/orders`,
  `Classes/theory/apartness`, `Classes/theory/fields`,
  `Classes/theory/dec_fields`, `Classes/theory/groups`,
  `Classes/theory/rings`, `Classes/theory/lattices`,
  `Classes/theory/additional_operations` (`Hierarchy/Power`),
  `Classes/orders/orders`, `Classes/orders/rings`,
  `Classes/orders/semirings`, `Classes/orders/lattices`,
  `Classes/orders/fields`, `Classes/orders/dec_fields`,
  `Classes/implementations/hprop_lattice`, `Classes/implementations/bool`.
- `Numbers/Nat`, `Int`, `IntOrder`, `Rationals`, `RationalsRing`,
  `RationalsField`: `Classes/implementations/peano_naturals`,
  `Classes/implementations/natpair_integers`,
  `Classes/implementations/field_of_fractions` (in general, in
  `Algebra/FracField`, `FracFieldLift`),
  `Classes/implementations/assume_rationals` (an assumed model, replaced
  by the constructed one), `Classes/interfaces/naturals`,
  `Classes/theory/naturals`, `Classes/theory/nat_distance`.
- `Hierarchy/CRingTactic` (the ring tactic; until 2026-11-17 also
  `Numbers/IntRing` and `Reals/Ring`'s): `Classes/tactics/ring_pol`,
  `Classes/tactics/ring_quote`, `Classes/tactics/ring_tac`.
- `Algebra/UAlgebra`, `UAHom`, `UACongruence`, `UAQuotient`,
  `UASubalgebra`, `UAFirstIso`, `UASecondIso`, `UAThirdIso`, with the
  group forms `FirstIsomorphism`, `SecondIsomorphism`,
  `ThirdIsomorphism`: `Classes/interfaces/ua_algebra`,
  `Classes/interfaces/ua_congruence`, `Classes/interfaces/ua_setalgebra`,
  `Classes/implementations/family_prod` (tuples of a signature's
  arities, finite in Quince), `Classes/theory/ua_homomorphism`,
  `Classes/theory/ua_quotient_algebra`, `Classes/theory/ua_subalgebra`,
  `Classes/theory/ua_first_isomorphism`,
  `Classes/theory/ua_second_isomorphism`,
  `Classes/theory/ua_third_isomorphism`, `Algebra/Universal/Algebra`,
  `Algebra/Universal/Congruence`, `Algebra/Universal/Homomorphism`,
  `Algebra/Universal/TermAlgebra`.
- `OrderTheory/WellFounded`, `Ordinal`, `Simulation`, `InitialSegment`,
  `OrdinalOfOrdinals`, `OrdinalSuccessor`, `OrdinalLimit`: `Sets/Ordinals`.
- `Algebra/GroupHom`, `Subgroup`, `KernelImage`, `SubgroupGenerated`,
  `NormalSubgroup`, `QuotientGroup`, `LeftCoset`, `Lagrange`,
  `FreeGroupWords`, `FreeGroup`, `Presentation`:
  `Algebra/Groups/Group`, `Algebra/Groups/Subgroup`,
  `Algebra/Groups/QuotientGroup`, `Algebra/Groups/Finite`,
  `Algebra/Groups/FreeGroup`, `Algebra/Groups/Presentation`.
- `Algebra/GroupPullback`, `GroupCoeq`, `AmalgamatedFreeProduct`,
  `FreeProduct`, `GroupExact`: `Algebra/Groups/GrpPullback`, `Algebra/Groups/GroupCoeq`,
  `Algebra/Groups/FreeProduct`, `Algebra/Groups/ShortExactSequence`.
- `Algebra/AbPullback`, `AbPushout`, `AbPushoutMaps`, `AbCoequalizer`,
  `FreeAbelianGroup`, `AbProjective`: `Algebra/AbGroups/AbPullback`,
  `Algebra/AbGroups/AbPushout`, `Algebra/AbGroups/Coequalizer`,
  `Algebra/AbGroups/FreeAbelianGroup`, `Algebra/AbGroups/AbProjective`.
- `Algebra/AbHom`, `Biproduct`, `IntPower`, `Cyclic`, and section 16's
  `Tensor/TensorProduct` to `TensorAssoc`, `TensorNatural` and
  `TensorUniversal`: `Algebra/AbGroups/AbHom`,
  `Algebra/AbGroups/Biproduct`, `Algebra/AbGroups/FiniteSum`,
  `Algebra/AbGroups/Cyclic`, `Algebra/AbGroups/Z`,
  `Algebra/AbGroups/TensorProduct`.
- `Algebra/RingHom`, `Ideal`, `IdealGenerated`, `QuotientRing`,
  `RingFirstIsomorphism`, `ProductRing`, `ChineseRemainder`,
  `Localization`, `LocalizationRing`, `LocalizationRec`, `Module`,
  `ModuleHom`, `Submodule`, `QuotientModule`, `FreeModule`, `Matrix`,
  `MatrixRing`, `MatrixTranspose`: `Algebra/Rings/Ring`,
  `Algebra/Rings/CRing`, `Algebra/Rings/Ideal`,
  `Algebra/Rings/QuotientRing`, `Algebra/Rings/ChineseRemainder`,
  `Algebra/Rings/Localization`, `Algebra/Rings/Module`,
  `Algebra/Rings/Vector`, `Algebra/Rings/KroneckerDelta`,
  `Algebra/Rings/Matrix`.
- `Algebra/RingOpposite`, `Idempotent`, `RingPrecategory`,
  `RingTransport` (section 9's rings (b), 2026-10-22): `Algebra/Rings/Idempotent`,
  `Classes/isomorphisms/rings`.
- `Algebra/UAOperation`, `UAProduct`, `UAIsomorphic`, `UACategory`
  (section 9's universal algebra (c), 2026-10-22):
  `Algebra/Universal/Operation`, `Classes/theory/ua_prod_algebra`,
  `Classes/theory/ua_isomorphic`, `Classes/categories/ua_category`.
- `Algebra/OoGroup`, `OoGroupCoset`, `OoAction` (section 9's higher
  groups, 2026-10-22): `Algebra/ooGroup`, `Algebra/ooAction`,
  `Algebra/Aut`.
- `Combinatorics/BoundedSearch`: `Misc/BoundedSearch`.
- Section 7's precategories, functors, natural transformations and
  functor precategories (`Categories/Category`, `Functor`,
  `NaturalTransformation`, `FunctorCategory`, `ProductCategory`,
  `Iso`, `Univalent`, `FullyFaithful`, `Terminal`):
  `Categories/Category`, `Categories/Category/Core`,
  `Categories/Category/Dual`, `Categories/Category/Morphisms`,
  `Categories/Category/Notations`, `Categories/Category/Objects`,
  `Categories/Category/Paths`, `Categories/Category/Pi`,
  `Categories/Category/Prod`, `Categories/Category/Univalent`,
  `Categories/Category/Utf8`, `Categories/Functor`,
  `Categories/Functor/Attributes`, `Categories/Functor/Composition`,
  `Categories/Functor/Composition/Core`,
  `Categories/Functor/Composition/Laws`, `Categories/Functor/Core`,
  `Categories/Functor/Dual`, `Categories/Functor/Identity`,
  `Categories/Functor/Notations`, `Categories/Functor/Paths`,
  `Categories/Functor/Prod`, `Categories/Functor/Prod/Core`,
  `Categories/Functor/Prod/Universal`, `Categories/Functor/Utf8`,
  `Categories/NaturalTransformation`,
  `Categories/NaturalTransformation/Composition`,
  `Categories/NaturalTransformation/Composition/Core`,
  `Categories/NaturalTransformation/Composition/Laws`,
  `Categories/NaturalTransformation/Core`,
  `Categories/NaturalTransformation/Dual`,
  `Categories/NaturalTransformation/Identity`,
  `Categories/NaturalTransformation/Isomorphisms`,
  `Categories/NaturalTransformation/Notations`,
  `Categories/NaturalTransformation/Paths`,
  `Categories/NaturalTransformation/Utf8`, `Categories/FunctorCategory`,
  `Categories/FunctorCategory/Core`, `Categories/FunctorCategory/Dual`,
  `Categories/FunctorCategory/Morphisms`,
  `Categories/FunctorCategory/Notations`,
  `Categories/FunctorCategory/Utf8`, `Categories/Notations`,
  `Categories/Utf8`.
- `Categories/Adjunction`, `Reflection`, `Coreflection`:
  `Categories/Adjoint`, `Categories/Adjoint/Core`,
  `Categories/Adjoint/UnitCounit`,
  `Categories/Adjoint/UnitCounitCoercions`,
  `Categories/Adjoint/Identity`, `Categories/Adjoint/Notations`,
  `Categories/Adjoint/Utf8`, `Categories/Adjoint/UniversalMorphisms`,
  `Categories/Adjoint/UniversalMorphisms/Core`,
  `Categories/UniversalProperties`.
- `Categories/Comma`, `Slice`, `Coslice`: `Categories/Comma`,
  `Categories/Comma/Core`, `Categories/Comma/Dual`,
  `Categories/Comma/Functorial`, `Categories/Comma/InducedFunctors`,
  `Categories/Comma/Notations`, `Categories/Comma/Projection`,
  `Categories/Comma/ProjectionFunctors`, `Categories/Comma/Utf8`.
- `Categories/Yoneda`, `Representable`, `Presheaf`, `Elements`,
  `ElementsFibration`: `Categories/Yoneda`, `Categories/HomFunctor`,
  `Categories/Grothendieck`, `Categories/Grothendieck/ToSet`,
  `Categories/Grothendieck/ToSet/Core`,
  `Categories/Grothendieck/ToSet/Morphisms`,
  `Categories/Grothendieck/ToSet/Univalent`.
- `Categories/KanExtension`, `LanSets`, `RanSets`:
  `Categories/KanExtensions`, `Categories/KanExtensions/Core`,
  `Categories/KanExtensions/Functors`.
- `Categories/Univalent` (sets, univalent under Univalence):
  `Categories/SetCategory`, `Categories/SetCategory/Core`,
  `Categories/SetCategory/Morphisms`, `Categories/SetCategory/Functors`,
  `Categories/SetCategory/Functors/SetProp`.
- `Categories/Monoidal`: `Categories/Monoidal/MonoidalCategory`.
- `Categories/ZeroObject`, `DirectSum`, `Additive`:
  `Categories/Additive/Additive`, `Categories/Additive/Biproducts`,
  `Categories/Additive/SemiAdditive`, `Categories/Additive/ZeroObjects`.
- `Algebra/IntInitial`, `Integers`, `IntegersOrder`, `IntegersInduction`,
  `IntegersAbs`
  (section 2's number-system interfaces (a), 2026-10-22):
  `Classes/interfaces/integers`, `Classes/orders/integers`,
  `Classes/orders/nat_int`, `Classes/orders/naturals`,
  `Classes/theory/integers`, `Classes/theory/int_abs`,
  `Algebra/Rings/Z`.
- `Algebra/RationalsToField`, `RationalsInterface`,
  `RationalsInterfaceOrder` (number-system interfaces (b), 2026-10-22):
  `Classes/interfaces/rationals`, `Classes/interfaces/round`, and of
  `Classes/theory/rationals` the order, averages and density.
- `Numbers/BinNat`, `BinNatSemiRing`, `BinNatOrder`, `BinNatSub`,
  `Algebra/BinNatInitial` (section 2's binary naturals, 2026-10-22): `Classes/implementations/binary_naturals`.
- `Numbers/QPos`, `QAbs`, `Premetric`, `PremetricQ`, `PremetricProd`,
  `PremetricMaps`, `PremetricPairs`, `PremetricInterval`,
  `PremetricQOps` (section 12's premetric spaces, 2026-10-22):
  `Classes/theory/premetric`, and of `Classes/theory/rationals` `Q+`
  and the absolute value.
- `Algebra/Commutator`, `CommutatorSubgroup`, `ThreeSubgroups`,
  `Abelianization`, `AbelianizationUnique`, `Centralizer`, `Perfect`
  (section 9's groups (b), 2026-10-22): `Algebra/Groups/Commutator`,
  `Algebra/Groups/Perfect`, `Algebra/AbGroups/Centralizer`,
  `Algebra/AbGroups/Abelianization`.
- `Categories/WildCore`, `WildStrong`, `WildInitialTerminal`,
  `WildBasepointFunctor`, `WildGroupoid`, `WildPaths`, `WildOpposite`,
  `WildUniverse`, `WildSum`, `WildProd`, `WildPiSigma` (split from
  `WildCore` and `WildConstructions` by S7-8, 2026-10-22), with
  `WildPreCategory` relating
  them to section 7's precategories (section 7's wild categories (a),
  2026-10-22): `WildCat/Core`, `WildCat/Paths`, `WildCat/Opposite`,
  `WildCat/Induced`, `WildCat/Universe`, `WildCat/EmptyCat`,
  `WildCat/UnitCat`, `WildCat/Sum`, `WildCat/Prod`, `WildCat/Forall`,
  `WildCat/Sigma`. Their `HasEquivs` and (2,1)-category instances
  moved to node 11.
- `Categories/WildEquiv`, `WildEquivMove`, `WildEquivFunctor` (the
  last two split from `WildEquiv` by S7-8, 2026-10-22), `WildEquivCore`,
  `WildEquivInstances`, `WildSquare`, `WildPointed` (section 7's wild
  categories (b),
  2026-10-22): `WildCat/Equiv`, `WildCat/Square`, `WildCat/PointedCat`,
  with the `HasEquivs` instances of `WildCat/Universe`, `Prod` and
  `Induced`. The (2,1)-category instances moved to node 12.
- `Categories/WildNatTrans`, `WildNatEquiv`, `WildFunctorCat`,
  `WildBifunctor`, `WildBifunctorCompose`, `WildTwoOneCat` (section 7's
  wild categories (c), 2026-10-22): `WildCat/NatTrans`,
  `WildCat/FunctorCat`, `WildCat/Bifunctor`, `WildCat/TwoOneCat`,
  `WildCat/Graph`, `WildCat/Category`, with the (2,1)-category
  instances of `WildCat/Paths` and `WildCat/Universe`.
- `Categories/WildEquivGpd`, `WildZeroGpd`, `WildZeroGpdLimits`
  (section 7's wild categories (c2), 2026-10-22): `WildCat/EquivGpd`,
  `WildCat/ZeroGroupoid`.
- `Categories/WildYoneda`, `WildYonedaZeroGpd`, `WildAdjoint`,
  `WildAdjointBuild` (section 7's wild categories (c3), 2026-10-22):
  `WildCat/Yoneda`, `WildCat/Adjoint`.
- `Categories/WildProducts`, `WildBinProducts`, `WildBinProductsFunctor`,
  `WildBinProductsSym`, `WildCoproducts`, `WildBinCoproducts`,
  `WildPullbacks`, `WildEpiStable` (section 7's wild categories (d),
  2026-10-22): `WildCat/Products`, `WildCat/Coproducts`,
  `WildCat/Pullbacks`, `WildCat/EpiStable`. The associators and
  monoidal instances of products and coproducts are in
  `WildBinProductsAssoc`, `WildBinProductsMonoidal` and
  `WildBinCoproductsMonoidal` (node 14's (e2b), 2026-10-22); the
  abelian part of `EpiStable` and its tactics moved to node 16.
- `Categories/WildMonoidal`, `WildBraiding`, `WildSymmetricMonoidal`,
  `WildMonoidalCoherence` (section 7's wild categories (e),
  2026-10-22): `WildCat/Monoidal`. Its `ismonoidal_op'` and
  `issymmetricmonoidal_op'` are in `WildMonoidalOp` (node 14's (e2b),
  2026-10-22), where the cocartesian structure uses them.
- `Categories/WildTwist`, `WildTwistMonoidal`, `WildTwistHexagon`
  (section 7's wild categories (e2), 2026-10-22):
  `WildCat/MonoidalTwistConstruction`.
- `Categories/WildMonoidObject`, `WildMonoidObjectOp`,
  `WildMonoidEnriched` (section 7's wild categories (e3), 2026-10-22):
  `Algebra/Categorical/MonoidObject`.
- `Categories/WildDisplayed`, `WildDisplayedTotal`,
  `WildDisplayedFunctor`, `WildDisplayedEquiv`,
  `WildDisplayedEquivCompose`, `WildDisplayedEquivLaws`,
  `WildDisplayedEquivMaps` (section 7's wild categories (f),
  2026-10-22): `WildCat/Displayed`, `WildCat/DisplayedEquiv`.
- `Categories/WildAbGroup0Gpd`, `WildAbEnriched`, `WildAbEpiStable`
  (section 7's wild categories (g), 2026-10-22): `WildCat/AbEnriched`,
  with the abelian part of `WildCat/EpiStable`; its tactics are not
  ported, as they rewrite with `WildCat/SetoidRewrite`.
- `Categories/WildFourLemma`, `WildDiagramLemmas`, `WildThreeByThree`,
  `WildBabyDragon` (section 7's wild categories (g2) and (g3),
  2026-10-22): `WildCat/HomologicalAlgebra`, its chases written by
  hand.
- `Categories/SigmaCategory`, `SigmaCategoryIso`, `SigmaUnivalent`,
  `SumCategory`, `StrictCategory`, `SectionCategory` (node 19,
  2026-10-22):
  `Categories/Category/Sigma`, `Categories/Category/Sigma/Core`,
  `Categories/Category/Sigma/OnMorphisms`,
  `Categories/Category/Sigma/OnObjects`,
  `Categories/Category/Sigma/Univalent`,
  `Categories/Category/Subcategory`,
  `Categories/Category/Subcategory/Full`,
  `Categories/Category/Subcategory/Wide`, `Categories/Category/Sum`,
  `Categories/Category/Strict`, `Categories/Functor/Sum`,
  `Categories/NaturalTransformation/Sum`, `Categories/DiscreteCategory`,
  `Categories/IndiscreteCategory`, `Categories/CategoryOfSections`,
  `Categories/CategoryOfSections/Core`.
- `Categories/FunctorPath`, `ProdCategory`, `CatPrecategory`,
  `ProductLaws`, `ExponentialLaws`, `ExponentialCurry`,
  `FunctorPointwise`, `FunctorComposeFunctor` (node 20, 2026-10-22):
  `Categories/Cat`, `Categories/Cat/Core`, `Categories/Cat/Morphisms`,
  `Categories/DualFunctor`, `Categories/InitialTerminalCategory`,
  `Categories/InitialTerminalCategory/Core`,
  `Categories/InitialTerminalCategory/Functors`,
  `Categories/InitialTerminalCategory/NaturalTransformations`,
  `Categories/InitialTerminalCategory/Notations`,
  `Categories/ExponentialLaws` and its 14 submodules from `Law0` to
  `Tactics`, `Categories/ProductLaws`, `Categories/Functor/Pointwise`,
  `Categories/Functor/Pointwise/Core`,
  `Categories/Functor/Pointwise/Properties`,
  `Categories/Functor/Prod/Functorial`,
  `Categories/Functor/Composition/Functorial` with its `Attributes`
  and `Core`, `Categories/NaturalTransformation/Pointwise`,
  `Categories/NaturalTransformation/Prod`,
  `Categories/NaturalTransformation/Composition/Functorial`,
  `Categories/FunctorCategory/Functorial`.
- `Categories/AdjunctionPath`, `AdjunctionCompose`,
  `AdjunctionComposeLaws`, `AdjunctionHom` (node 21 (b), 2026-10-22):
  `Categories/Adjoint/Composition`,
  `Categories/Adjoint/Composition/AssociativityLaw`,
  `Categories/Adjoint/Composition/Core`,
  `Categories/Adjoint/Composition/IdentityLaws`,
  `Categories/Adjoint/Composition/LawsTactic`,
  `Categories/Adjoint/Dual`, `Categories/Adjoint/Paths`,
  `Categories/Adjoint/Hom`, `Categories/Adjoint/HomCoercions`.
- `Categories/AdjunctionPointwise`, `AdjunctionMate`,
  `AdjunctionConjugate`, `AdjunctionFunctorial` (node 21 (b2),
  2026-10-22):
  `Categories/Adjoint/Pointwise`, `Categories/Adjoint/Functorial`,
  `Categories/Adjoint/Functorial/Core`,
  `Categories/Adjoint/Functorial/Laws`,
  `Categories/Adjoint/Functorial/Parts`.
- `Categories/GroupoidCategory`, `GroupoidCat`,
  `FundamentalPregroupoid` (node 22, 2026-10-22):
  `Categories/GroupoidCategory`, `Categories/GroupoidCategory/Core`,
  `Categories/GroupoidCategory/Dual`,
  `Categories/GroupoidCategory/Morphisms`,
  `Categories/CategoryOfGroupoids`,
  `Categories/FundamentalPreGroupoidCategory`,
  `Categories/HomotopyPreCategory`.
- `Categories/Pseudofunctor`, `PseudofunctorCat` (node 24 (a),
  2026-10-22): `Categories/Pseudofunctor`,
  `Categories/Pseudofunctor/Core`, `Categories/Pseudofunctor/FromFunctor`,
  `Categories/Pseudofunctor/Identity`,
  `Categories/Pseudofunctor/RewriteLaws`,
  `Categories/InitialTerminalCategory/Pseudofunctors`.
- `Categories/Structure` (node 23, 2026-10-22): `Categories/Structure`,
  `Categories/Structure/Core`, `Categories/Structure/IdentityPrinciple`,
  `Categories/Structure/Notations`, `Categories/Structure/Utf8`.
- `Categories/PseudonaturalTransformation`, `LaxComma`, `LaxCommaLaws`
  (node 24 (b), 2026-10-22): `Categories/PseudonaturalTransformation`,
  `Categories/PseudonaturalTransformation/Core`, `Categories/LaxComma`,
  `Categories/LaxComma/Core`, `Categories/LaxComma/CoreLaws`,
  `Categories/LaxComma/CoreParts`, `Categories/LaxComma/Notations`,
  `Categories/LaxComma/Utf8`.
- `Categories/Grothendieck`, `GrothendieckLaws` (node 24 (c),
  2026-10-22): `Categories/Grothendieck/ToCat`,
  `Categories/Grothendieck/PseudofunctorToCat`,
  `Categories/DependentProduct`.
- `Categories/Profunctor` (node 25, 2026-10-22): `Categories/Profunctor`,
  `Categories/Profunctor/Core`, `Categories/Profunctor/Identity`,
  `Categories/Profunctor/Notations`,
  `Categories/Profunctor/Representable`, `Categories/Profunctor/Utf8`.
- `Categories/ChainCategory`, `SimplicialSets` (node 26, 2026-10-22):
  `Categories/ChainCategory`, `Categories/NatCategory`,
  `Categories/SimplicialSets`, `Categories/SemiSimplicialSets`.
- `OrderTheory/PowerSets`, `GCH` (node 27 (a), 2026-10-22): `Sets/Powers`,
  `Sets/GCH`.
- `OrderTheory/OrdinalTrichotomy`, `Choice`, `PowerResizing`,
  `SegmentImages`, `Hartogs` (node 27 (b), 2026-10-22): `Sets/AC`,
  `Sets/Hartogs`.
- `OrderTheory/CardinalEquivalences`, `CantorVariants`, `GCHtoAC` (node
  27 (c), 2026-10-22): `Sets/GCHtoAC`.
- `Numbers/Locator`, `LocatorBounds`, `LocatorArith`, `LocatorLimit`
  (node 28, 2026-10-22): `Analysis/Locator`; the product, which it
  aborts, is original in `Numbers/LocatorScale` and `LocatorTimes`
  (section 2's Reals, constructive (e2), 2026-10-23).
- `Combinatorics/CompactTypes`, `CompactClosure`, `CompactImages` (node 29, 2026-10-22):
  `Misc/CompactTypes` without the section `Uniform_Search`.
- `Topology/UStructure`, `BarInduction`, `BarInductionTypes`,
  `FanTheorem`, `UniformSearch` (node 30, 2026-10-22): `Misc/UStructures`,
  `Misc/BarInduction`, `Misc/FanTheorem`, the section `Uniform_Search`
  of `Misc/CompactTypes`, and the declarations of
  `Spaces/NatSeq/UStructure`, which name `Misc/UStructures`.

## Existing node

- Section 1, operation classes and order predicates:
  `Classes/orders/maps` (order-preserving, order-reflecting and strictly
  order-preserving maps; `OrderTheory/MonotoneMaps` has the first),
  `Classes/orders/sum` (the order on a sum, section 3's sums),
  `Classes/implementations/pointwise` (the pointwise operations, as
  `plus_pointwise` gives them).
- Section 1, ordered algebra, and section 2's Reals, constructive (a):
  `Classes/interfaces/archimedean`, `Classes/orders/archimedean`,
  `Classes/interfaces/cauchy`.
- Section 4, lists: `Classes/implementations/ne_list`.
- Section 7, monads: `Classes/interfaces/monad` (a monad on types, a
  special case of `Categories/Monad`).
- Section 7, limits and colimits of diagrams: `Categories/Limits`,
  `Categories/Limits/Core`, `Categories/Limits/Functors` (limits as a
  Kan extension along the functor to the terminal precategory).
- Section 9, normal subgroups and quotients: `Algebra/Congruence` (a
  relation respecting the group operation).
- Section 9, abelian groups: `Algebra/AbGroups`,
  `Algebra/AbGroups/AbelianGroup` (the abelian quotient and the
  subgroups of an abelian group normal).
- Section 9, monoids: `Algebra/Monoids/Monoid`.
- Section 9, the aggregators of the covered rows, which only
  re-export: `Algebra/Groups`, `Algebra/Rings`.

## New nodes, in the order they are taken

The order is the decision's: what is left of `Classes`; `Algebra`'s
groups, abelian groups, rings and universal algebra; `WildCat`; `AbSES`
and `Ext`; what is left of `Categories`; `Sets`, `Analysis`, `Misc`.
Within that, prerequisites come first. Each is a row of the section
named, with the same text.

1. Landed 2026-10-22: section 2's number-system interfaces, (a) the
   integers and (b) the rationals, now under "Covered"; the lemmas of
   `Classes/theory/rationals` on `Q+` and the absolute value moved to
   node 3.
2. Landed 2026-10-22: section 2's binary naturals, now under
   "Covered".
3. Landed 2026-10-22: section 12's premetric spaces, (a) to (c), now
   under "Covered".
4. Landed 2026-10-22: section 9's groups (b), now under "Covered".
5. Landed 2026-10-22: section 9's groups (c), now under "Covered".
6. Landed 2026-10-22: section 9's abelian groups (b), now under
   "Covered".
7. Landed 2026-10-22: section 9's rings (b), now under "Covered".
8. Landed 2026-10-22: section 9's universal algebra (c), now under
   "Covered".
9. Landed 2026-10-22: section 9's higher groups, now under "Covered".
10. Landed 2026-10-22: section 7's wild categories (a), now under
    "Covered"; `WildCat/Graph` and `WildCat/Category`, the wild
    categories of graphs and of categories, need functor categories and
    moved to node 12.
11. Landed 2026-10-22: section 7's wild categories (b), now under
    "Covered"; `WildCat/TwoOneCat`, `WildCat/EquivGpd` and
    `WildCat/ZeroGroupoid` need natural transformations and moved to
    node 12, and `WildCat/SetoidRewrite` waits on the backlog's
    allow-list question.
12. Section 7, wild categories (c), (c2) and (c3), split on
    2026-10-22, all landed 2026-10-22, now under "Covered". Left:
    `WildCat/SetoidRewrite`, blocked until the backlog's allow-list
    question is settled.
13. Landed 2026-10-22: section 7's wild categories (d), now under
    "Covered"; the associators and the cartesian and cocartesian
    monoidal instances moved to node 14, and `EpiStable`'s
    `IsAbEpiStable` and diagram-chasing tactics to node 16.
14. Landed 2026-10-22: section 7's wild categories (e)
    `WildCat/Monoidal`, (e2) `WildCat/MonoidalTwistConstruction`, (e2b)
    the associators and monoidal instances of `WildCat/Products` and
    `Coproducts` with `Monoidal`'s `ismonoidal_op'` and
    `issymmetricmonoidal_op'`, and (e3)
    `Algebra/Categorical/MonoidObject`, all now under "Covered".
15. Landed 2026-10-22: section 7's wild categories (f), now under
    "Covered".
16. Section 7, wild categories (g), (g2) and (g3), split on
    2026-10-22, all landed 2026-10-22, now under "Covered".
17. Section 9, short exact sequences of abelian groups (a), split on
    2026-10-22 into (a), (a2) and (a3), `Algebra/AbSES/Core` in three
    parts, and (a4), the rest, itself split on 2026-10-22 into (a4)
    direct sums and pullback with its pointed form, (a5) pullback's
    pseudo-functoriality and (a6) pushouts; (a) landed 2026-10-22 in
    `Algebra/AbGroupPath`, `AbSES` and `AbSESPath`, with
    `AlgebraPrecategory` since the fix of S9-5, (a2)
    2026-10-22 in `Algebra/AbSESWild`, `AbSESPathData` and
    `AbSESLoops`, (a3) 2026-10-22 in `Algebra/AbSESMorphism`, `AbSESSplit`
    and `AbSESKernel`, (a4) 2026-10-22 in `Algebra/BiprodFunctor`,
    `AbSESDirectSum`, `AbSESPullback` and `AbSESPullbackFunctor`, (a5)
    2026-10-22 in `Algebra/AbSESPullbackLaws`, `AbSESPullbackComplex`
    and `AbSESPullbackFiber`, (a6) 2026-10-22 in `Algebra/AbSESPushout`,
    `AbSESPushoutFunctor` and `AbSESPushoutLaws`, all without
    `Pullback`'s and `Pushout`'s four functor instances on `AbGroup^op`:
    `Algebra/AbSES`, `Algebra/AbSES/Core`, `Algebra/AbSES/DirectSum`,
    `Algebra/AbSES/Pullback`, `Algebra/AbSES/Pushout`.
18. Section 9, short exact sequences of abelian groups (b), split on
    2026-10-22 into (b), the Baer sum and Ext, landed 2026-10-22 in
    `Algebra/AbSESBaerSum`, `AbSESBaerAssoc` and `AbExt` (without
    `ishspace_abses` and the instances on `AbGroup^op`):
    `Algebra/AbSES/BaerSum`, `Algebra/AbSES/Ext`; (b2), the fibre
    sequence, landed 2026-10-22 in `Algebra/AbSESPullbackPreimage`,
    `AbSESPullbackFiberSeq` and `AbSESPullbackExact`:
    `Algebra/AbSES/PullbackFiberSequence`; (b3), the six-term
    sequence, landed 2026-10-22 in `Algebra/AbSESSixTerm` and
    `AbSESSixTermExt`: `Algebra/AbSES/SixTerm` (to
    `isexact_ext_contra_sixterm_v`); and (b4), `Ext(Z/n, A) ≅ A/n`,
    landed 2026-10-22 in `Algebra/AbIntHom` and `AbExtCyclic`:
    `Algebra/AbSES/SixTerm` (from `cyclic'`), `Spaces/FreeInt`.
19. Landed 2026-10-22: section 7's constructions on precategories, now
    under "Covered"; `Categories/DependentProduct` needs `Cat` and the
    Grothendieck construction and moved to node 24.
20. Landed 2026-10-22: section 7's precategory of precategories and the
    exponential laws, now under "Covered".
21. Section 7, adjunctions (b), split on 2026-10-22 into (b), the
    composition, dual, path and hom-set modules, and (b2),
    `Categories/Adjoint/Pointwise` and `Categories/Adjoint/Functorial*`,
    both landed 2026-10-22 and now under "Covered"; the whole list:
    `Categories/Adjoint/Composition`,
    `Categories/Adjoint/Composition/AssociativityLaw`,
    `Categories/Adjoint/Composition/Core`,
    `Categories/Adjoint/Composition/IdentityLaws`,
    `Categories/Adjoint/Composition/LawsTactic`,
    `Categories/Adjoint/Dual`, `Categories/Adjoint/Paths`,
    `Categories/Adjoint/Pointwise`, `Categories/Adjoint/Functorial`,
    `Categories/Adjoint/Functorial/Core`,
    `Categories/Adjoint/Functorial/Laws`,
    `Categories/Adjoint/Functorial/Parts`, `Categories/Adjoint/Hom`,
    `Categories/Adjoint/HomCoercions`.
22. Landed 2026-10-22: section 7's groupoids as precategories, now
    under "Covered".
23. Landed 2026-10-22: section 7's structure identity principle, now
    under "Covered".
24. Section 7, pseudofunctors and the Grothendieck construction, split
    on 2026-10-22 into (a) pseudofunctors, landed 2026-10-22 in
    `Categories/Pseudofunctor` and `PseudofunctorCat` and now under
    "Covered" (without `RewriteLaws`' `_inverse_for_rewrite` forms);
    (b) pseudonatural transformations and lax comma precategories,
    landed 2026-10-22 in `Categories/PseudonaturalTransformation`,
    `LaxComma` and `LaxCommaLaws` and now under "Covered" (without the
    typeclass-chosen notations); and (c) the Grothendieck construction
    and the dependent product (`DependentProduct` from node 19), landed
    2026-10-22 in `Categories/Grothendieck` and `GrothendieckLaws` and
    now under "Covered" (without the notation `Pi`).
25. Landed 2026-10-22: section 7's profunctors, now under "Covered"
    (without the notations `-|->`, `⇸` and `1`).
26. Landed 2026-10-22: section 7's simplicial and semisimplicial
    sets, now under "Covered".
27. Landed 2026-10-22: section 3's Hartogs numbers and GCH implies AC,
    now under "Covered"; split on 2026-10-22 into (a) `Sets/Powers` and `Sets/GCH`, landed 2026-10-22 in
    `OrderTheory/PowerSets` and `GCH` and now under "Covered"; (b)
    `Sets/AC`, `Sets/Hartogs`, landed 2026-10-22 in
    `OrderTheory/OrdinalTrichotomy`, `Choice`, `PowerResizing`,
    `SegmentImages` and `Hartogs`; and (c) `Sets/GCHtoAC`, landed
    2026-10-22 in `OrderTheory/CardinalEquivalences`, `CantorVariants`
    and `GCHtoAC`.
28. Landed 2026-10-22: section 2's locators for real numbers, now
    under "Covered"; the product, which Coq-HoTT aborts, is section 2's
    Reals, constructive (e2), original.
29. Landed 2026-10-22: section 4's compact types, now under
    "Covered"; the section `Uniform_Search` needs `Misc/UStructures`
    and moved to node 30.
30. Landed 2026-10-22: section 12's bar induction and the fan
    theorem, now under "Covered".

A node of more than about ten Coq-HoTT modules (19, 20, 21, 24) is not
more than about ten Quince files: the `Notations`, `Utf8`, `Core` and
`Laws` splits of Jason Gross's library merge into the files they serve.
