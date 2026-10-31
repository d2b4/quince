# UniMath

- Upstream: <https://github.com/UniMath/UniMath>
- License: the UniMath license (MIT-style: free use and redistribution
  with the notice kept), `LICENSE.md` in the repository, read 2026-10-16;
  kept verbatim in `docs/sources/licenses/UniMath.md`.
- Commit the ports read from: `5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94`
  (the commit the earlier experiment pinned).
- Route: translated by hand from UniMath's Coq into Coq-HoTT vocabulary;
  the header of each file names the UniMath module and author.

| UniMath module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| UniMath.Combinatorics.Equivalence_Relations | `theories/Combinatorics/EquivRelClosure.v` | 35 | reproved (the closure is an `IsEquivRel` of `Hierarchy/Orders`) |
| UniMath.Combinatorics.GraphPaths | `theories/Combinatorics/GraphPaths.v` | 79 | reproved |
| UniMath.Combinatorics.Graph | `theories/Combinatorics/Graph.v` | 143 | adapted [1] |
| UniMath.Combinatorics.MetricTree (Tree, tree_deceq, tree_isaset, tree_induction) | `theories/Combinatorics/MetricTree.v` | 102 | adapted [2] |
| UniMath.Combinatorics.MetricTree (nat_tree) | `theories/Numbers/NatTree.v` | 102 | reproved [3] |
| UniMath.Combinatorics.KFiniteTypes (kfinstruct, iskfinite and their closure) | `theories/Combinatorics/KFiniteTypes.v` | 331 | adapted [4] |
| UniMath.Combinatorics.KFiniteTypes (kfinstruct_dec_finstruct, iskfinite_dec_to_isfinite) | `theories/Combinatorics/KFiniteDecidable.v` | 331 | reproved [5] |
| UniMath.Combinatorics.KFiniteSubtypes | `theories/Combinatorics/KFiniteSubtypes.v` | 206 | adapted [6] |
| UniMath.Topology.Topology (sections Open, Topology_pty, Neighborhood) | `theories/Topology/Space.v` | 1317 | reproved [7] |
| UniMath.Topology.Filters (sections Filter_def to filterim and the filter version of limits) | `theories/Topology/Filter.v` | 1540 | adapted [8] |
| UniMath.Topology.Filters (sections filterdirprod, filternat, filtertop, filterintersection) | `theories/Topology/FilterConstructions.v` | 1540 | adapted [9] |
| UniMath.Topology.Topology (`locally`, `is_filter_lim`, `is_lim`, `continuous_at`, `continuous_comp`) | `theories/Topology/FilterLimit.v` | 1317 | reproved [10] |
| UniMath.Topology.CategoryTop (the morphisms of `top_disp_cat_ob_mor`, `continuous_funcomp`, `isaprop_continuous`) | `theories/Topology/ContinuousMap.v` | 40 | reproved [11] |
| UniMath.Topology.CategoryTop (`top_disp_cat_data`, `top_disp_cat_axioms`, `disp_top`) | `theories/Topology/CategoryTop.v` | 40 | reproved [12] |
| UniMath.Combinatorics.Maybe | `theories/Combinatorics/Maybe.v` | 43 | mechanical |
| UniMath.Combinatorics.DecSet | `theories/Combinatorics/DecSet.v` | 18 | adapted (record over DecidablePaths; Bool instance added) |
| UniMath.Combinatorics.BoundedSearch | `theories/Combinatorics/BoundedSearch.v` | 124 | adapted (minimality truncated, no Funext; Coq-HoTT has its own port, HoTT.Misc.BoundedSearch) |
| UniMath.OrderTheory.DCPOs.Core.Basics | `theories/OrderTheory/DCPOs.v` | 413 | reproved [13] |
| UniMath.OrderTheory.DCPOs.Core.Basics (upper and least upper bounds, `eq_lub`) | `theories/OrderTheory/LeastUpperBounds.v` | 413 | reproved (split from `DCPOs.v` on 2026-10-22, known defect S3-5; the type of lubs is a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.DirectedSets | `theories/OrderTheory/DirectedSets.v` | 310 | reproved (directed sets are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.WayBelow | `theories/OrderTheory/WayBelow.v` | 194 | mechanical |
| UniMath.OrderTheory.Lattice.CompleteHeyting (the derived top, bottom and lub) | `theories/Hierarchy/CompleteLattice.v` | 756 | reproved [14] |
| UniMath.OrderTheory.Lattice.Lattice (lattice axioms) | `theories/Hierarchy/Lattice.v` | 1612 | reproved [15] |
| UniMath.OrderTheory.Lattice.Lattice (the `Lle` sections) | `theories/Hierarchy/LatticeOrder.v` | 1612 | reproved (the order is a low-priority `Le` instance and an `IsPartialOrder`) |
| UniMath.OrderTheory.Lattice.Bounded | `theories/Hierarchy/BoundedLattice.v` | 55 | reproved (`IsBoundedLattice` class; Bool instance added) |
| UniMath.OrderTheory.Lattice.Lattice and Lattice.Bounded | `theories/Hierarchy/HPropLattice.v` | 55 | reproved (under Univalence; instances of the lattice classes) |
| UniMath.OrderTheory.Lattice.Complement | `theories/Hierarchy/Complement.v` | 35 | adapted (over `IsBoundedLattice`; the choice of complements moved into `IsBooleanAlgebra`) |
| UniMath.OrderTheory.Lattice.Distributive | `theories/Hierarchy/DistributiveLattice.v` | 109 | reproved (`IsDistributiveLattice` class; dual laws proved directly; duality as a named instance) |
| UniMath.OrderTheory.Lattice.Boolean | `theories/Hierarchy/BooleanAlgebra.v` | 83 | reproved [16] |
| UniMath.OrderTheory.Preorders | `theories/OrderTheory/Preorders.v` | 132 | reproved (downward closed subtypes are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 1-3) | `theories/OrderTheory/ScottContinuous.v` | 619 | adapted (is_monotone defined here; structure-identity, Scott-topology and apartness sections not ported) |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 5-7) | `theories/OrderTheory/ScottContinuousMaps.v` | 619 | adapted (record instead of sigma) |
| UniMath.OrderTheory.DCPOs.Examples.Unit | `theories/OrderTheory/UnitDCPO.v` | 149 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.Propositions | `theories/OrderTheory/HPropDCPO.v` | 82 | mechanical (under Univalence) |
| UniMath.OrderTheory.DCPOs.Examples.SubDCPO | `theories/OrderTheory/SubDCPO.v` | 132 | adapted (reuses sub_rel from Preorders; section 3, the DCPO transported along an equivalence of carriers, is original) |
| UniMath.OrderTheory.DCPOs.Examples.Fixpoints | `theories/OrderTheory/FixpointDCPO.v` | 60 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (sections 1-2) | `theories/OrderTheory/LeastFixpoint.v` | 251 | mechanical (section 3 needs the unported exponentials of DCPOs) |
| UniMath.OrderTheory.Lattice.Heyting (the exponential structure) | `theories/Hierarchy/Exponential.v` | 30 | adapted (`Exponential` record over `IsLattice`; uniqueness added) |
| UniMath.OrderTheory.Lattice.Heyting (as a class) | `theories/Hierarchy/Heyting.v` | 30 | reproved (`IsHeytingAlgebra` class with derived `himp`; Bool and Boolean-algebra instances original; `heyting_join_elim`, `boolean_peirce_le` and `boolean_peirce` original, moved from `Logic/HeytingSemantics` on 2026-10-30) |
| UniMath.OrderTheory.DCPOs.Examples.Discrete | `theories/OrderTheory/DiscreteDCPO.v` | 323 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.Equalizers | `theories/OrderTheory/EqualizerDCPO.v` | 216 | reproved (as a sub-DCPO) |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (sections 1-7) | `theories/OrderTheory/ProductDCPO.v` | 939 | adapted (sections 8, 9, 10 are in ProductDCPOBasis.v, ProductScottOpen.v, ProductMaximal.v) |
| UniMath.OrderTheory.DCPOs.Examples.Products | `theories/OrderTheory/DepProductDCPO.v` | 252 | adapted [17] |
| UniMath.OrderTheory.DCPOs.Core.FubiniTheorem | `theories/OrderTheory/Fubini.v` | 240 | reproved (swap for a pair of directed sets proved directly) |
| UniMath.OrderTheory.DCPOs.Core.CoordinateContinuity | `theories/OrderTheory/CoordinateContinuity.v` | 93 | reproved (by antisymmetry, not through Fubini) |
| UniMath.OrderTheory.DCPOs.Core.ScottTopology (sections 1-8) and ScottContinuous (section 8) | `theories/OrderTheory/ScottTopology.v` | 491 | adapted |
| UniMath.OrderTheory.DCPOs.Core.ScottTopology (section 9) | `theories/OrderTheory/ScottOpenSets.v` | 491 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.Exponentials | `theories/OrderTheory/ExponentialDCPO.v` | 356 | adapted (constant-directed-set lemmas replaced by the cofinality lemma) |
| UniMath.OrderTheory.DCPOs.Core.IntrinsicApartness and ScottContinuous (section 9) | `theories/OrderTheory/IntrinsicApartness.v` | 254 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (section 3) | `theories/OrderTheory/LeastFixpointMap.v` | 251 | adapted (cofinality lemma instead of pointwise rewriting) |
| UniMath.OrderTheory.DCPOs.Basis.Continuous (sections 1-4, 8) | `theories/OrderTheory/ContinuousDCPO.v` | 541 | adapted (structure from the property keeps the way-below family one universe up instead of taking its supremum) |
| UniMath.OrderTheory.DCPOs.Basis.Continuous (sections 5-7) | `theories/OrderTheory/ContinuousInterpolation.v` | 541 | mechanical |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 1-5) | `theories/OrderTheory/DCPOBasis.v` | 620 | adapted [18] |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 6-8) | `theories/OrderTheory/DCPOBasisMaps.v` | 620 | adapted (transitivity chains replace rewriting along suprema) |
| UniMath.OrderTheory.DCPOs.Basis.Algebraic | `theories/OrderTheory/AlgebraicDCPO.v` | 250 | adapted (as ContinuousDCPO: the compact family one universe up) |
| UniMath.OrderTheory.DCPOs.Basis.CompactBasis | `theories/OrderTheory/CompactBasis.v` | 420 | adapted (restated: the order is the small copy of way-below; record) |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 8) | `theories/OrderTheory/ProductDCPOBasis.v` | 939 | reproved [19] |
| UniMath.OrderTheory.DCPOs.Elements.Sharp | `theories/OrderTheory/SharpElements.v` | 227 | mechanical |
| UniMath.OrderTheory.DCPOs.Elements.Maximal (sections 2-4) | `theories/OrderTheory/HausdorffSeparated.v` | 467 | adapted (bundled Scott opens; transport replaces rewriting with the basis supremum) |
| UniMath.OrderTheory.DCPOs.Elements.Maximal (sections 1, 5-10) | `theories/OrderTheory/MaximalElements.v` | 467 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 9) | `theories/OrderTheory/ProductScottOpen.v` | 939 | adapted (upward closure replaces rewriting with the constant supremum) |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 10) | `theories/OrderTheory/ProductMaximal.v` | 939 | adapted (componentwise way-below needs no bases) |
| UniMath.OrderTheory.Posets.PosetSum | `theories/OrderTheory/SumPreorder.v` | 225 | adapted (relations on preorders with antisymmetry separate, as DCPOs.v expects) |
| UniMath.OrderTheory.DCPOs.Examples.BinarySums (section 1) | `theories/OrderTheory/BinarySumDirected.v` | 755 | reproved (summand located through [is_inl]/[un_inl], the decision is a proposition) |
| UniMath.OrderTheory.DCPOs.Examples.BinarySums (sections 2-4) | `theories/OrderTheory/BinarySumDCPO.v` | 755 | reproved (cofinality lemma replaces rewriting along suprema) |
| UniMath.OrderTheory.DCPOs.Examples.Sums | `theories/OrderTheory/SumDCPO.v` | 442 | reproved (the common index is a proposition; fibres by transport; one transport lemma replaces the rewriting) |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.Pataraia | `theories/OrderTheory/Pataraia.v` | 295 | mechanical (progressive maps are a record, not a sigma type) |
| UniMath.CategoryTheory.Core.Categories, opp_precat, Categories.HSET.Core, Core.PosetCat, Core.TransportMorphisms (induced_precategory, added 2026-10-21) | `theories/Categories/Category.v` | 1319 | reproved [20] |
| UniMath.CategoryTheory.Core.Functors (identity, composite), opp_precat | `theories/Categories/Functor.v` | 2000 | reproved (partial: a record with named projections) |
| UniMath.CategoryTheory.Core.NaturalTransformations, whiskering | `theories/Categories/NaturalTransformation.v` | 1016 | reproved [21] |
| UniMath.CategoryTheory.FunctorCategory | `theories/Categories/FunctorCategory.v` | 626 | reproved (partial: local named instances, the record the interface) |
| UniMath.CategoryTheory.Core.Isos (identity, composite, inverse), Core.Univalence | `theories/Categories/Iso.v` | 977 | reproved (partial: records `IsIso` and `Iso` with named projections; `IsIso` a proposition by uniqueness of inverses) |
| UniMath.CategoryTheory.Core.Univalence, Core.PosetCat, Categories.HSET.Univalence | `theories/Categories/Univalent.v` | 680 | reproved [22] |
| UniMath.CategoryTheory.yoneda | `theories/Categories/Yoneda.v` | 411 | reproved [23] |
| UniMath.CategoryTheory.Adjunctions.Core (unit, counit, triangle identities) | `theories/Categories/Adjunction.v` | 1008 | reproved (partial: a record of unit, counit and triangle identities; the hom-set equivalence; the identity adjunction) |
| UniMath.CategoryTheory.Limits.Terminal, Initial | `theories/Categories/Terminal.v` | 540 | reproved [24] |
| UniMath.CategoryTheory.Limits.BinProducts, BinCoproducts, Categories.HSET.Limits, Colimits (products and sums of sets) | `theories/Categories/BinProduct.v` | 4324 | reproved [25] |
| UniMath.CategoryTheory.Limits.Graphs.Diagrams, Graphs.Limits, Graphs.Colimits | `theories/Categories/Diagram.v` | 2260 | reproved (partial: records for diagrams, cones, cocones, limits, colimits; limits unique up to isomorphism; the arrow out of a colimit cocone and its uniqueness, added 2026-10-20 for `Adamek.v`; since 2026-10-21 the shape is `Combinatorics/Graph`'s `PreGraph`, not a graph record of its own) |
| UniMath.CategoryTheory.Limits.Equalizers, Limits.Pullbacks | `theories/Categories/Equalizer.v` | 2716 | reproved (partial: the commuting equation and the universal property as `Contr`; the subset and fibre product of sets) |
| UniMath.CategoryTheory.Core.Functors | `theories/Categories/FullyFaithful.v` | 2000 | reproved [26] |
| UniMath.CategoryTheory.Equivalences.Core, Equivalences.FullyFaithful | `theories/Categories/Equivalence.v` | 1025 | reproved [27] |
| UniMath.CategoryTheory.Equivalences.Core | `theories/Categories/EquivalenceFromFF.v` | 832 | reproved [28] |
| UniMath.CategoryTheory.catiso, Equivalences.Core | `theories/Categories/CategoryIso.v` | 1540 | reproved [29] |
| UniMath.CategoryTheory.CategoryEquality, catiso | `theories/Categories/CategoryEquality.v` | 966 | reproved [30] |
| UniMath.CategoryTheory.slicecat | `theories/Categories/Slice.v` | 1012 | reproved [31] |
| UniMath.CategoryTheory.coslicecat | `theories/Categories/Coslice.v` | 225 | reproved (partial: the precategory and its forgetful functor) |
| UniMath.CategoryTheory.CommaCategories | `theories/Categories/Comma.v` | 647 | reproved [32] |
| UniMath.CategoryTheory.Monads.Monads | `theories/Categories/Monad.v` | 664 | reproved [33] |
| UniMath.CategoryTheory.Monads.MonadAlgebras | `theories/Categories/MonadAlgebra.v` | 416 | reproved (partial: since 2026-10-21 an algebra is a `FunctorAlgebra` algebra of the functor with the property class `IsMonadAlg`, its morphisms `AlgebraMor`, the precategory induced along the inclusion; the adjunction by unit and counit) |
| UniMath.CategoryTheory.Monads.KleisliCategory | `theories/Categories/Kleisli.v` | 441 | reproved (partial: since 2026-10-21 the precategory and the two functors are `RelativeKleisli`'s for the monad restricted along the identity; the adjunction by unit and counit; the comparison of monads componentwise) |
| UniMath.CategoryTheory.Exponentials | `theories/Categories/Exponential.v`, `theories/Categories/CartesianClosed.v` | 1207 | reproved [34] |
| UniMath.CategoryTheory.Categories.HSET.Structures | `theories/Categories/CartesianClosed.v` | 636 | reproved [35] |
| UniMath.CategoryTheory.Presheaf, with UniMath.CategoryTheory.FunctorCategory | `theories/Categories/Presheaf.v` | 429 | reproved [36] |
| UniMath.CategoryTheory.Elements | `theories/Categories/Elements.v` | 706 | reproved [37] |
| UniMath.CategoryTheory.RepresentableFunctors.Representation | `theories/Categories/Representable.v` | 1064 | reproved [38] |
| UniMath.CategoryTheory.Adjunctions.Reflections | `theories/Categories/Reflection.v` | 689 | reproved [39] |
| UniMath.CategoryTheory.Adjunctions.Coreflections | `theories/Categories/Coreflection.v` | 689 | reproved (partial: as for Reflections, dually; sections 1 and 2 from Reflection at the opposite functor) |
| UniMath.CategoryTheory.LeftKanExtension | `theories/Categories/KanExtension.v`, `theories/Categories/LanSets.v` | 668 | reproved [40] |
| UniMath.CategoryTheory.RightKanExtension | `theories/Categories/KanExtension.v`, `theories/Categories/RanSets.v` | 226 | reproved [41] |
| UniMath.CategoryTheory.Monoidal.Categories, with Monoidal.WhiskeredBifunctors | `theories/Categories/Monoidal.v` | 2796 | reproved [42] |
| UniMath.CategoryTheory.Monoidal.Examples.CartesianMonoidal, Monoidal.Examples.SetCartesianMonoidal | `theories/Categories/CartesianMonoidal.v` | 705 | reproved [43] |
| UniMath.CategoryTheory.Monoidal.Functors | `theories/Categories/MonoidalFunctor.v`, `theories/Categories/MonoidalNat.v` | 1959 | reproved [44] |
| UniMath.CategoryTheory.Monoidal.Categories, sections 3, 4 and 6 | `theories/Categories/MonoidalCoherence.v` | 2048 | reproved [45] |
| UniMath.Algebra.GroupAction | `theories/Algebra/GroupAction.v` | 750 | reproved [46] |
| UniMath.Algebra.Free_Monoids_and_Groups (Floris van Doorn) | `theories/Algebra/FreeMonoid.v` | 773 | reproved [47] |
| UniMath.CategoryTheory.Limits.Zero | `theories/Categories/ZeroObject.v` | 200 | reproved [48] |
| UniMath.CategoryTheory.Monics, Epis, Categories.HSET.MonoEpiIso | `theories/Categories/MonicEpi.v` | 694 | reproved (predicates on morphisms; the subcategory of monics and the functor-category monics left out) |
| UniMath.CategoryTheory.Limits.Kernels | `theories/Categories/Kernel.v` | 579 | reproved [49] |
| UniMath.CategoryTheory.Limits.Cokernels | `theories/Categories/Cokernel.v` | 555 | reproved (the dual of Kernel.v) |
| UniMath.CategoryTheory.PrecategoriesWithAbgrops, PreAdditive | `theories/Categories/Preadditive.v` | 1355 | reproved [50] |
| UniMath.CategoryTheory.PreAdditive (the monics and epis section) | `theories/Categories/PreadditiveKernel.v` | 1100 | reproved (monics and epis characterised by vanishing composites in both directions) |
| UniMath.CategoryTheory.Limits.BinDirectSums | `theories/Categories/DirectSum.v` | 902 | reproved (over the Preadditive class; maps into and out of a direct sum by the sum formulas from the start) |
| UniMath.CategoryTheory.Additive, Limits.BinDirectSums | `theories/Categories/Additive.v` | 1518 | reproved (chosen zero object and direct sums; quotients and the kernel-equalizer correspondence left out) |
| UniMath.CategoryTheory.Abelian | `theories/Categories/Abelian.v` | 1492 | reproved [51] |
| UniMath.CategoryTheory.Abelian | `theories/Categories/AbelianKernel.v` | 1492 | reproved (zero kernels detect monics through the groups of morphisms rather than coequalizers) |
| UniMath.CategoryTheory.AbelianPushoutPullback, PseudoElements | `theories/Categories/AbelianPullback.v` | 373 | reproved [52] |
| UniMath.CategoryTheory.ShortExactSequences, PseudoElements | `theories/Categories/Exact.v` | 1056 | reproved [53] |
| UniMath.CategoryTheory.ShortExactSequences | `theories/Categories/ShortExact.v` | 1056 | reproved (over the exactness of `Exact`; the opposite and the pullback and pushout correspondences left out) |
| UniMath.CategoryTheory.FiveLemma | `theories/Categories/FourLemma.v` | 639 | adapted (statements only; since 2026-10-22 proved from `WildFourLemma` through `AbelianEpiStable`) |
| UniMath.CategoryTheory.FiveLemma | `theories/Categories/FiveLemma.v` | 639 | reproved (over the four lemmas; rows as explicit morphisms rather than a record of five-row data) |
| UniMath.OrderTheory.Posets.Basics | `theories/OrderTheory/PartialOrder.v` | 203 | adapted (record on any type over `Hierarchy/Orders`'s `IsPartialOrder`, the laws one field; set-ness derived) |
| UniMath.OrderTheory.Posets.MonotoneFunctions (sections 1-3) | `theories/OrderTheory/MonotoneMaps.v` | 355 | adapted (record; preorder structures shown to be propositions for the equality of orders) |
| UniMath.OrderTheory.Posets.MonotoneFunctions (section 4) | `theories/OrderTheory/MonotoneMapOrder.v` | 355 | mechanical |
| UniMath.OrderTheory.Posets.PointedPosets (sections 1-5) | `theories/OrderTheory/PointedPartialOrder.v` | 529 | adapted (records) |
| UniMath.OrderTheory.Posets.PointedPosets (sections 6-8) | `theories/OrderTheory/PointedPartialOrderMaps.v` | 529 | mechanical |
| UniMath.OrderTheory.Posets.LiftPoset | `theories/OrderTheory/LiftPartialOrder.v` | 169 | mechanical |
| UniMath.OrderTheory.Posets.QuotientPoset (sections 1, 2, 4) | `theories/OrderTheory/QuotientPartialOrder.v` | 534 | reproved [54] |
| UniMath.OrderTheory.Posets.QuotientPoset (section 3) | `theories/OrderTheory/SmashLowerSet.v` | 534 | adapted (the smash product named as the quotient) |
| UniMath.Algebra.GaussianElimination.RowOps (Add_Row, Mult_Row) | `theories/LinearAlgebra/RowOps.v` | 465 | adapted [55] |
| UniMath.Algebra.GaussianElimination.RowOps (Switch_Row) | `theories/LinearAlgebra/RowSwitch.v` | 465 | adapted (as `RowOps.v`; `matrix_inverse_solutions` added) |
| UniMath.Algebra.GaussianElimination.Elimination (Echelon_Form) | `theories/LinearAlgebra/Echelon.v` | 1383 | adapted [56] |
| UniMath.Algebra.GaussianElimination.Elimination | `theories/LinearAlgebra/Elimination.v` | 1383 | reproved [57] |
| UniMath.Algebra.GaussianElimination.Corollaries (BackSub) | `theories/LinearAlgebra/BackSubstitution.v` | 744 | reproved [58] |
| UniMath.Algebra.GaussianElimination.Corollaries (Inverse, Misc) | `theories/LinearAlgebra/Invertible.v` | 744 | reproved [59] |
| UniMath.CategoryTheory.FunctorAlgebras (Algebra_Definition, Lambeks_lemma; section Nats in sets) | `theories/Categories/FunctorAlgebra.v` | 813 | adapted [60] |
| UniMath.CategoryTheory.Chains.Chains (nat_graph, initChain, is_omega_cocont); Limits.Graphs.Colimits (mapdiagram, mapcocone) | `theories/Categories/Chain.v` | 150 | adapted (chains built from objects and neighbouring morphisms, cocones from legs commuting with them; `chain_mor` and connectedness not ported) |
| UniMath.CategoryTheory.Chains.Adamek | `theories/Categories/Adamek.v` | 212 | reproved [61] |
| UniMath.CategoryTheory.ProductCategory (product_precategory, power_category, family_functor, pr_functor) | `theories/Categories/ProductCategory.v` | 207 | adapted [62] |
| UniMath.CategoryTheory.Monads.RelativeMonads (RelMonad, r_lift, R_functor, r_eta_nat_trans, r_lift_r_bind, r_bind_r_lift) | `theories/Categories/RelativeMonad.v` | 1178 | adapted [63] |
| UniMath.CategoryTheory.Monads.RelativeMonads (Kleisli_precat; the functors of rKleisli_functors_are_relative_adjoints) | `theories/Categories/RelativeKleisli.v` | 1178 | adapted [64] |
| UniMath.CategoryTheory.SkewMonoidal.SkewMonoidalCategories | `theories/Categories/SkewMonoidal.v` | 147 | adapted [65] |
| UniMath.CategoryTheory.SkewMonoidal.CategoriesOfMonoids | `theories/Categories/SkewMonoid.v` | 161 | adapted [66] |
| UniMath.CategoryTheory.Monads.RelativeMonads (RelMonadMor, is_nat_trans_RelMonadMor, RelMonad_identity, RelMonad_composition, the precategory) | `theories/Categories/RelativeMonadMor.v` | 1178 | adapted [67] |
| UniMath.CategoryTheory.Monads.RelativeModules | `theories/Categories/RelativeModule.v` | 370 | adapted [68] |
| UniMath.CategoryTheory.DisplayedCats.StreetFibration (is_cartesian_sfib, cartesian_factorization_sfib, z_iso_is_cartesian_sfib, comp_is_cartesian_sfib, lift_unique_sfib) | `theories/Categories/CartesianMorphism.v` | 840 | reproved [69] |
| UniMath.CategoryTheory.DisplayedCats.Fibrations (cartesian_lift, cleaving, is_fibration), StreetFibration (street_fib, fibration_is_street_fib) | `theories/Categories/Fibration.v` | 3053 | reproved [70] |
| UniMath.CategoryTheory.DisplayedCats.Codomain (cartesian_iff_isPullback, cod_disp_cleaving) | `theories/Categories/CodomainFibration.v` | 561 | reproved [71] |
| UniMath.CategoryTheory.DisplayedCats.Fibrations (is_discrete_fibration, fibration_from_discrete_fibration, disc_fib_from_preshv) | `theories/Categories/ElementsFibration.v` | 3053 | reproved [72] |
| UniMath.CategoryTheory.DisplayedCats.ComprehensionC (comprehension_cat_structure, comprehension) | `theories/TypeTheory/ComprehensionCat.v` | 239 | reproved [73] |
| UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (sections 1-3) | `theories/OrderTheory/AbstractBasis.v` | 745 | adapted [74] |
| UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (section 4) | `theories/OrderTheory/IdealCompletion.v` | 745 | adapted [75] |
| UniMath.OrderTheory.DCPOs.Examples.IdealCompletion (sections 5, 6) | `theories/OrderTheory/IdealCompletionAlgebraic.v` | 745 | adapted (the compact basis laws as the fields of the record `compact_basis`; Hausdorff separation through `is_hausdorff_separated_iff_basis`) |
| UniMath.CategoryTheory.Subobjects (sections 1, 2) | `theories/Logic/Subobject.v` | 391 | adapted [76] |
| UniMath.CategoryTheory.Subobjects (`PullbackSubobject`, section 3) | `theories/Logic/SubobjectPullback.v` | 391 | adapted [76] (the functor laws re-proved as equivalences in the preorder, through `sub_le_pull_iff`) |
| UniMath.CategoryTheory.Limits.Coequalizers (isCoequalizer, CoequalizerOut, CoequalizerCommutes, CoequalizerOutsEq) | `theories/Categories/Coequalizer.v` | 605 | reproved [77] |
| UniMath.CategoryTheory.RegularAndExact.RegularEpi (sections 1, 3, 5), RegularEpiFacts (section 3) | `theories/Logic/RegularEpi.v` | 1340 | adapted [77] |
| UniMath.CategoryTheory.RegularAndExact.RegularCategory (section 3) | `theories/Logic/KernelPair.v` | 520 | adapted [78] |
| UniMath.CategoryTheory.RegularAndExact.RegularCategory (sections 1, 4) | `theories/Logic/KernelPairImage.v` | 520 | adapted [78] |
| UniMath.CategoryTheory.SubobjectClassifier.SubobjectClassifier (Definition, Accessors, the natural isomorphism) | `theories/Logic/SubobjectClassifier.v` | 469 | adapted [79] |
| UniMath.CategoryTheory.Categories.HSET.Structures (section "Subobject classifier") | `theories/Logic/HSetClassifier.v` | 214 | adapted [79] |
| UniMath.CategoryTheory.PowerObject (Definition, Accessors, transpose, functor, the natural isomorphisms) | `theories/Logic/PowerObject.v` | 370 | adapted [80] |
| UniMath.CategoryTheory.ElementaryTopos (lines 1-100: `Topos_Structure`, `make_Topos_Structure`, accessors) | `theories/Logic/ElementaryTopos.v` | 557 | adapted [80] |
| UniMath.CategoryTheory.ElementaryTopos (lines 100-251: `KroneckerDelta`, `SingletonArrow`, `SingletonArrow_isMonic`, `SingletonPred`) | `theories/Logic/SingletonMap.v` | 557 | adapted [81] |
| UniMath.CategoryTheory.ElementaryTopos (lines 252-557: `v`, `u`, `name_true`, `G0`, `ev`, `h`, `g`, `universality`, `Exponentials_from_Topos`) | `theories/Logic/ToposExponential.v` | 557 | adapted [82] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERs (sections 1, 2, 4 and `eq_per`: `per_axioms`, `per_sym`, `per_trans`, `partial_setoid`, `partial_setoid_refl_l`, `partial_setoid_refl_r`, `eq_per`, `prod_per`, `prod_partial_setoid`) | `theories/Logic/PartialSetoid.v` | 784 | adapted [83] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMorphisms (sections 1 to 3: the five laws, `partial_setoid_morphism_laws`, `partial_setoid_morphism` and its accessors) | `theories/Logic/PartialSetoidMorphism.v` | 647 | adapted [84] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERCategory (sections 1 and 2: `id_partial_setoid_morphism_form`, `id_partial_setoid_morphism_laws`, `id_partial_setoid_morphism`, `partial_setoid_comp_morphism_form`, `partial_setoid_comp_morphism_laws`, `partial_setoid_comp_morphism`) | `theories/Logic/PartialSetoidCompose.v` | 581 | adapted [85] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERCategory (section 3: `precategory_ob_mor_of_partial_setoids`, `precategory_data_of_partial_setoids`, `precategory_of_partial_setoids_laws`) | `theories/Logic/PartialSetoidCategory.v` | 581 | adapted [86] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERTerminal (sections 1 to 3: `partial_setoid_morphism_to_terminal_form`, `partial_setoid_morphism_to_terminal_laws`, `partial_setoid_morphism_to_terminal`, `parital_setoid_morphism_to_terminal_eq`, `terminal_partial_setoid`) | `theories/Logic/PartialSetoidTerminal.v` | 189 | adapted [87] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERBinProducts (sections 1 to 5: `partial_setoid_pr1_form`, `partial_setoid_pr1_laws`, `partial_setoid_pr1`, `partial_setoid_pr2_form`, `partial_setoid_pr2_laws`, `partial_setoid_pr2`, `pair_partial_setoid_morphism_form`, `pair_partial_setoid_morphism_laws`, `pair_partial_setoid_morphism`, `pair_partial_setoid_morphism_pr1`, `pair_partial_setoid_morphism_pr2`, `pair_partial_setoid_morphism_unique`, `binproducts_partial_setoid`) | `theories/Logic/PartialSetoidProduct.v` | 1077 | adapted [88] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PEREqualizers (sections 1 to 5: `equalizer_per_form`, `equalizer_per_axioms`, `equalizer_per`, `equalizer_partial_setoid`, `eq_in_equalizer_partial_setoid`, `from_eq_in_equalizer_partial_setoid`, `equalizer_partial_setoid_morphism_form`, `equalizer_partial_setoid_morphism_laws`, `equalizer_partial_setoid_morphism`, `equalizer_partial_setoid_morphism_eq`, `morphism_to_equalizer_partial_setoid_form`, `morphism_to_equalizer_partial_setoid_laws`, `morphism_to_equalizer_partial_setoid`, `morphism_to_equalizer_partial_setoid_eq`, `morphism_to_equalizer_partial_setoid_unique`, `equalizers_partial_setoid`) | `theories/Logic/PartialSetoidEqualizer.v` | 840 | adapted [89] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERConstantObjects (all: `term_partial_setoid_morphism_form`, `term_partial_setoid_morphism_laws`, `term_partial_setoid_morphism`, `functor_to_partial_setoids_data`, `functor_to_partial_setoids_laws`, `functor_to_partial_setoids`), with PERTerminal section 4 (`preserves_terminal_functor_to_partial_setoids`) and PERBinProducts section 6 (the preservation of binary products) | `theories/Logic/PartialSetoidConstant.v` | 222 | adapted [90] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms (sections 1 and 2: `formula_to_per_form`, `formula_to_per_axioms`, `formula_to_partial_setoid`, `eq_in_formula_to_partial_setoid`, `formula_to_partial_setoid_incl_laws`, `formula_to_partial_setoid_incl`, `isMonic_formula_to_partial_setoid_incl`, `proof_to_partial_setoid_morphism_form`, `proof_to_partial_setoid_morphism_laws`, `proof_to_partial_setoid_morphism`, `proof_to_partial_setoid_morphism_eq`) | `theories/Logic/PartialSetoidFormula.v` | 1484 | adapted [91] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms (sections 3, 4 and 6 and the section `MonicLemma` of 5: `partial_setoids_disp_functor_data`, `partial_setoids_disp_functor_ff`, `point_partial_setoid_morphism_laws`, `point_partial_setoid_morphism`, `partial_setoid_mono_eq_lem`, `partial_setoid_mono_eq`) | `theories/Logic/PartialSetoidPoint.v` | 1484 | adapted [92] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERMonomorphisms (section 5: `partial_setoids_disp_functor_eso_form`, `partial_setoids_disp_functor_eso_mor_form`, `partial_setoids_disp_functor_eso_mor_laws`, `partial_setoids_disp_functor_eso_mor`, `partial_setoids_disp_functor_eso_mor_comm`, `partial_setoids_disp_functor_eso_inv_form`, `partial_setoids_disp_functor_eso_inv_laws`, `partial_setoids_disp_functor_eso_inv`, `partial_setoids_disp_functor_eso_inv_comm`, `partial_setoids_disp_functor_ess_split_surj`) | `theories/Logic/PartialSetoidMonoFormula.v` | 1484 | adapted [93] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier (sections 1 to 3: `omega_per_form`, `omega_per_axioms`, `omega_per`, `omega_partial_setoid`, `eq_in_omega_partial_setoid`, `from_eq_in_omega_partial_setoid`, `from_eq_in_omega_partial_setoid_left`, `from_eq_in_omega_partial_setoid_right`, `omega_partial_setoid_true_form`, `omega_partial_setoid_true_laws`, `omega_partial_setoid_true`) | `theories/Logic/PartialSetoidOmega.v` | 1420 | adapted [94] |
| UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.PERSubobjectClassifier (section 4.1: `subobject_classifier_partial_setoid_map_form`, `subobject_classifier_partial_setoid_map_laws`, `subobject_classifier_partial_setoid_map`, `subobject_classifier_partial_setoid_comm`) | `theories/Logic/PartialSetoidCharacteristic.v` | 1420 | adapted [95] |

Notes:

1. (restated: pregraphs and morphisms as records with named projections, set-ness as the class `IsGraph` over an explicit edge family; the unit and associativity laws are `idpath` by eta, where upstream uses function extensionality; examples on `Bool`)
2. (restated: the distance and the step are explicit arguments of the property class `IsMetricTree`, the step's existence field split into an operation and two laws, the record `MetricTree` bundles them; the class a proposition under Funext; the one-point tree as example)
3. (over `Numbers/Nat`'s `nat_distance` instead of `MoreFoundations.Nat`'s `nat_dist`; the triangle inequality through `n ≤ m + d n m`, the step by the kernel's `leq_dichotomy`; in `Numbers/` because `Combinatorics/` may not import it)
4. (restated: the structure as the record `KFinStruct` with named projections, surjections as the kernel's `IsSurjection` with composition, sums, products and sigmas proved here; the counting equivalences from `FinArith.v`; from the kernel's `Finite`; Unit, Bool and Fin examples)
5. (the complement of a point cut out by a Boolean so that its paths are decidable without Funext; the search over `Fin n` by `decidable_sigma_fin`; the result is the kernel's `Finite`, whose cardinality computes)
6. (restated: subtypes as the subsets `X -> HProp` of `Hierarchy/Subsets` with its `subset_carrier`; unions are `sup` and `⊔` of `Hierarchy/Subsets` since 2026-10-18; finite choice is the kernel's `finite_choice` since 2026-10-22, where it was proved here before; the bundled subtype as the record `KFiniteSubtype`)
7. (the operation class `Open` and the property class `IsTopology` over the pointwise operations of `Hierarchy/Subsets`; unions over type-indexed families instead of a predicate on subsets, so no resizing, and upstream's `neighborhood_isOpen` replaced by `open_of_cover`; continuity by preimages, not by filters; the discrete and indiscrete topologies added; `IsTopology` a proposition under Funext)
8. (prefilters and filters as the property classes `IsPreFilter`, `IsFilter` over an explicit predicate on subsets; the binary meet a field and finite meets over `Fin n` derived, where upstream takes sequences; the order is `subset` of `Hierarchy/Subsets` reversed and the image is `preimage (preimage f)`; `filter_const` concludes the proposition, not its double negation)
9. (`filtertop` as the principal filter of `⊤`; the intersection binary, as the meet of `Hierarchy/Subsets`, since a family indexed by filters is one universe up; principal and point filters added)
10. (the neighbourhood filter over `Topology/Space`'s `neighborhood`; continuity at a point from continuity by preimages, the converse needing resizing; the characterisation by opens, sequences along `eventually` and the uniqueness of limits in Hausdorff spaces original, Bourbaki, *General Topology*, I.7 and I.8)
11. (continuous maps as the record `ContinuousMap` over `Topology/Space`'s `IsContinuous`, equal when their functions are under Funext; homeomorphisms as a record of continuous maps both ways, original, Munkres, *Topology*, section 18)
12. (no displayed categories: the precategory of the record `SetSpace`, topological spaces on sets, built directly onto Categories/Category's classes, with the faithful forgetful functor to `hset_precategory` stated on its own; isomorphisms are homeomorphisms, original)
13. (the type of lubs is a record, not a sigma type; the DCPO record carries `Hierarchy/Orders`'s `IsPartialOrder`, its laws one field)
14. (`IsCompleteLattice` over `Meet`, `Join` and the operation class `Sup`, refining `IsLattice`; `inf` derived as the supremum of the lower bounds; `HProp` the example under Univalence)
15. (partial: `IsMeetSemiLattice`, `IsJoinSemiLattice`, `IsLattice` classes in the shape of Coq-HoTT abstract_algebra; idempotence from absorption kept as a constructor; duality as a named instance)
16. (`IsBooleanAlgebra` class, a proposition carrying the choice of complement; `compl` derived; double complement added; the aborted Heyting lemma is proved in Heyting.v)
17. (cofinality lemma replaces pointwise lub rewriting; monotone maps are a record carrying the sub-DCPO structure through [equiv_dcpo])
18. (restated: the basis data carries a small copy of way-below, after de Jong, because upstream's statement needs unchecked universes)
19. (way-below characterisation without bases via constant directed sets; continuity structure from the product of approximating families)
20. (partial: operation classes `Hom`, `CatId`, `CatComp`, the property class `IsPreCategory` with hom-sets a field, the record `PreCategory`; the opposite, preorders, sets and the unit as examples)
21. (partial: a record, `issig_nattrans` to the sigma type, `path_nattrans` under Funext, identity, vertical composition, whiskering)
22. (partial: posets univalent by `isequiv_iff_hprop`; sets univalent under Univalence through the kernel's `equiv_path_trunctype` and isomorphisms as equivalences)
23. (partial: presheaves as functors from the opposite into `hset_precategory`; the lemma as an equivalence by `equiv_adjointify`; full faithfulness from it)
24. (partial: universal properties as the kernel's `Contr` on hom-types; uniqueness up to isomorphism; the unit and empty sets)
25. (partial: universal properties as `Contr` of the factorisations; pairing, uniqueness, products unique up to isomorphism; sets through the kernel's `isequiv_prod_coind` and `isequiv_sum_ind`)
26. (partial: the hom action an `IsEquiv`; the inverse's laws by rewriting through `fmor`, not injectivity; reflection as an `Iso`)
27. (partial: a record `AdjEquivalence` of a right adjoint with unit and counit isomorphisms; the two inverse laws by the triangle identity and naturality)
28. (partial: preimages a proposition by `path_sigma` along `isotoid` and a transport lemma; the inverse functor, unit and counit as records)
29. (partial: a record `Catiso`; an isomorphism an adjoint equivalence through `rad`; the equivalence on objects of an adjoint equivalence by `isotoid` of unit and counit, not univalence of functor categories)
30. (contractibility of the total space of isomorphisms as a nested sigma type, then the kernel's `equiv_path_from_contr`; UniMath's chain of path equivalences not followed)
31. (partial: instances on the sigma type of objects; univalence by contracting the total space of isomorphisms, not UniMath's chain of equivalences)
32. (partial: directly on the operation classes, not as a displayed category's total category; the arrow category as an example)
33. (partial: a record with the laws as fields, not a displayed category; the monad of an adjunction and the identity monad)
34. (partial: the exponential by its universal property, the adjunction with the product functor built from it and back; preservation, transport along equivalences and exponents not ported)
35. (partial: function sets as exponentials; natural numbers object, kernel pairs, epis and the topos structure not ported)
36. (partial: the terminal object and binary products directly, not from pointwise limits; general limits and colimits, exponentials, sieves and the subobject classifier not ported)
37. (partial: instances on the sigma type of objects, not a displayed category; pointed sets, univalence and opfibration structure not ported)
38. (partial: universality as initiality in the category of elements and uniqueness of representations through it; the represented-functor categories and the limit and adjoint representations not ported)
39. (partial: the universal property as `Contr`; the equivalence of the two data and transport along isomorphisms not ported)
40. (partial: Kan extensions as reflections along precomposition; the pointwise formula for set-valued functors as a set quotient, not from colimits in a general target)
41. (partial: right Kan extensions as coreflections along precomposition; the pointwise formula for set-valued functors as compatible families, not from limits in a general target)
42. (partial: one record in place of the displayed sigma types; the opposite structure and the derived laws of sections 2 to 6 left to node (c); since 2026-10-21 (known defect S7-7) the record is `SkewMonoidal`'s data with inverses, triangle and pentagon, the old field names kept as definitions and lemmas)
43. (partial: the laws by splitting into projections; the properties and closed structure of sections 2 and 3 not ported)
44. (partial: records in place of sigma types; strict and symmetric functors, whiskering of monoidal transformations and the bundled versions not ported)
45. (partial: by cancelling isomorphisms; the second triangle directly, not through the swapped structure; the opposite structure and the bundled accessors not ported; every monoidal structure skew-monoidal, `monoidal_skew`, added, moved here from `SkewMonoidal` on 2026-10-21)
46. (a class over an explicit action map on a set, not a record of a set with a structure; the action on left cosets after Coq-HoTT `Algebra.Groups.QuotientGroup`)
47. (lists of the kernel's `Spaces.List` with `IsMonoidHom` over explicit operations; abelian free monoids and groups and presented monoids left out)
48. (a zero object as initial and terminal over Terminal's predicates; the record named `ZeroObject`, apart from Hierarchy's `Zero`)
49. (the universal property as `Contr` of the factorisations; equalizer correspondence and transport lemmas left out; the kernel of the identity added)
50. (a class over explicit hom-set operation families with Hierarchy's `IsAbGroup`; the quotient of a preadditive category left out)
51. (an additive precategory with chosen kernels and cokernels, not UniMath's zero object with products and coproducts; pullbacks, equalizers and the image factorisation left out)
52. (pullbacks as kernels of a difference out of the direct sum, not from equalizers; covers in place of pseudo-elements up to equivalence)
53. (exactness as an epi factorisation through the kernel rather than the image a kernel; one direction of `PEq_isExact` as covers)
54. (one general quotient through Coq-HoTT's set quotient, the canonical one as an instance; univalence for the order)
55. (over section 9's `matrix` and section 11's `matrix_inverse`; the operations entrywise by the kernel's `dec_paths` on `Fin m`, the elementary matrices as the operations on the identity rather than from basis vectors; scaling over `IsDecField`)
56. (the order on `Fin` through the kernel's `fin_to_nat`; the invariant `IsPivoted` and its extension lemmas original)
57. (by induction on columns peeling the last one, each step interchanging and clearing a column by one matrix, the multiplier computed; upstream clears column by column with partial echelon predicates)
58. (back substitution by recursion on the size peeling the last row and column; the inverse two-sided at once through `matrix_inverse_of_equiv`)
59. (full pivots give an upper triangular matrix by comparing pivot columns with row indices from both ends; the decision computes, checked over the two-element field; one-sided inverses are two-sided)

Upstream line counts are `wc -l` of the module at the pinned commit;
the hProp row counts the Bounded module it completes, and a row naming
sections counts the whole module. The 2026-10-16
batch (BoundedSearch, WayBelow, Bounded, Complement, Distributive,
Boolean) ported without any stuck proof; Complement and WayBelow were
mechanical, the rest needed small helper lemmas or a record in place
of an upstream sigma type. The second 2026-10-16 batch (ScottContinuous
split in two, Unit, Propositions, SubDCPO, Fixpoints, LeastFixpoint,
Heyting) also had no stuck proof; it added `nat_directed_set` to
DirectedSets.v and the set-ness lemma, the `⊑` notation, and lub
accessors to DCPOs.v, which WayBelow.v now uses. The third 2026-10-16
batch (Discrete, Equalizers, BinaryProducts, Products, Fubini,
CoordinateContinuity, ScottTopology split in two) had no stuck proof;
it added the product order and `prod_directed_set` to DirectedSets.v
and the lub-is-a-proposition and cofinality lemmas to DCPOs.v. The
fourth 2026-10-16 batch (Exponentials, IntrinsicApartness, LeastFixpoint
section 3, Maybe, DecSet) had no stuck proof and no helper changes. The
fifth 2026-10-16 batch (Continuous split in two, Basis split in two,
Algebraic, CompactBasis, BinaryProducts section 8, and the basis or
continuity sections of ScottTopology, IntrinsicApartness, Unit, Discrete)
had no stuck proof and no helper changes; its universe handling follows
de Jong's thesis rather than upstream's unchecked universes. The sixth
2026-10-16 batch (Sharp, Maximal split in two, BinaryProducts sections 9
and 10, PosetSum, BinarySums split in two, Sums, Pataraia) had no stuck
proof and no helper changes; the two sum modules were reproved around
propositions ([is_inl], the common index) in place of upstream's
rewriting, which roughly halved their length. The seventh 2026-10-16
batch (the Posets directory: Basics, MonotoneFunctions and
PointedPosets each split in two, LiftPoset, QuotientPoset split in two)
had no stuck proof and no helper changes; Subposets was left out
because its one theorem is aborted upstream.
On 2026-10-16 the sigma types that the OrderTheory files exposed as
interfaces (directed sets, lubs, downward closed subtypes, the
monotone-map DCPO's carrier, progressive maps) were replaced by records
with named projections, per the hierarchy standard. The subtype carriers `carrier P`,
`{x : X & is_strongly_maximal x}`, `complement x`,
`way_below_principal x` and the sigma carrier of the sum DCPO remain
sigma types, which the standard allows for a subobject formed once.
On 2026-10-17 the seven lattice files were refounded as `IsX` classes
over the `Hierarchy` operation classes and moved to `theories/Hierarchy/`
(concept-map defect 1), Lattice and Heyting each split in two; the Bool
instances live in the file of each class.
60. (records with named projections for algebras, morphisms a sigma with the commuting square; the precategory directly rather than through displayed categories; univalence of the algebra category not ported; the natural numbers the initial algebra of `1 + X` in sets with the fold by recursion, upstream's section Nats being over a category with coproducts; Lambek's inverse computes the predecessor)
61. (the structure map is the colimit arrow out of `F L` itself, and the algebra law and uniqueness are proved on the legs `F ιₙ` without its inverse; upstream builds the inverse from a second colimit cocone and an isomorphism of colimits; that the map is an isomorphism follows by Lambek's lemma)
62. (the operation classes of `Category` in place of `precategory_data`, the laws componentwise by `path_forall`; the delta and tuple functors and `functor_into_product_weq` not ported; 2026-10-21)
63. (a record with the three laws as fields; the restriction of a monad along a functor added from Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, Proposition 2.3 (1), page 5; morphisms of relative monads in `RelativeMonadMor` since 2026-10-21; univalence not ported; 2026-10-21)
64. (objects wrapped in a record as in `Categories/Kleisli`; the relative adjunction between the two functors not ported; 2026-10-21)
65. (a record of the data, `SkewMonoidalData`, as `skewmonoidal_data`, and one of the laws over it, as `skewmonoidal_category`; `Categories/Monoidal` shares the data since 2026-10-21 (known defect S7-7); the tensor whiskered rather than a functor out of the product precategory; every monoidal structure skew-monoidal, by `MonoidalCoherence`, added; `I_mult_laws` not ported; 2026-10-21)
66. (skew-monoids a record, their morphisms a sigma with the two laws as in `Categories/FunctorAlgebra`; 2026-10-21)
67. (morphisms a sigma with the two laws, as in `Categories/FunctorAlgebra`; 2026-10-21)
68. (a record with the laws as fields, the codomain any precategory as in Ahrens, arXiv 1107.5252v3, Definition 9, page 8, where UniMath takes the monad's codomain; 2026-10-21)
69. (restated: cartesian for a functor rather than a displayed category, in UniMath's Street form; every proof through one lemma building a cartesian morphism from existence and uniqueness of factorisations; the cancellation lemma, and that a cartesian morphism over an isomorphism is one (from `Fibrations`), added; 2026-10-21)
70. (restated: the lift's object over its base by a path, the strict form, where UniMath's displayed lift lies over the base by definition; the Street lift a sigma with an isomorphism of the base; the identity functor's cleaving added; 2026-10-21)
71. (restated: the codomain functor the second projection of `Categories/Comma`'s arrow category rather than a displayed category; the cleaving takes chosen pullbacks as a function; both directions from the universal properties; 2026-10-21)
72. (restated: the opposite of `Categories/Elements` over a presheaf and its projection, rather than a displayed category; every morphism cartesian, by one factorisation; 2026-10-21)
73. (restated: over a functor rather than a displayed category, the functor into the arrow category unpacked into extension, projection and maps so that it lies over the fibration by definition, and its cartesian squares asked to be pullbacks; fullness and the codomain example, after Jacobs (1999), Definition 10.4.2, p. 613, checked against the book (S17-3), added; 2026-10-21)
74. (restated: the basis laws as the property class `IsAbstractBasis` over an explicit carrier and relation, an ideal as the record `IsBasisIdeal`; the preorder basis a named definition, not an instance)
75. (no propositional resizing: an ideal is a predicate `B -> HProp`, one universe above `B`, and the completion the sub-DCPO of `subtype_pdcpo B`, as in de Jong's thesis, section 4.10; the basis carries the small relation `ideal_basis_wb`, equivalent to way-below by upstream's characterisation `way_below_ideal_iff`)
76. (no quotient: subobjects are the monics into `c` with the factorisation order, a preorder whose equivalent elements have isomorphic domains (`sub_equiv_iso`), not UniMath's set quotient `SubObj`, which needs set quotients and Funext for the functor; the order is the factorisation itself, a proposition because the target is monic, not its truncation; chosen pullbacks the record `PullbackOf`; meets by pullback, preservation of the top and meets, and inverse images in sets original, following Jacobs, *Categorical Logic and Type Theory* (1999), section 1.3 (p. 43), p. 184 and Examples 1.8.3 (iii) (p. 81), read as rendered pages; 2026-10-30)
77. (Read at `5ed6c6b` on 2026-10-30.) the universal property is the kernel's `Contr`, dual to `Categories/Equalizer`, and the coequalizing equation is a field of `IsCoequalizer` rather than a separate argument; a regular epi merely coequalizes a pair, as upstream. The strong-epi property is given only as the unique diagonal of a square against a monic (`regular_epi_lift`, the centre of the proposition `SquareLift` once the epi is known), not as `is_strong_epi`. Original here: a surjection of sets coequalizes its kernel pair through `merely_rec_hset`, a regular epi of sets is surjective, and the pullback of one is one.
78. (Read at `5ed6c6b` on 2026-10-30.) stability of regular epis is assumed for the chosen pullbacks only (`RegularEpiPullbackStable`), not for every pullback square; the square upstream's proof of `isEpi_kernel_pair_map` builds is not a chosen one, so `pullback_square_epi`, original, shows a leg of any pullback square of a regular epi epi, by factoring the chosen pullback through it. Upstream's pullbacks project first to the cospan's first morphism and its stability gives the second projection; here the chosen pullbacks along a regular epi are taken with the regular epi second, so the stable leg is `pb_pr1`. Coequalizers are chosen for the chosen kernel pairs only (`KernelPairCoequalizers`, over the record `CoequalizerOf`), and the factorisation is the record `RegEpiMonoFactorisation` of `Logic/RegularImage`, so a regular category is reached through `regular_of_factorisations` rather than defined as upstream's `is_regular_category`. Original here: `iscoequalizer_compare`, and the coequalizer of a kernel pair in sets, the corestriction to the points merely hit, through `iscoequalizer_hset_surj` and a comparison of the two kernel pairs.
79. (Read at `5ed6c6b` on 2026-10-30.) subobjects are the preorder of monics of `Logic/Subobject`, not its quotient, so upstream's natural isomorphism between the subobject functor and `hom(-, Ω)` becomes two maps inverse up to the preorder's equivalence (`sc_char_sub`, `sc_sub_char`) and the naturality of characteristic maps (`sc_char_pull`); every proof goes through `ispullback_true`, which is original, and the balance of a category with a classifier is not ported. Over sets, upstream's `hProp_set` becomes the propositions of a lower universe, with `PropResizing` and `Univalence` as section hypotheses.
80. (Read at `5ed6c6b` on 2026-10-30.) upstream puts `P b` on the right of the product, `b × P b`; here it is on the left, as the exponent of `Categories/Exponential`, so a power object is an exponential into `Ω` (`ClassifierPowers`) and `PowerObject_from_exponentials` is the identity (`exponential_powers`). The natural isomorphisms of hom-sets become inverse maps with their naturality (`cp_name`, `cp_unname`, `cp_name_natural`); the relational form (`cp_rel_classify`, `cp_rel_unique`) is original. `Topos` names its products as a field, and `make_topos` takes them from pullbacks as upstream does; the topos of sets (`hset_topos`) is original, upstream builds no instance. The singleton map and `Exponentials_from_Topos` (upstream lines 100-557) are Elementary toposes (b2).
81. (Read at `5ed6c6b` on 2026-10-31.) only the products, the classifier and the power objects are assumed, not a topos; upstream's `auxpb` and the pasted pullbacks of its monicity proof are replaced by factoring `⟨x, y⟩` through the diagonal (`kronecker_delta_eq`), so no pullback is used. `kronecker_delta_iff`, `cp_lam_inj` and `cp_singleton_mem` are added.
82. (Read at `5ed6c6b` on 2026-10-31.) the terminal object, products, classifier, power objects and pullbacks are assumed rather than a topos, and the exponential is given by `IsExponential`'s contractible lift rather than as a coreflection; relations are subobjects of `a × c`, with the exponent on the right as in `Categories/Exponential`. Upstream's uniqueness proof transposes across the power-object natural isomorphisms; here it is `rel_slice_inj` (a relation is determined by its slices), and `ev` is the factor of `sc_char_factor` rather than a `PullbackArrow`. `rel_slice_natural`, `single_valued_natural`, `bang_name_true` and `topos_cartesian_closed` are added.
83. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine` on a base with a terminal object and pullbacks, not UniMath's displayed `first_order_hyperdoctrine`; the axioms are stated and proved by reindexing along pairings of projections (`per_at`, `per_at_rx`), not in a de Bruijn internal language, so upstream's `eq_per_axioms` proof and its readability devices have no counterpart. Equality is `hd_eqm` of `Logic/HyperdoctrineSoundness`. Upstream's `partial_setoid_path_to_eq` and `partial_setoid_subst` are not ported.
84. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for note 83; each law is an inequality between relations read at pairings of projections (`per_at`, generalized here to relations from `X` to `Y`), and the accessors move it to another context by reindexing (`per_at_along`) instead of eliminating quantifiers and implications in the internal language. Totality at a context uses Beck-Chevalley for `∃`. Morphisms are not quotiented: fibres are preorders, so upstream's `isaset_partial_setoid_morphism` and `eq_partial_setoid_morphism` have no counterpart here and wait for the category of (g2b2). `psm_le_ge`, an inclusion of functional relations being an equivalence, is original. Upstream's `from_eq_partial_setoid_morphism_f` and `_b` are not ported.
85. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 and 84; the laws of the identity and the composite are proved at every context and assembled by `ispsm_of_at`, which is original, with `∃` eliminated by `hd_ex_adj` and Frobenius and introduced at a term by `ex_intro`, also original, instead of in the internal language. `ps_comp_at`, reading the composite at a context by Beck-Chevalley, is original. Section 3, the category, is note 86.
86. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 85. UniMath's fibres are posets, so its hom-sets are the morphisms themselves, equal when their formulas entail each other, and each law is proved in both directions in the internal language. Here the fibres are preorders, so the homs are the set quotient of the morphisms by inclusion of graphs (`Colimits.Quotient`), and one inclusion of each law (`ps_comp_assoc`, `ps_comp_id_l`, `ps_comp_id_r`) is a generating path. The introduction and elimination rules of the composite (`ps_comp_intro`, `ps_comp_elim`), monotonicity (`ps_comp_mono`) and the two-argument recursor `quotient_rec2` are original.
87. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 86, with the terminal object of the base for UniMath's unit type. The laws are proved at every context through `ispsm_of_at`; the uniqueness, an equality of formulas in UniMath, is the one inclusion `ps_to_terminal_le`, a generating path of the quotient of morphisms in `Logic/PartialSetoidCategory`. `ps_to_terminal_at` and `eq_terminal` are original. Section 4, preservation by the constant object functor (`PERConstantObjects`), is not ported; the map has no row for that functor yet.
88. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 87, with the projections as UniMath defines them, each keeping the other component defined (the header of the source explains why Pitts's Lemma 3.2 form is not strict). The laws are proved at every context through `ispsm_of_at`; each equation of morphisms, an equality of formulas in UniMath, is one inclusion (`ps_pair_pr1`, `ps_pair_pr2`), a generating path of the quotient of morphisms in `Logic/PartialSetoidCategory`. UniMath's uniqueness, from `χ ; π₁ = φ` and `χ ; π₂ = ψ`, is replaced by the eta inclusion `ps_pair_eta`, `χ ≤ ⟨χ ; π₁, χ ; π₂⟩`, from which uniqueness follows by rewriting; this keeps every motive of quotient induction a path type, so no Funext is needed. `ex_intro_along`, `ex_intro_at`, `ps_pr1_at`, `ps_pr2_at`, `ps_pair_at`, `ps_pair_mono`, `ps_hom_pair` and its laws are original. Section 6, preservation by the constant object functor (`PERConstantObjects`), is not ported; it waits with section 4 of `PERTerminal` on the backlog line of 2026-10-31.
89. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 88. UniMath's narrowed relation `x ~ x' ∧ ∃y. φ(x, y) ∧ ψ(x, y)` over `(X × X) × Y` is here `(x ~ x') ⊓ δ(x)`, with `δ = ∃y. φ(x, y) ⊓ ψ(x, y)` a predicate on `X` (`ps_agree`) reindexed along the first projection, the same by Beck-Chevalley. The laws are proved at every context through `ispsm_of_at`; each equation of morphisms, an equality of formulas in UniMath, is one inclusion (`ps_eq_incl_eq`, `ps_to_eq_incl`, `ps_to_eq_unique`). UniMath's hypothesis `χ ; φ = χ ; ψ`, an equality of morphisms, is in the quotient category an equation of classes; `ps_class_path_le` reads an inclusion off it merely, through a recursion into `HProp`, so `isequalizer_ps` takes `Univalence` as a section hypothesis, as Coq-HoTT's `related_quotient_paths` does. `ps_below`, `ps_class_path_le`, `ps_agree` and its lemmas, `ps_to_eq_transfer` and `ps_to_eq_agree` are original.
90. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 89. The laws of `ps_term` are proved at every context through `ispsm_of_at`, and each functor law, an equality of formulas in UniMath, is the one inclusion that generates a path of the quotient of morphisms. UniMath proves that binary products are preserved with an explicit inverse of the comparison morphism, in about 250 lines of section 6 of `PERBinProducts`. Here the comparison is `ps_iso_of_le`, the isomorphism between two partial setoids on one object whose relations entail each other, applied to equality on `X × Y` and componentwise equality. The product is carried along it by `isbinproduct_iso`, added to `Categories/BinProduct` and original. The upstream line count is that of `PERConstantObjects` alone.
91. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 90. UniMath works with formulas on constant partial setoids. Here the partial setoid of a formula is the restriction `ps_restrict` of `eq_partial_setoid A` to it, and the restriction, its inclusion, its monomorphism property and restricted morphisms (`ps_restrict_mor`) are proved for any partial setoid and any predicate respecting its relation; these general forms are original. The morphism from an entailment `Δ ≤ s^* φ` is `Δ(x) ⊓ s(x) = y`, without UniMath's conjunct `φ(y)`, which follows from the entailment. The monomorphism property reads an inclusion off an equation of classes, so it takes `Univalence` as `Logic/PartialSetoidEqualizer` does. Each commuting triangle is one inclusion. Sections 3 to 6 (the displayed functor, its full faithfulness and split essential surjectivity) are left to map row (g2e3).
92. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 91. Quince has no displayed functors: UniMath's displayed functor from formulas to monomorphisms is the pair `ps_formula`, `ps_entail_mor` of note 91, and its full faithfulness is stated on hom-sets of `partial_setoid_precategory` as an equivalence `ps_formula_ff` between the truncated entailment `merely (Δ ≤ s^* φ)` and the type `PsFormulaOver` of morphisms over `s`, which is a proposition (`ps_formula_mor_unique`). The truncation is there because the fibres' order is not assumed propositional; the untruncated `ps_formula_entail_of_le` reads the entailment off an inclusion of relations without `Univalence`. The point morphism `ps_point` is UniMath's `point_partial_setoid_morphism` with its laws proved at every context, and `ps_mono_eq` concludes `merely (Δ ≤ x1 ~ x2)`. Section 5 (split essential surjectivity) is left to map row (g2e3b).
93. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 92. UniMath's displayed isomorphism over the identity in the monomorphisms is here an isomorphism `ps_image_iso` of partial setoids with its commuting triangle; its inverse laws, which UniMath has because that displayed category is locally propositional, are proved from the two triangles `ps_image_mor_comm` and `ps_image_inv_comm` and the monomorphism property of `f` and of the inclusion. UniMath proves the single-valuedness of the converse of `f` inline with its point morphisms; here it is `ps_mono_eq` of note 92, whose conclusion is truncated, so the converse and the theorem `ps_formula_ess_split_surj` assume the fibres' order propositional (`hle`), which UniMath's hyperdoctrines have by definition. Each triangle is one inclusion of relations.
94. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for notes 83 to 93. UniMath's `Ω` is the power object of the terminal object of a tripos and `Prf` its generic predicate. Here `Ω` is any object `S` with a predicate `σ`, and `x ~ y` is `σ(x) ⇔ σ(y)` with `hd_iff` of `Logic/Tripos`; only the truth morphism takes a generic predicate (`Logic/GenericPredicate`), and its witness of totality is the code of `⊤` at the context, where UniMath reindexes `tripos_form_to_tm ⊤` from the terminal object. UniMath's accessors are the two inclusions of `omega_at` and `omega_elim_l`, `omega_elim_r`; the laws hold at every context through `ispsm_of_at`. The biimplication laws UniMath proves in its internal language are original here, in `Logic/HyperdoctrineIff`. Sections 4 and 5 (the characteristic map, its pullback square, its uniqueness and the classifier) are left to map rows (g2f2) and (g2f3); note 95 covers section 4.1.
95. (Read at `5ed6c6b` on 2026-10-31.) over the indexed first-order hyperdoctrines of `Logic/Hyperdoctrine`, as for note 94. UniMath assumes the morphism monic from the start of section 4; neither the characteristic map nor its square uses that, so here it is any morphism `m`. The image `∃x. m(x, y)` is named `ps_im`, with `ps_im_intro`, `ps_im_elim`, `ps_im_transport` and `ps_im_congr`, which UniMath does inline in each law. The witness of totality is the code of the image under the generic predicate, where UniMath writes `tripos_form_to_tm`. UniMath proves the square as an equality of morphisms; here it is the inclusion `ps_char_comm_at` at every context, which `ps_class_path` makes an equality of classes. Section 4.2 (the pullback square) is left to map row (g2f2b), and sections 4.3 and 5 to (g2f3).
