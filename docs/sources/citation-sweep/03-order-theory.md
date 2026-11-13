# Citation sweep, section 3: Order theory and domains

The sweep's verdicts for the files of section 3 of the concept map
([../../concept-map/03-order-theory.md](../../concept-map/03-order-theory.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

Batch 124 (2026-11-12) swept the other 74 files under
`theories/OrderTheory/` and `Hierarchy/CompleteLattice`, which this
section's map names: 71 here, and `PreorderLattice` and
`PreorderHeyting` in section 19, `Cardinal` and `Injection` in section
32, whose map rows name them. Most cite upstream modules and
declarations, read at the ledger's pins: UniMath at `5ed6c6b7`, Coq-HoTT
at `fd312335` and Mathlib at `56a00585`. The numbered results cited were
read in the works, pages rendered: the HoTT Book's first edition,
sections 10.2 and 10.3; de Jong's thesis, arXiv 2301.12405v8, sections
4.7 and 4.10; Forster, Kirst and Wehr, arXiv 2006.04399v2, section 4.
Barendregt's The Lambda Calculus, credited in `LeastFixpointMap` for
upstream's construction, was not read. Section 3's files are all swept.
Batch 191 (2026-11-13) swept `WTypeWellFounded` and `WellFoundedMinimal`, which landed
after it.

## Candidates

De Jong, arXiv 2301.12405v8, section 4.7 (batch 124):

- Proposition 4.7.5, p. 94: a DCPO with a small basis is locally small and its way-below relation is small-valued; section 3, bases. Sort: row (Scott topology, way-below, bases (b)) added.
- Lemma 4.7.9, p. 95: a directed cofinal subfamily of the basis below `x` suffices for a basis; section 3, bases. Sort: in row (Scott topology, way-below, bases (b)).
- Theorem 4.7.10, p. 95: small bases transfer along Scott-continuous retracts; section 3, bases. Sort: in row (Scott topology, way-below, bases (b)).
- Proposition 4.7.11, p. 96: the exponential from a DCPO with a small basis into a locally small DCPO is locally small; section 3, bases and exponentials. Sort: in row (Scott topology, way-below, bases (b)).

De Jong, arXiv 2301.12405v8, section 4.10 (batch 124):

- Theorem 4.10.16, p. 102: a monotone map from the basis into a dcpo extends to a Scott-continuous map on ideals, sending `↓b` to `f b` when the basis is reflexive; section 3, the ideal completion. Sort: row (The ideal completion (b)) added.
- Proposition 4.10.22 (with Definition 4.10.17, Lemma 4.10.20, Proposition 4.10.21), pp. 103-104: the ideal completion of the dyadics is continuous with no compact elements, so not algebraic; section 3, the ideal completion. Sort: row (The ideal completion (c)) added.
- Lemma 4.10.10 (iii), p. 100: `I ≪ J` iff some `a ≺ b` have `I ⊆ ↓a ⊆ ↓b ⊆ J`; section 3, the ideal completion. Sort: present, `OrderTheory/IdealCompletion`'s `way_below_ideal_iff`, as `I ⊆ ↓c` for some `c ∈ J`; the chain `a ≺ b` follows by roundedness.
- Lemma 4.10.13, p. 101: for a reflexive `b`, `b ∈ I` iff `↓b ⊆ I`; section 3, the ideal completion. Sort: present, `IdealCompletion`'s `principal_ideal_le` one way, `IdealCompletionAlgebraic`'s `in_principal_ideal_self` the other.

The HoTT Book, first edition, section 10.3 (batch 124):

- Theorem 10.3.10, p. 358: the type of extensional well-founded relations, not only transitive ones, is a set; section 3, Well-founded relations; ordinals as a set. Sort: row (Well-founded relations (c)) added.
- Lemmas 10.3.12 and 10.3.16, pp. 359-360: simulations between extensional well-founded relations are injective and unique, without transitivity; section 3, the same row. Sort: in row (Well-founded relations (c)).
- Theorem 10.3.14 and Corollary 10.3.15, pp. 359-360: simulations form a standard notion of structure over sets, so a category that is a poset; section 3, the same row. Sort: in row (Well-founded relations (c)).
- The remark after Lemma 10.3.16, p. 360: `A ≤ B` and `B ≤ A` give `A = B`, so `≤` on `Ord` is antisymmetric; section 3, The ordinal of ordinals. Sort: row (The ordinal of ordinals (b)) added.
- The remark after Corollary 10.3.13, p. 359: by univalence every simulation is the inclusion of an initial segment of its codomain; section 3, The ordinal of ordinals. Sort: present, `OrderTheory/InitialSegment` (`orderiso_initial_segment_simulation`, `path_initial_segment_simulation`).

The HoTT Book, first edition, p. 357, read for `WTypeWellFounded` (batch 191):

- Lemma 10.3.7, p. 357: for a set `B`, `g : P(B) → B` and a well-founded `<` on `A`, some `f : A → B` has `f a = g {f a' | a' < a}`; section 3, Well-founded relations. Sort: dropped, an instance of `OrderTheory/WellFounded`'s `wf_rec` and `wf_rec_eq`, the step applying `g` to the image.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/OrderTheory/GCHtoAC.v` | matches | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | renamed, section variables as binders, per note 248; no numbered result |
| `theories/OrderTheory/DCPOs.v` | overstated, reworded | UniMath at `5ed6c6b7`, `OrderTheory/DCPOs/Core/Basics.v`, sections 2-6 (lines 130-413), 2026-11-12 | the header did not say what is not ported; header and ledger note 13 now name `dcpo_struct`, `dcppo_struct`, their `isaset` lemmas, `isaprop_directed_complete_poset`, `const_lub`, `dcpo_lub_eq_pointwise` |
| `theories/OrderTheory/DirectedSets.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Core/DirectedSets.v`, sections 1-6 (lines 1-310), 2026-11-12 | the constant family indexed by `Unit` only, `directed_set_comp` as `ScottContinuous`'s `directed_set_image`, `nat_directed_set_monotone` not ported; now named |
| `theories/OrderTheory/LeastUpperBounds.v` | matches | UniMath at `5ed6c6b7`, `Core/Basics.v`, section 1 (lines 37-130), 2026-11-12 | over a preorder with antisymmetry |
| `theories/OrderTheory/ScottContinuous.v` | wrong result or page | UniMath at `5ed6c6b7`, `Core/ScottContinuous.v`, sections 1-4, 8, 9 (lines 1-355, 564-619), 2026-11-12 | said sections 8 and 9 are not ported; they are in `ScottTopology` (`preimage_is_scott_open`) and `IntrinsicApartness` (`reflect_apart`); header and ledger row fixed |
| `theories/OrderTheory/ScottContinuousMaps.v` | matches | UniMath at `5ed6c6b7`, `Core/ScottContinuous.v`, sections 5-7 (lines 356-563), 2026-11-12 | records for sigma types |
| `theories/OrderTheory/ScottTopology.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Core/ScottTopology.v`, sections 1-8 (lines 1-357); `ScottContinuous.v` section 8, 2026-11-12 | `isaset_scott_open_set` not stated, `path_scott_open` under `Univalence` for `hPropUnivalence`; now named in header and ledger row |
| `theories/OrderTheory/ScottOpenSets.v` | matches | UniMath at `5ed6c6b7`, `Core/ScottTopology.v`, section 9 (lines 357-491), 2026-11-12 | adds the exponential's evaluation and introduction laws |
| `theories/OrderTheory/WayBelow.v` | matches | UniMath at `5ed6c6b7`, `Core/WayBelow.v`, sections 1-6 (lines 1-194), 2026-11-12 | |
| `theories/OrderTheory/IntrinsicApartness.v` | matches | UniMath at `5ed6c6b7`, `Core/IntrinsicApartness.v`, sections 1-6 (lines 1-254); `ScottContinuous.v` section 9, 2026-11-12 | map row now names `Core.IntrinsicApartness` |
| `theories/OrderTheory/CoordinateContinuity.v` | matches | UniMath at `5ed6c6b7`, `Core/CoordinateContinuity.v` (lines 1-93), 2026-11-12 | antisymmetry for Fubini, named |
| `theories/OrderTheory/Fubini.v` | differs, says so | UniMath at `5ed6c6b7`, `Core/FubiniTheorem.v`, sections 1-2 (lines 1-240), 2026-11-12 | the swap for two directed sets directly, named |
| `theories/OrderTheory/DCPOBasis.v` | differs, says so | UniMath at `5ed6c6b7`, `Basis/Basis.v`, sections 1-5 (lines 1-368); de Jong, arXiv 2301.12405v8, section 4.7, Definition 4.7.1 p. 93, Lemmas 4.7.3-4.7.8 pp. 94-95, rendered, 2026-11-12 | locator narrowed to Definition 4.7.1 (ii); header now names Lemmas 4.7.3, 4.7.4, 4.7.6-4.7.8 as proved, the rest of 4.7 not |
| `theories/OrderTheory/DCPOBasisMaps.v` | matches | UniMath at `5ed6c6b7`, `Basis/Basis.v`, sections 6-8 (lines 369-620), 2026-11-12 | |
| `theories/OrderTheory/CompactBasis.v` | differs, says so | UniMath at `5ed6c6b7`, `Basis/CompactBasis.v`, sections 1-6 (lines 1-420), 2026-11-12 | the order as the small way-below copy, a small copy of compactness, named |
| `theories/OrderTheory/ContinuousDCPO.v` | differs, says so | UniMath at `5ed6c6b7`, `Basis/Continuous.v`, sections 1-4, 8 (lines 1-260, 436-541), 2026-11-12 | the structure from the property one universe up, without the lub, named |
| `theories/OrderTheory/ContinuousInterpolation.v` | matches | UniMath at `5ed6c6b7`, `Basis/Continuous.v`, sections 5-7 (lines 260-435), 2026-11-12 | |
| `theories/OrderTheory/AlgebraicDCPO.v` | differs, says so | UniMath at `5ed6c6b7`, `Basis/Algebraic.v`, sections 1-5 (lines 1-250), 2026-11-12 | the universe difference of `ContinuousDCPO`, named |
| `theories/OrderTheory/HausdorffSeparated.v` | matches | UniMath at `5ed6c6b7`, `Elements/Maximal.v`, `are_disjoint` and sections 2-4, 2026-11-12 | |
| `theories/OrderTheory/MaximalElements.v` | matches | UniMath at `5ed6c6b7`, `Elements/Maximal.v`, sections 1, 5-10, 2026-11-12 | |
| `theories/OrderTheory/SharpElements.v` | matches | UniMath at `5ed6c6b7`, `Elements/Sharp.v`, sections 1-4 (lines 1-227), 2026-11-12 | |
| `theories/OrderTheory/AbstractBasis.v` | overstated, reworded | UniMath at `5ed6c6b7`, `OrderTheory/DCPOs/Examples/IdealCompletion.v`, sections 1-4 (lines 51-330), 2026-11-12 | said sections 1 to 3; section 4's `is_ideal_principal_ideal` is here as `isideal_principal_subset`, now named in header and ledger note |
| `theories/OrderTheory/BinarySumDCPO.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/BinarySums.v`, sections 2-4 (lines 541-755), 2026-11-12 | the cofinality lemma for upstream's rewriting along suprema, named |
| `theories/OrderTheory/BinarySumDirected.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/BinarySums.v`, section 1 (lines 1-539), 2026-11-12 | `is_inl`/`un_inl` for rewriting, the summand decision a proposition, named |
| `theories/OrderTheory/DepProductDCPO.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/Products.v`, whole (252 lines), 2026-11-12 | every upstream declaration has a counterpart; ledger note 17 names the differences |
| `theories/OrderTheory/DiscreteDCPO.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Examples/Discrete.v`, whole (323 lines); `CategoryTheory/DisplayedCats/Examples/DCPOStructures.v`, section 7 (lines 269-277), 2026-11-12 | called the identity the counit of the discrete adjunction, which is not built here; header now says it is Scott-continuous and the adjunction is not ported |
| `theories/OrderTheory/EqualizerDCPO.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Examples/Equalizers.v`, whole (216 lines); `Posets/Basics.v` (`Equalizer_order`, line 138), 2026-11-12 | said upstream builds the order by hand; it uses `Equalizer_order`, only the suprema are by hand; fixed |
| `theories/OrderTheory/ExponentialDCPO.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Examples/Exponentials.v`, whole (356 lines), 2026-11-12 | said DCPOs are cartesian closed; uniqueness of the transpose is proved neither here nor upstream; header now cites the beta law `lam_eval` |
| `theories/OrderTheory/FixpointDCPO.v` | matches | UniMath at `5ed6c6b7`, `Examples/Fixpoints.v`, whole (60 lines), 2026-11-12 | |
| `theories/OrderTheory/HPropDCPO.v` | matches | UniMath at `5ed6c6b7`, `Examples/Propositions.v`, whole (82 lines), 2026-11-12 | `Univalence` for upstream's `hPropUnivalence`, named |
| `theories/OrderTheory/IdealCompletion.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Examples/IdealCompletion.v`, section 4 (lines 231-597); de Jong, arXiv 2301.12405v8, section 4.10, Definitions 4.10.1-4.10.3, pp. 99-101 (p. 99 rendered), 2026-11-12 | credited de Jong for unions indexed in any universe; his suprema are indexed in the basis's universe; now cites Definition 4.10.2 for ideals as predicates one universe above the basis; map row reworded to match |
| `theories/OrderTheory/IdealCompletionAlgebraic.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/IdealCompletion.v`, sections 5-6 (lines 599-745), 2026-11-12 | the record `compact_basis` and the route through `is_hausdorff_separated_iff_basis` named |
| `theories/OrderTheory/ProductDCPO.v` | matches | UniMath at `5ed6c6b7`, `Examples/BinaryProducts.v`, sections 1-7 (lines 36-428), 2026-11-12 | pointers to sections 8 to 10 correct |
| `theories/OrderTheory/ProductDCPOBasis.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Examples/BinaryProducts.v`, section 8 (lines 429-672), 2026-11-12 | said sections 9 and 10 are not ported; they are `ProductScottOpen` and `ProductMaximal`; fixed |
| `theories/OrderTheory/ProductMaximal.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/BinaryProducts.v`, section 10 (lines 793-939), 2026-11-12 | nullary interpolation for upstream's `basis_from_continuous_struct`, named |
| `theories/OrderTheory/ProductScottOpen.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/BinaryProducts.v`, section 9 (lines 674-791), 2026-11-12 | upward closure for upstream's `const_lub` rewriting, named |
| `theories/OrderTheory/SubDCPO.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/SubDCPO.v`, whole (132 lines), 2026-11-12 | reuse of `sub_rel` and the original section 3, named |
| `theories/OrderTheory/SumDCPO.v` | differs, says so | UniMath at `5ed6c6b7`, `Examples/Sums.v`, whole (442 lines), 2026-11-12 | the index a proposition, the fibre reached by transport, named |
| `theories/OrderTheory/UnitDCPO.v` | matches | UniMath at `5ed6c6b7`, `Examples/Unit.v`, whole (149 lines), 2026-11-12 | `scm_to_unit_unique` an addition, not attributed upstream |
| `theories/OrderTheory/Preorders.v` | matches | UniMath at `5ed6c6b7`, `OrderTheory/Preorders.v`, whole (sections 1-4), 2026-11-12 | Coq-HoTT's `PreOrder` class, a record for the sigma type |
| `theories/OrderTheory/PartialOrder.v` | matches | UniMath at `5ed6c6b7`, `OrderTheory/Posets/Basics.v`, sections 1-7, 2026-11-12 | any carrier, set-ness derived, named |
| `theories/OrderTheory/PointedPartialOrder.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Posets/PointedPosets.v`, sections 1-5 (lines 26-371), 2026-11-12 | `transportf_bottom_element` not ported; header and ledger row now say so |
| `theories/OrderTheory/PointedPartialOrderMaps.v` | matches | UniMath at `5ed6c6b7`, `Posets/PointedPosets.v`, sections 6-8 (lines 373-529), 2026-11-12 | |
| `theories/OrderTheory/MonotoneMaps.v` | matches | UniMath at `5ed6c6b7`, `Posets/MonotoneFunctions.v`, sections 1-3 (lines 20-279), 2026-11-12 | a record for the sigma type |
| `theories/OrderTheory/MonotoneMapOrder.v` | matches | UniMath at `5ed6c6b7`, `Posets/MonotoneFunctions.v`, section 4 (lines 281-355), 2026-11-12 | |
| `theories/OrderTheory/LiftPartialOrder.v` | matches | UniMath at `5ed6c6b7`, `Posets/LiftPoset.v`, sections 1-3, 2026-11-12 | |
| `theories/OrderTheory/QuotientPartialOrder.v` | differs, says so | UniMath at `5ed6c6b7`, `Posets/QuotientPoset.v`, sections 1, 2, 4 (lines 23-284, 326-534), 2026-11-12 | one general quotient, `Univalence` for the order, named in header and ledger note 54 |
| `theories/OrderTheory/SmashLowerSet.v` | matches | UniMath at `5ed6c6b7`, `Posets/QuotientPoset.v`, section 3 (lines 286-324), 2026-11-12 | |
| `theories/OrderTheory/SumPreorder.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Posets/PosetSum.v`, sections 1-6, 2026-11-12 | the bundled orders and monotone maps (`coproduct_PartialOrder`, `inl_monotone_function`, ...) not built; header and ledger row now say so |
| `theories/OrderTheory/LeastFixpoint.v` | matches | UniMath at `5ed6c6b7`, `DCPOs/FixpointTheorems/LeastFixpoint.v`, sections 1-2 (lines 52-134), 2026-11-12 | the stale remark that section 3 needs unported exponentials now points at `LeastFixpointMap`, header and ledger row |
| `theories/OrderTheory/LeastFixpointMap.v` | matches | UniMath at `5ed6c6b7`, `DCPOs/FixpointTheorems/LeastFixpoint.v`, section 3 (lines 137-251), 2026-11-12 | the Barendregt credit (Theorem 1.2.17) is upstream's and was not read; the header now says so |
| `theories/OrderTheory/Pataraia.v` | matches | UniMath at `5ed6c6b7`, `DCPOs/FixpointTheorems/Pataraia.v`, sections 1-5, 2026-11-12 | |
| `theories/OrderTheory/ClosureOperator.v` | overstated, reworded | Mathlib at `56a00585`, `Order/Closure.lean` (lines 59-305, 381-431, 545-560), 2026-11-12 | called the closure the upper half of the connection (it is the lower); cited `le_closure_iff`, which is Mathlib's `closure_le_closed_iff_le`; `gi` an insertion, only the connection proved; fixed in header and ledger note 17 |
| `theories/OrderTheory/GaloisConnection.v` | wrong result or page | Mathlib at `56a00585`, `Order/GaloisConnection/Defs.lean` (lines 40-170), `Basic.lean`, 2026-11-12 | the cited declarations are in `Order.GaloisConnection.Defs`, not `.Basic`; fixed |
| `theories/OrderTheory/KnasterTarski.v` | overstated, reworded | Mathlib at `56a00585`, `Order/FixedPoints.lean` (lines 45-128), 2026-11-12 | Mathlib's `lfp` and `gfp` are monotone maps `(α →o α) →o α`; here points for one map; header and ledger note 15 now say so |
| `theories/OrderTheory/CompleteLatticeDCPO.v` | matches | original; the section 3 review (2026-10-20), 2026-11-12 | no work cited; the header's pointer for `is_least_upperbound` now names `LeastUpperBounds`, also ledger note 18 |
| `theories/OrderTheory/WellFounded.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 13-82); UniMath at `5ed6c6b7`, `Combinatorics/WellFoundedRelations.v` (lines 28-36, 215-250); HoTT Book, first edition, Definition 10.3.1 to Lemma 10.3.8, pp. 355-358, rendered, 2026-11-12 | implied the pullback and subrelation results are the Book's; header and ledger note 21 now name Definitions 10.3.1, 10.3.3, Lemmas 10.3.2, 10.3.4, 10.3.7 (a case of `wf_rec`), Example 10.3.5, and say 10.3.6 and 10.3.8 are not here; remainder row (b) |
| `theories/OrderTheory/Ordinal.v` | wrong result or page | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 41-185); HoTT Book, Definitions 10.3.9, 10.3.17, Theorem 10.3.10, Example 10.3.18, pp. 358-360, rendered, 2026-11-12 | cited lemma 10.3.10, which is Theorem 10.3.10 and whose conclusion is in `Simulation`; now cites Definitions 10.3.9 and 10.3.17, Example 10.3.18 and the univalence step of 10.3.10 |
| `theories/OrderTheory/Simulation.v` | wrong result or page | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 236-410); HoTT Book, Definition 10.3.11 to Lemma 10.3.16, pp. 359-360, rendered, 2026-11-12 | cited Theorem 10.3.20, not proved here; now Definition 10.3.11, Lemma 10.3.12, Corollary 10.3.13, Lemma 10.3.16 (for ordinals, the Book's for extensional well-founded relations) and 10.3.10 for ordinals; 10.3.14, 10.3.15 not here; ledger note 24 no longer names `resize_ordinal` |
| `theories/OrderTheory/InitialSegment.v` | wrong result or page | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 416-557); HoTT Book, pp. 359-360, rendered, 2026-11-12 | cited lemma 10.3.15 (a corollary, about a category) and put the segment before 10.3.12; the Book defines `A/a` in the remark between Example 10.3.18 and Definition 10.3.19; fixed |
| `theories/OrderTheory/OrdinalOfOrdinals.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 560-673); HoTT Book, Definition 10.3.19, Theorem 10.3.20, Lemma 10.3.21's second proof, pp. 360-361, rendered, 2026-11-12 | cited 10.3.16 through 10.3.20, but 10.3.16 to 10.3.18 are in `Simulation` and `Ordinal`; now Definition 10.3.19, Theorem 10.3.20 and `A ≅ Ord/A` |
| `theories/OrderTheory/OrdinalSuccessor.v` | wrong result or page | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 674-735); HoTT Book, Lemma 10.3.21, p. 361, rendered, 2026-11-12 | said the successor comes before Theorem 10.3.20; it is Lemma 10.3.21; fixed |
| `theories/OrderTheory/OrdinalLimit.v` | wrong result or page | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 737-819); HoTT Book, Lemma 10.3.22, p. 361, rendered, 2026-11-12 | said the limit comes before Theorem 10.3.20; it is Lemma 10.3.22, whose proof takes the same set quotient; fixed |
| `theories/OrderTheory/OrdinalTrichotomy.v` | matches | Coq-HoTT at `fd312335`, `Sets/Ordinals.v` (lines 187-233), 2026-11-12 | `\/` as `merely (_ + _)`, named |
| `theories/OrderTheory/PowerSets.v` | matches | Coq-HoTT at `fd312335`, `Sets/Powers.v`, whole (67 lines), 2026-11-12 | |
| `theories/OrderTheory/PowerResizing.v` | matches | Coq-HoTT at `fd312335`, `Sets/Hartogs.v` (lines 1-45), `Sets/Ordinals.v` (lines 819-840), 2026-11-12 | some upstream hypotheses dropped, which strengthens the statements |
| `theories/OrderTheory/GCH.v` | matches | Coq-HoTT at `fd312335`, `Sets/GCH.v`, whole (133 lines), 2026-11-12 | renames listed |
| `theories/OrderTheory/Hartogs.v` | matches | Coq-HoTT at `fd312335`, `Sets/Hartogs.v` (lines 46-273), 2026-11-12 | proof differences named |
| `theories/OrderTheory/SegmentImages.v` | matches | Coq-HoTT at `fd312335`, `Sets/Hartogs.v` (lines 95-175), 2026-11-12 | |
| `theories/OrderTheory/CantorVariants.v` | matches | Coq-HoTT at `fd312335`, `Sets/GCHtoAC.v` (lines 108-190), 2026-11-12 | |
| `theories/OrderTheory/CardinalEquivalences.v` | matches | Coq-HoTT at `fd312335`, `Sets/GCHtoAC.v` (lines 13-107), 2026-11-12 | |
| `theories/Hierarchy/CompleteLattice.v` | overstated, reworded | UniMath at `5ed6c6b7`, `OrderTheory/Lattice/CompleteHeyting.v`, sections 1-7 (756 lines), 2026-11-12 | called the derived infimum a difference, but upstream's `complete_heyting_algebra_glb` is the same; said top and bottom are derived upstream, where they are a bounded lattice's data; header and ledger row now say so, and that the exponential, `complete_lattice_from_glb`, bases and complete Boolean algebras (sections 5 to 7) are not ported |
| `theories/OrderTheory/WTypeWellFounded.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, Example 10.3.6, p. 357, rendered 2026-11-13 | the Book's relation and proof, for any `A` and `B a` where the Book has sets, as named; no remainder |
| `theories/OrderTheory/WellFoundedMinimal.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, Lemma 10.3.8, its proof and the remark before it, p. 358, text, 2026-11-13 | for any type where the Book has a set, "nonempty" as `~ (forall a, ~ P a)` and mere inhabitation both, as named; the direction from well-foundedness by induction, as named |
