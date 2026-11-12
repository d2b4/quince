# Citation sweep, section 9: Algebra

The sweep's verdicts for the files of section 9 of the concept map
([../../concept-map/09-algebra.md](../../concept-map/09-algebra.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- Coq-HoTT `AbGroups.AbelianGroup`, line 77, `equiv_path_abgroup_group`:
  paths in `AbGroup` are paths in `Group`; section 9, Short exact sequences
  of abelian groups (a). Sort: in row (Groups (d)).
- Coq-HoTT `AbGroups.AbelianGroup`, lines 213–245, transport of a
  homomorphism along `equiv_path_abgroup phi` is composition with `phi` or
  its inverse; section 9, Short exact sequences of abelian groups (a). Sort:
  dropped, transport along `AbGroupPath`'s `equiv_path_abgroup`, by
  `abgroup_iso_ind`; a trivial restatement.
- Coq-HoTT `AbGroups.AbelianGroup`, line 298, `ab_cokernel_embedding_rec`,
  and line 309, `grp_issurj_epi_ab`, an epimorphism into an abelian group
  surjective under Univalence; section 9, Abelian groups (b). Sort: row
  (Abelian groups (b2)) added.
- Coq-HoTT `AbGroups.Biproduct`, lines 325–330, `ab_triagonal_twist` and
  `ab_cotriagonal_twist`; section 9, Short exact sequences of abelian
  groups (b). Sort: dropped, `AbSESBaerAssoc`'s `ab_triagonal` and
  `ab_cotriagonal` against `BiprodFunctor`'s `biprod_twist`, pointwise
  identities; a trivial restatement.
- Mathlib `GroupTheory.Sylow`, line 699,
  `exists_subgroup_card_pow_prime_le_le`: a subgroup of order `pⁿ` between
  `H` and `L`; section 9, Group structure (b). Sort: dropped, `Sylow`'s
  `sylow_first_above` applied in `L` as a group; a trivial restatement.
- Mathlib `GroupTheory.Solvable`, line 187, products of solvable groups
  solvable, and line 283, `Equiv.Perm.not_isSolvable_fin_5`; section 9,
  Group structure (d). Sort: row (Group structure (d4)) added.
- Mathlib `GroupTheory.Nilpotent`, line 1288, `IsPGroup.isNilpotent`, and
  line 1082, `Group.isNilpotent_prod`; section 9, Group structure (d2). Sort:
  row (Group structure (d5)) added.
- Mathlib `Order.JordanHolder`, line 82, a weakly lower modular lattice a
  Jordan–Hölder lattice; line 175, `CompositionSeries.total`; line 289,
  `Equivalent.smash`; section 9, Group structure (c). Sort: row (Group
  structure (c6)) added.
- Mathlib `Algebra.Group.Subgroup.Pointwise`, line 264,
  `set_mul_normalizer_comm`, and line 318, `mul_inf_assoc` (Dedekind's
  modular law); section 9, Group structure (c2). Sort: row (Group structure
  (c7)) added.
- Mathlib `GroupTheory.QuotientGroup.Basic`, line 29, `comapMk'OrderIso`:
  the correspondence theorem; section 9, normal subgroups and the
  isomorphism theorems. Sort: row (Normal subgroups, quotient groups, and the
  first, second and third isomorphism theorems (b)) added.

The HoTT Book, first edition, section 11.2 (batch 109):

- Theorem 11.2.4, p. 380: a Dedekind real is invertible exactly when it
  is apart from `0`; section 9, Constructive algebra (b).
- Theorem 11.2.14, p. 382: every archimedean ordered field admissible for
  `Ω` is a subfield of the Dedekind reals; section 9, Constructive algebra.

Coq-HoTT at `fd312335`, `Classes.interfaces.abstract_algebra` (batch 112):

- `FieldCharacteristic`, line 170: a field has characteristic `k` when
  `n · 1` is apart from zero exactly for the `n > 0` that `k` does not
  divide; section 9, Algebra.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Algebra/AlgebraPrecategory.v` | differs, says so | Coq-HoTT at `fd312335`, `AbGroups.AbelianGroup` lines 66–74, `Groups.Group` 396–437; HoTT Book, first edition, current online build, 9.8, Theorem 9.8.2, p. 329, 2026-11-07 | one step of `equiv_path_abgroup`, the precategory univalent by Theorem 9.8.2 over `hset_precategory`, as stated; ledger count 333 → 1644 (two modules); note 235 said Coq-HoTT proves `equiv_path_abgroup` by hand, it derives it from `equiv_path_group'` |
| `theories/Algebra/AbGroupPath.v` | differs, says so | Coq-HoTT at `fd312335`, the same, 2026-11-07 | `equiv_path_abgroup` as upstream; `equiv_path_group'` only in its abelian case, which the header says; ledger count 333 → 1644; new absent row Groups (d) |
| `theories/Algebra/AbSESPath.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.Core` lines 81–215, 2026-11-07 | the identity system contracted directly, not through `issig_abses`, as the header says |
| `theories/Algebra/AbSESWild.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.Core` lines 222–304, 2026-11-07 | 2-cells as homotopies of middle maps and diagrammatic composition, both named |
| `theories/Algebra/AbSESPathData.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.Core` lines 311–442, 2026-11-07 | matches but for the pointed type `pabses`, named |
| `theories/Algebra/AbSESLoops.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.Core` lines 447–503, 2026-11-07 | the three statements match; the homomorphism encoding and `abses_split_endo` named |
| `theories/Algebra/AbSESMorphism.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.Core` lines 508–550, 2026-11-07 | `IsGroupHom` fields and `path_absesmorphism` named |
| `theories/Algebra/AbSESSplit.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.Core` lines 554–655, 2026-11-07 | the kernel route (`projection_split_to_kernel`, `_beta`, `projection_split_iso1`) not ported, as header and note 180 say; map row (a3) now says so; new absent row (a7) |
| `theories/Algebra/AbSESKernel.v` | overstated, reworded | Coq-HoTT at `fd312335`, `AbSES.Core` lines 660–753, `AbGroups.AbelianGroup` 207–208, 290–293, 2026-11-07 | the cokernel isomorphism assumes `Univalence` where upstream assumes `Funext`, and `ab_cokernel`'s domain is abelian where upstream's is any group; header and note 181 now say so; ledger count 753 → 1086; new absent row (a7) |
| `theories/Algebra/AbSESBaerSum.v` | matches | Coq-HoTT at `fd312335`, `AbSES.BaerSum` lines 1–157, 2026-11-07 | upstream's statements to `baer_sum_distributive_pushouts`, the omissions named |
| `theories/Algebra/AbSESBaerAssoc.v` | matches | Coq-HoTT at `fd312335`, `AbSES.BaerSum` lines 159–279, `AbGroups.Biproduct` 316–338, 2026-11-07 | upstream's statements, omissions named; ledger count 279 → 617 (two modules); header now names Biproduct |
| `theories/Algebra/AbExt.v` | overstated, reworded | Coq-HoTT at `fd312335`, `AbSES.Ext` lines 1–177, 2026-11-07 | said two bifunctor instances for six, and left out the action on homotopic maps (`fmap2`) and the instances of `Ext'`; header, note 194 and map row (b) reworded; new absent row (b5) |
| `theories/Algebra/AbSESPullbackPreimage.v` | overstated, reworded | Coq-HoTT at `fd312335`, `AbSES.PullbackFiberSequence` lines 1–147, 2026-11-07 | the transpose stated only along `E`'s inclusion where upstream takes any embedding; header, note 195 and map row (b2) now say so; new absent row (b6) |
| `theories/Algebra/AbSESPullbackFiberSeq.v` | matches | Coq-HoTT at `fd312335`, `AbSES.PullbackFiberSequence` lines 149–254, 2026-11-07 | from `cxfib'` to `equiv_path_hfiber_cxfib'`, the same types |
| `theories/Algebra/AbSESPullbackExact.v` | differs, says so | Coq-HoTT at `fd312335`, `AbSES.PullbackFiberSequence` lines 256–402, 2026-11-07 | note 197 named the three lemmas not ported; the header now names them and the different `hfiber_cxfib'_induced_map`; new absent row (b6) |
| `theories/Combinatorics/ClassCount.v` | wrong result or page | Mathlib at `56a00585`, `GroupTheory.PGroup` lines 46, 266; `Data.Fintype.BigOperators` 45; `Finset.Basic` 144, 2026-11-07 | cited `MulAction.card_modEq_card_fixedPoints`, which is `IsPGroup.card_modEq_card_fixedPoints`, and `Finset.card_eq_sum_ones` for `Fintype.card_eq_sum_ones`; Univalence now named |
| `theories/Algebra/PrimeCyclic.v` | wrong result or page | Mathlib at `56a00585`, `Subgroup.ZPowers.Basic` 31, `OrderOfElement` 538, `Data.ZMod.QuotientGroup` 160, 2026-11-07 | `zpowers` and `Nat.card_zpowers` are not in `OrderOfElement`; modules corrected and natural powers named |
| `theories/Algebra/SubgroupLift.v` | overstated, reworded | Mathlib at `56a00585`, `Subgroup.Map` 112, `Coset.Basic` 530, 2026-11-07 | the count for a normal subgroup and a decidable subset, named; Univalence was not, now named |
| `theories/Algebra/Normaliser.v` | wrong result or page | Mathlib at `56a00585`, `Subgroup.Defs` 669, 707, `Basic` 508, `Finite` 221, 2026-11-07 | `normalizer` and `le_normalizer` are in `Subgroup.Defs`, not `Basic`; `g⁻¹Hg ⊆ H` for `gHg⁻¹ ⊆ H`, a finite group for a finite `H`, and Univalence now named |
| `theories/Algebra/SylowExtend.v` | overstated, reworded | Mathlib at `56a00585`, `GroupTheory.Sylow` lines 589, 623, 647, 2026-11-07 | `Sylow.exists_subgroup_card_pow_succ` with its plan, under Univalence, now named |
| `theories/Algebra/Sylow.v` | overstated, reworded | Mathlib at `56a00585`, `GroupTheory.Sylow` lines 54–56, 215, 491, 683, 714, 833, 2026-11-07 | statements match for a finite group with Sylow subgroups by order, under Univalence, now named; the agreement with maximal `p`-subgroups is not proved, now said; map row (b) names Univalence; new absent row (b4) |
| `theories/Algebra/DerivedSeries.v` | overstated, reworded | Mathlib at `56a00585`, `GroupTheory.Solvable` lines 43–86, `Commutator.Basic` 335, 2026-11-07 | proves the successor step of `derivedSeries_antitone`, not antitonicity; reworded |
| `theories/Algebra/Solvable.v` | differs, says so | Mathlib at `56a00585`, `GroupTheory.Solvable` lines 104–241, 2026-11-07 | the closure properties match; the extension theorem's Univalence named |
| `theories/Algebra/LowerCentralSeries.v` | overstated, reworded | Mathlib at `56a00585`, `GroupTheory.Nilpotent` lines 389, 442, 468, 660–673, 928, 2026-11-07 | the successor step of antitonicity; `lowerCentralSeries.map` (deprecated at this commit) holds for any homomorphism, and `map_lowerCentralSeries` is an equality of which the file proves one inclusion for a surjection; reworded |
| `theories/Algebra/Nilpotent.v` | overstated, reworded | Mathlib at `56a00585`, `GroupTheory.Nilpotent` lines 241, 506, 681–954, 1180, 2026-11-07 | the centre's normality is not proved, so the quotient by the centre is not formed, and `lowerCentralSeries_one_eq_bot_iff` is proved one way; header, ledger and map row (d2) reworded; new absent row (d3) |
| `theories/Algebra/JordanHolderLattice.v` | differs, says so | Mathlib at `56a00585`, `Order.JordanHolder` lines 72–134, 2026-11-07 | the axioms as `≤` and `≠`, named; "the strongest" relation is Mathlib's docstring's claim, now attributed |
| `theories/Algebra/CompositionSeries.v` | differs, says so | Mathlib at `56a00585`, `Order.JordanHolder` lines 154–359, 2026-11-07 | `snoc` chains and an inductive permutation, named; the header's "every element lies above `b`" is `b ≤ t`, reworded |
| `theories/Algebra/JordanHolder.v` | differs, says so | Mathlib at `56a00585`, `Order.JordanHolder` lines 413–471, 2026-11-07 | `jordan_holder` with `DecidablePaths X` added, named in header, ledger and map row (c) |
| `theories/Algebra/SubgroupLattice.v` | overstated, reworded | Mathlib at `56a00585`, `Subgroup.Lattice` lines 261–271, 449; `CompleteLattice.Defs` 171–180, 2026-11-07 | only the binary lattice, not complete; "the closure of the union" is Mathlib's `sup_eq_closure`, not proved; reworded; new absent row (c4) |
| `theories/Algebra/SubgroupNormalising.v` | overstated, reworded | Mathlib at `56a00585`, `Subgroup.Defs` 664–697, `Subgroup.Pointwise` 264–308, 2026-11-07 | cited `mul_normal` (`N` normal) for the normaliser form `coe_mul_of_left_le_normalizer_right`, and proves one inclusion of its set equality; reworded; new absent row (c4) |
| `theories/Algebra/MaximalNormal.v` | matches | Mathlib at `56a00585`, `Order.JordanHolder` lines 29–30, 54–55, 70–76, 2026-11-07 | the three axioms for maximal normality; Mathlib has no subgroup instance, as the header says |
| `theories/Algebra/JordanHolderGroup.v` | differs, says so | Mathlib at `56a00585`, `Order.JordanHolder` lines 451–454, 2026-11-07 | the lattice form for subgroups of a finite group, factors up to `JHIso`, named; map row (c2) now says so |
| `theories/Algebra/SubgroupFactor.v` | wrong result or page | Mathlib at `56a00585`, `Order.JordanHolder` lines 53–56; `QuotientGroup.Basic` 277–283, 2026-11-07 | cited the factor of Mathlib's Jordan–Hölder theorem for groups, which does not exist (a TODO); the factor is that of `quotientInfEquivProdNormalizerQuotient` |
| `theories/Algebra/FactorSecondIso.v` | wrong result or page | Mathlib at `56a00585`, `QuotientGroup.Basic` lines 270–308, 2026-11-07 | cited `quotientInfEquivProdNormalQuotient`, the normal case, for the normaliser form `quotientInfEquivProdNormalizerQuotient` it proves; Univalence added to a docstring and map row (c3) |
| `theories/Algebra/CompositionExists.v` | differs, says so | Mathlib at `56a00585`, `RingTheory.FiniteLength` lines 49–52, 82–83, 2026-11-07 | finite groups for modules and mere existence, named; new absent row (c5) |
| `theories/Algebra/RingHom.v` | matches | Coq-HoTT at `fd312335`, `Algebra.Rings.Ring`, the five names checked, 2026-11-08 | cites upstream declarations, no numbered result; `ringhom_sum_range` original |
| `theories/Hierarchy/ConstructiveField.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | ledger note 9 names the restated reciprocal |
| `theories/Algebra/Idempotent.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 106 names the classes and the hypothesis moved to each lemma |
| `theories/Hierarchy/ConstructiveOrderedField.v` | overstated, reworded | the HoTT Book, first edition, Definition 11.2.7, p. 380, library PDF, rendered 2026-11-11 | cited 11.2.7 as the definition it re-proves; the class's fields are Coq-HoTT's, not the Book's (i) to (vi), and their agreement is not proved; header and note 13 now say so; remainder Constructive algebra (b) |
