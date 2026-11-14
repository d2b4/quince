# Citation sweep, section 4: Combinatorics

The sweep's verdicts for the files of section 4 of the concept map
([../../concept-map/04-combinatorics.md](../../concept-map/04-combinatorics.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Avigad, Hölzl and Serafin, arXiv 1405.7012v3 (batch 22):

- section 4.2, p. 28, `char_distr_setsum`: the characteristic function of
  a finite sum of mutually independent variables is the product; section
  22, Characteristic functions (a1). Sort: row (Characteristic functions
  (a1c)) added.

Coq-HoTT at `fd312335`, `Misc/CompactTypes.v` (batch 127):

- section `Uniform_Search`, `has_uniformly_searchable_seq_issearchable`: if `A` is searchable, `nat -> A` is uniformly searchable over uniformly continuous predicates; section 4, Compact and searchable types. Sort: present, `Topology/UniformSearch`'s `isuniformlysearchable_seq`.

agda-unimath at `75518656`, `set-theory/cantor-space`, `set-theory/baire-space`, `foundation/perfect-images` (batch 127):

- `tight-apartness-relation-cantor-space`, `has-double-negation-stable-equality-cantor-space`: Cantor space has a tight apartness, so double-negation-stable equality; section 4, Cardinality (b). Sort: row (Cardinality (b3)) added.
- `has-double-negation-stable-equality-baire-space`: the same for Baire space; section 4, Cardinality (b). Sort: in row (Cardinality (b3)).
- `is-decidable-is-perfect-image-WLPO`: under WLPO, being a perfect image of decidable embeddings is decidable; section 4, Cardinality (c). Sort: present, `Combinatorics/SchroederBernsteinWLPO`'s `decidable_perfect_image_wlpo`.
- `double-negation-elim-is-perfect-image`: being a perfect image is double-negation stable; section 4, Cardinality (c). Sort: row (Cardinality (c3)) added.

Mathlib at `56a0058`, `Combinatorics/SimpleGraph/` (batch 127):

- `Trails.lean`, `IsEulerian.mem_support_iff` (line 111): a nonempty Eulerian walk passes through exactly the non-isolated vertices; section 4, Graph theory I (b). Sort: row (Graph theory I (b2)) added.
- `DegreeSum.lean`, `even_card_odd_degree_vertices` (line 125): a finite graph has an even number of odd-degree vertices; section 4, Graph theory I (a). Sort: row (Graph theory I (a2)) added.
- `Acyclic.lean`, `isAcyclic_iff_path_unique` (line 202): acyclic iff any two paths with the same ends are equal; section 4, Graph theory I (a). Sort: row (Graph theory I (a3)) added.
- `Acyclic.lean`, `isTree_iff_minimal_connected` (line 349): a tree is a minimal connected graph; section 4, Graph theory I (a). Sort: in row (Graph theory I (a3)).
- `Acyclic.lean`, `IsTree.exists_vert_degree_one_of_nontrivial` (line 501): a finite tree on two or more vertices has a leaf; section 4, Graph theory I (a). Sort: in row (Graph theory I (a3)).
- `Acyclic.lean`, `IsAcyclic.colorable_two` (line 629): a forest is 2-colourable; section 4, Graph theory I (a). Sort: in row (Graph theory I (a3)).

UniMath at `5ed6c6b7`, `Combinatorics/StandardFiniteSets.v` (batch 127):

- `weqfromfunstntostn` (line 1536): `(Fin n -> Fin m) ≃ Fin (m ^ n)`; section 4, Finite types, cardinality, counting. Sort: present, `Combinatorics/FiniteClosure`'s `fcard_arrow`, as a count.
- `weqfromweqstntostn` (line 1622): `(Fin n ≃ Fin n) ≃ Fin (n!)`; section 4, Finite types, cardinality, counting. Sort: present, `Combinatorics/FiniteClosure`'s `fcard_aut`, as a count.
- `weqfromdecsubsetofstn` (line 1463): a decidable subset of `Fin n` is equivalent to some `Fin x`; section 4, Finite types, cardinality, counting. Sort: present, `Combinatorics/FiniteSigma`'s `finite_sigma` with `Combinatorics/FiniteType`'s `finite_decidable_hprop`.
- `weqstnprod` (line 1584): a product over `Fin n` of types equivalent to `Fin (f i)` is equivalent to `Fin (stnprod f)`; section 4, Finite types, cardinality, counting. Sort: present, `Combinatorics/FiniteSigma`'s `fcard_forall`, as a count.

Mathlib at `56a0058`, `Data/Fintype/Card.lean` (batch 127):

- `Finite.injective_iff_surjective_of_equiv` (line 348): given `α ≃ β` finite, `f : α → β` is injective iff surjective; section 4, Finite types (b). Sort: present, `Combinatorics/FiniteSelfMap`'s `_equiv` forms.

Rocq Stdlib 9.1.0, `Sorting/Permutation.v` (batch 127):

- `NoDup_Permutation` (line 484): two lists without repetition with the same members are permutations of each other; section 4, Lists. Sort: row (Lists (c)) added.

Mathlib at `56a0058`, `Data/Nat/Choose/Sum.lean` (batch 127):

- `sub_pow` (line 81): the binomial theorem for `(x - y)^n` in a commutative ring; section 4, Finite types, cardinality, counting. Sort: row (Finite types, cardinality, counting (c)) added.
- `Int.alternating_sum_range_choose` (line 185): `Σ_{m ≤ n} (-1)^m C(n, m)` is `1` at `n = 0` and `0` otherwise; same node. Sort: in row (Finite types, cardinality, counting (c)).
- `sum_range_choose_halfway` (line 98): `Σ_{i ≤ m} C(2m+1, i) = 4^m`; same node. Sort: row (Finite types, cardinality, counting (c2)) added.
- `choose_middle_le_pow` (line 116): `C(2n+1, n) ≤ 4^n`; same node. Sort: in row (Finite types, cardinality, counting (c2)).
- `sum_Icc_choose` (line 122), the hockey stick: `Σ_{k ≤ m ≤ n} C(m, k) = C(n+1, k+1)`; same node. Sort: in row (Finite types, cardinality, counting (c2)).
- `sum_range_mul_choose` (line 146): `Σ_{i ≤ n} i C(n, i) = n 2^(n-1)`; same node. Sort: in row (Finite types, cardinality, counting (c)).

Coq-HoTT at `fd312335`, `Spaces.Finite.Finite`, read for section 9 (batch 142):

- Coq-HoTT `Spaces.Finite.Finite`, line 208, `finite_choice`: every finite type has choice for families of mere inhabitants; section 4, Finite types, cardinality, counting. Sort: present, `Combinatorics/FiniteDecidable`'s `finite_choice`.

agda-unimath at `75518656`, `foundation/cantors-theorem` and `set-theory/countable-sets`, read for `CantorStable` and `CountableEmbed` (batch 191):

- `theorem-decidable-Cantor` (cantors-theorem, line 98 on): no map from `X` onto its decidable subtypes, nor a double-negation dense one; section 4, Cardinality (a2). Sort: present, `Combinatorics/Cantor`'s `cantor_bool_not_dense`, decidable subtypes being maps to `Bool`.
- countable-sets, line 305 on: a set that a countable set surjects onto is countable; section 4, Cardinality (b2). Sort: present, `Combinatorics/Countable`'s `countable_image`.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Combinatorics/BinomialCoefficient.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Binomial` | upstream's statements |
| `theories/Hierarchy/Fin.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/Finite/Fin`, lines 1–126 | said `fin_to_nat` maps onto the numbers below `n`; its bound and bijection are `FinNat`'s. Header reworded |
| `theories/Hierarchy/List.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Core` | upstream's statements |
| `theories/Combinatorics/GraphPaths.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/GraphPaths.v`, lines 1-25 and the declaration list | `gpaths_of_length` and `IsSymmetric` as upstream; `gpaths_of_length_concat` an original addition, as the header says |
| `theories/Combinatorics/Cantor.v` | overstated, reworded | agda-unimath at `75518656`, `foundation/lawveres-fixed-point-theorem`, `foundation/cantors-theorem`, `set-theory/cantors-diagonal-argument`, 2026-11-12 | ledger said upstream's double-negation-stable and De Morgan subtype variants become the one `A → Bool` case; only the decidable variant does, the other two are absent. Header and ledger now say they are not ported, and that Lawvere's theorem for double-negation dense maps is an addition (upstream states it for surjections) |
| `theories/Combinatorics/CompactClosure.v` | matches | Coq-HoTT at `fd312335`, `Misc/CompactTypes.v`, lines 207-370, 2026-11-12 | `issigmacompact_prod`, `decidable_forall_finite` and `decidable_merely_sigma_finite` are original, as the header says |
| `theories/Combinatorics/CompactImages.v` | matches | Coq-HoTT at `fd312335`, `Misc/CompactTypes.v`, lines 253-330, 2026-11-12 | the surjection is an instance argument, as the header says |
| `theories/Combinatorics/CompactTypes.v` | matches | Coq-HoTT at `fd312335`, `Misc/CompactTypes.v`, lines 15-206, 2026-11-12 | `IsCompact`, `IsCompact'` renamed, as the header says |
| `theories/Combinatorics/Countable.v` | differs, says so | agda-unimath at `75518656`, `set-theory/countable-sets`, 2026-11-12 | stated for any type, not only sets; the pairing a surjection, not the equivalence `map-ℕ-to-ℕ×ℕ`; the ledger names the parts not ported (the second and third definitions, the embedding into ℕ) |
| `theories/Combinatorics/DecSet.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/DecSet.v`, 2026-11-12 | `ishset_decset` (Hedberg) and the `Bool` instance are additions |
| `theories/Combinatorics/EquivRelClosure.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/Equivalence_Relations.v`, 2026-11-12 | |
| `theories/Combinatorics/FiniteTypes.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/Finite.v`, 2026-11-12 | facade: all 50 upstream declarations are in the six re-exported files |
| `theories/Combinatorics/Graph.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/Graph.v`, 2026-11-12 | records, the `IsGraph` class and the computational laws named in the header |
| `theories/Combinatorics/KFiniteDecidable.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/KFiniteTypes.v`, lines 246-331, 2026-11-12 | |
| `theories/Combinatorics/KFiniteSubtypes.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/KFiniteSubtypes.v`, 2026-11-12 | |
| `theories/Combinatorics/KFiniteTypes.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/KFiniteTypes.v`, lines 1-244, 2026-11-12 | |
| `theories/Combinatorics/Maybe.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/Maybe.v`, 2026-11-12 | upstream's `flatmap_ind` is `maybe_ind` here |
| `theories/Combinatorics/MetricTree.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/MetricTree.v`, 2026-11-12 | `nat_tree` is in `Numbers/NatTree.v`, as the header says |
| `theories/Combinatorics/SchroederBernstein.v` | differs, says so | agda-unimath at `75518656`, `foundation/perfect-images`, `foundation/cantor-schroder-bernstein-decidable-embeddings`, `foundation/cantor-schroder-bernstein-escardo`, 2026-11-12 | excluded middle decides perfect images; upstream's WLPO version for decidable embeddings is not ported, as the header says |
| `theories/Combinatorics/Uncountable.v` | matches | agda-unimath at `75518656`, `set-theory/uncountable-sets`, `set-theory/cantor-space`, `set-theory/baire-space`, 2026-11-12 | `uncountable_sequences` is upstream's `is-uncountable-sequence-discrete-type-diagonal-argument-Cantor` |
| `theories/Hierarchy/FinSets.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/Fin.v`, `Spaces/Finite/Tactics.v`, 2026-11-12 | facade: all 45 upstream declarations are in `Fin`, `FinTranspose`, `FinEquiv` and `FinSegments` |
| `theories/Hierarchy/ListTheory.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Theory.v`, 2026-11-12 | facade: all 111 upstream declarations are in the six re-exported `List*` files |
| `theories/Combinatorics/EulerParity.v` | overstated, reworded | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Trails.lean`, lines 98-145, 2026-11-12 | `even_degree_iff` and `card_odd_degree` match (the odd-vertex count as a sum over `Fin n` named); `reach_eulerian` shows each vertex with a neighbour reached from the start, not Mathlib's `connected_of_forall_not_isIsolated` (`Connected` when no vertex is isolated); header and ledger now say so |
| `theories/Combinatorics/EulerTrail.v` | overstated, reworded | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Trails.lean`, the TODO, lines 26-29, 2026-11-12 | said its route was as in the statement of Mathlib's TODO; the TODO asks only for existence and names no route, and Mathlib has none of these trail lemmas. Header reworded |
| `theories/Combinatorics/Eulerian.v` | differs, says so | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Trails.lean`, the TODO, lines 26-29, and `card_odd_degree`, 2026-11-12 | the TODO's condition is "0 or 2 odd vertices" without connectivity; the file names the ends and adds reachability (`EdgesReach`), both in the header |
| `theories/Combinatorics/Forests.v` | overstated, reworded | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Acyclic.lean`: `IsAcyclic`, `IsTree`, `isAcyclic_iff_forall_isBridge`, `IsTree.card_edgeFinset`, `isTree_iff_connected_and_card`, `exists_isAcyclic_reachable_eq_le`, `Connected.exists_isTree_le`, 2026-11-12 | Mathlib's `Connected` includes nonemptiness; `IsConnected` here is reachability alone, tree edges counted on `m + 1` vertices. Header and ledger now say so |
| `theories/Combinatorics/GraphComponents.v` | matches | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Connectivity/Connected.lean`, `ConnectedComponent` (line 389), `IsBridge` (lines 758-762), 2026-11-12 | components counted by roots, not Mathlib's quotient, as named; the count lemmas are original |
| `theories/Combinatorics/GraphDelete.v` | overstated, reworded | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/DeleteEdges.lean` (`deleteEdges`, `deleteEdges_le`, `deleteEdges_mono`, `edgeFinset_deleteEdges`) and `DegreeSum.lean`, 2026-11-12 | Mathlib deletes a set of edges, here one; Mathlib states no degree or dart count after deletion. Both now named in header and ledger |
| `theories/Combinatorics/GraphReach.v` | wrong result or page | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Connectivity/Connected.lean` (`Reachable`, line 51; `reachable_deleteEdges_iff_exists_walk`, 775; `Reachable.reachable_deleteEdges_of_not_isBridge`, 862) and `Acyclic.lean`, 2026-11-12 | cited `Acyclic` for the deletion statements, which are in `Connected`; fixed, and decidability by induction on edges named as original |
| `theories/Combinatorics/GraphTrails.v` | wrong result or page | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Paths.lean` (`IsTrail`, line 66) and `Trails.lean` (`IsEulerian`, line 62); agda-unimath at `75518656`, `graph-theory/eulerian-circuits-undirected-graphs`, 2026-11-12 | `IsTrail` is in `Paths`, not `Trails`; fixed in header and ledger |
| `theories/Combinatorics/GraphWalkSplice.v` | wrong result or page | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Walk/Decomp.lean` (`takeUntil`, `dropUntil`, `take_spec`, lines 34-103) and `Walk/Operations.lean` (`snd_mem_support_of_mem_edges`, line 497), 2026-11-12 | cited `Trails`; the on-walk lemma is in `Walk.Operations`; fixed, and splicing named as having no Mathlib statement |
| `theories/Combinatorics/GraphWalks.v` | matches | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/Trails.lean`, `IsTrail.even_countP_edges_iff` (line 51), 2026-11-12 | proved for every walk, not only trails, with the parity as an `xorb`; the list representation named |
| `theories/Combinatorics/SimpleGraph.v` | matches | Mathlib at `56a0058`, `Combinatorics/SimpleGraph/DegreeSum.lean`, `sum_degrees_eq_twice_card_edges` (line 101), 2026-11-12 | edges counted over `i < j`, as named |
| `theories/Combinatorics/Hall.v` | matches | Mathlib at `56a0058`, `Combinatorics/Hall/Finite.lean`, `Finset.all_card_le_biUnion_card_iff_existsInjective'` (lines 242-245), 2026-11-12 | sets as `Fin k -> Bool` over `Fin m`, and the proof route, named |
| `theories/Combinatorics/HallCondition.v` | matches | Mathlib at `56a0058`, `Combinatorics/Hall/Finite.lean`, lines 242-245, 2026-11-12 | the representation named |
| `theories/Combinatorics/HallRemove.v` | matches | Mathlib at `56a0058`, `Combinatorics/Hall/Finite.lean` (`hall_cond_of_erase`, `hall_hard_inductive_step_A`, `_B`), 2026-11-12 | cites Mathlib to contrast the proof route; the lemma is original |
| `theories/Combinatorics/Ramsey.v` | matches | agda-unimath at `75518656`, `univalent-combinatorics/ramsey-theory` (proofs commented out, lines 52-76); Mathlib at `56a0058`, searched for a finite Ramsey theorem, 2026-11-12 | cites no work for its statements; both absence claims hold; the bound `R(s+1, t+1) ≤ C(s+t, s)` is what is proved |
| `theories/Combinatorics/RamseyFive.v` | matches | none (a textbook example), 2026-11-12 | cites no work; `ramsey_three_three_sharp` proves the header's claim |
| `theories/Combinatorics/FinArgmax.v` | matches | none, 2026-11-12 | cites no work; the header's claims are `fin_argmax_by`, `argmax_merely_by`, `leq_dich` |
| `theories/Combinatorics/FinArith.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/StandardFiniteSets.v`, `weqfromcoprodofstn` (line 764), `weqstnsum1` (1352), `weqfromprodofstn` (1414), 2026-11-12 | `Fin n.+1` as `Fin n + Unit`, as the header says; the summands in another order |
| `theories/Combinatorics/FinInjective.v` | differs, says so | Mathlib at `56a0058`, `Data/Fintype/Card.lean`, `Finite.injective_iff_bijective` (line 342), 2026-11-12 | one direction, for `Fin n` only, as the header states |
| `theories/Combinatorics/FinSearch.v` | overstated, reworded | none, 2026-11-12 | cites no work; "the index found is the least" is neither stated nor proved; header and ledger now say so |
| `theories/Combinatorics/FinSubsets.v` | matches | Mathlib at `56a0058`, `Data/Finset/Card.lean`, `card_le_card` (line 66), `card_union_add_card_inter` (572), `one_lt_card` (748), 2026-11-12 | both directions of `one_lt_card` (`two_le_subset_size`, `two_members`) |
| `theories/Combinatorics/FinSubsetsCard.v` | matches | Mathlib at `56a0058`, `Algebra/BigOperators/Group/Finset/Basic.lean`, `Finset.card_eq_sum_ones` (line 990), 2026-11-12 | for a Boolean subset, as the header says |
| `theories/Combinatorics/FinSumPermute.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/Fin.v`, `fin_equiv_hfiber` (line 260), `nat_eq_fin_equiv` (358), 2026-11-12 | |
| `theories/Combinatorics/FiniteSum.v` | matches | Mathlib at `56a0058`, `Algebra/BigOperators/Group/Finset/Defs.lean` (`prod_equiv`, `map_prod`), `Finset/Basic.lean` (`prod_const`, `prod_mul_distrib`), `Finset/Sigma.lean` (`prod_comm`), additive forms; Coq-HoTT at `fd312335`, `Truncations/Constant.v` (`merely_rec_hset`), 2026-11-12 | |
| `theories/Combinatorics/FiniteSumRing.v` | overstated, reworded | Mathlib at `56a0058`, `Algebra/BigOperators/Ring/Finset.lean` (`mul_sum`, `sum_mul`), `Finset/Defs.lean` (`prod_inv_distrib`, `prod_div_distrib`), `Algebra/Order/BigOperators/Group/Finset.lean` (`prod_le_prod`, `one_le_prod`, `single_le_prod`, `prod_eq_one_iff_of_one_le`), 2026-11-12 | said each law holds for `fsum`; the difference of sums is `sum_fin_minus` only; header and ledger now say so |
| `theories/Combinatorics/FiniteSumTypes.v` | matches | Mathlib at `56a0058`, `Finset/Defs.lean` (`Fintype.prod_equiv`, line 741), `Data/Fintype/BigOperators.lean` (`Fintype.prod_sum_type`, 265; `prod_prod_type`, 273; `prod_bool`), `Finset/Basic.lean` (`mul_prod_erase`, 773), 2026-11-12 | the erased term as replaced by 0, as the header says |
| `theories/Combinatorics/ListConcat.v` | overstated, reworded | Rocq Stdlib 9.1.0, `Lists/List.v` (`concat_app`, `concat_map`, `flat_map_concat_map`, `in_flat_map`); Mathlib at `56a0058`, `Data/List/Flatten.lean`, 2026-11-12 | claimed a `length` law, which the file lacks; Mathlib's `List.join` is `List.flatten` at the pin; membership is one direction of `in_flat_map`; header fixed |
| `theories/Combinatorics/ListMap2.v` | wrong result or page | Rocq Stdlib 9.1.0, `Lists/List.v` (no `map2`), `Vectors/VectorSpec.v` (`nth_map2`, `map2_ext`), 2026-11-12 | cited Stdlib's `map2` lemmas on lists, which do not exist; header now says original |
| `theories/Combinatorics/ListNoDup.v` | overstated, reworded | Rocq Stdlib 9.1.0, `Lists/List.v` (`NoDup`, `NoDup_cons_iff`, line 2588), `Sorting/Permutation.v` (`Permutation_NoDup`, 515), 2026-11-12 | claimed decidability, not proved; the module is `Sorting.Permutation`, not `Lists.Permutation`; header fixed |
| `theories/Combinatorics/ListSum.v` | matches | Mathlib at `56a0058`, `Algebra/BigOperators/Group/List/Defs.lean` (`prod_append`), `Data/Fintype/BigOperators.lean` (`Fin.prod_univ_eq_prod_range`, line 226), `Finset/Defs.lean` (`map_prod`), 2026-11-12 | |
| `theories/Combinatorics/ListSumMap.v` | wrong result or page | Mathlib at `56a0058`, `Algebra/BigOperators/Group/List/Basic.lean` (`prod_map_mul`), `List/Defs.lean` (`prod_replicate`), `Algebra/BigOperators/Ring/List.lean` (`sum_map_mul_left`), `Algebra/Order/BigOperators/Group/List.lean` (`prod_le_prod`, `one_le_prod_of_one_le`, `single_le_prod`, `prod_le_pow_length`), 2026-11-12 | `List.sum_const` does not exist at the pin, now `List.sum_replicate` with `List.map_const'`; `List.sum_le_card_nsmul` a deprecated alias, now `List.sum_le_length_nsmul`; header and ledger fixed |
| `theories/Combinatorics/Permutation.v` | wrong result or page | Rocq Stdlib 9.1.0, `Sorting/Permutation.v`, lines 54-280, 627, 2026-11-12 | the module is `Sorting.Permutation`, not `Lists.Permutation`; `perm_cons_app` is `Permutation_cons_app` at a reflexive hypothesis; header, ledger and map row fixed |
| `theories/Combinatorics/PermutationCons.v` | wrong result or page | Rocq Stdlib 9.1.0, `Sorting/Permutation.v` (`Permutation_cons_app`, line 217), `Lists/List.v` (`in_split`, 328), 2026-11-12 | `Permutation_cons_app` is in `Sorting.Permutation`, `in_split` in `Lists.List`; header fixed |
| `theories/Algebra/CRingNormal.v` | overstated, reworded | Rocq Stdlib 9.1.0, `setoid_ring/Ring_polynom.v`, `Pol` (lines 110-127), 2026-11-12 | said two expressions equal as polynomials have the same normal form; neither this file nor `CRingTactic` proves it, only soundness (`cnormalize_sound`, `cnorm_sound`); header reworded. The Horner-form comparison with Stdlib holds |
| `theories/Analysis/RealsUncountable.v` | matches | agda-unimath at `75518656`, `set-theory/uncountable-sets` and `set-theory/countable-sets` (lines 86-91), 2026-11-12 | `IsUncountable` is `~ IsCountable` on types rather than sets; `IsCountable` the same mere surjection from `nat` onto `maybe X` |
| `theories/Combinatorics/Binomial.v` | matches | Mathlib at `56a0058`, `Data/Nat/Choose/Sum.lean`, `add_pow` (line 76), `sum_range_choose` (line 94), 2026-11-12 | coefficient on the left; the row sum stated in `A` as `npow (one + one) n` |
| `theories/Combinatorics/Counting.v` | wrong result or page | Mathlib at `56a0058`, `Data/Fintype/BigOperators.lean`, `card_sigma` (line 160), `card_eq_sum_ones` (line 45); `Algebra/BigOperators/Group/Finset/Piecewise.lean`, `card_filter` (line 278), 2026-11-12 | the indicator sum over a decidable subset has the shape of `Finset.card_filter`, not `card_eq_sum_ones`; header and ledger now cite `card_filter`, and `card_sigma` with index `Fin n` |
| `theories/Combinatorics/InfinitelyOften.v` | matches | none, 2026-11-12 | cites no work; the header's claims are its statements |
| `theories/Combinatorics/MonomialSort.v` | overstated, reworded | none, 2026-11-12 | cites no work; "monomials equal up to commutativity sort to the same list" is not proved, and `mono_eqb` has only soundness (`mono_eqb_eq`); header reworded |
| `theories/Combinatorics/NatDouble.v` | matches | Coq-HoTT at `fd312335`, `Classes/implementations/binary_naturals.v`, `Double` (line 38), 2026-11-12 | the same recursion |
| `theories/Combinatorics/NatNormalize.v` | overstated, reworded | none, 2026-11-12 | cites no work; said `nat_norm` proves every identity of commutative semirings, an informal argument: only soundness (`nx_norm_sound`) is proved; header reworded |
| `theories/Combinatorics/NatPow.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/Nat/Core.v`, `nat_pow_*` (lines 1485-1558), 2026-11-12 | said the kernel has none of these; its `nat_pow_l_monotone` is `nat_pow_le_exp` with the base written `k.+1`; header reworded |
| `theories/Hierarchy/Power.v` | matches | Mathlib at `56a0058`, `Algebra/Group/Monoid.lean` (lines 407-459), `Group/Basic.lean` `mul_pow`, `GroupWithZero/Basic.lean` `zero_pow`, `Order/GroupWithZero/Basic.lean` `pow_nonneg`, `pow_pos`, `Group/Hom/Defs.lean` `map_pow`, 2026-11-12 | statement shapes only; `npow_succ` has the shape of `pow_succ'` and `npow_mul` of `pow_mul'` |
| `theories/Hierarchy/RangeSum.v` | wrong result or page | Mathlib at `56a0058`, `Algebra/BigOperators/`, the `prod_range_*` and `sum_range_*` lemmas, 2026-11-12 | called its laws Mathlib's `Finset.sum_range_*`; only the recursion, the shift and the split are range lemmas (`prod_range_succ`, `prod_range_succ'`, `prod_range_add`), the rest general Finset laws; header and ledger reworded |
| `theories/Reals/Pow.v` | overstated, reworded | Rocq Stdlib 9.1.0, `Reals/Rfunctions.v` (lines 70-483), 2026-11-12 | said the lemmas carry Stdlib's names where one exists; `pow_0`, `pow_plus`, `pow_1_l`, `pow_mult_distrib`, `pow_abs` are Stdlib's `pow_O`, `pow_add`, `pow1`, `Rpow_mult_distr`, `RPow_abs` (the last with sides swapped), and `pow_mult` swaps the iterated exponents; header and ledger list each |
| `theories/Reals/Sum.v` | matches | Rocq Stdlib 9.1.0, `Reals/PartSum.v` (lines 110-365), 2026-11-12 | `sum_f_R0 f N` is `sum_range f (S N)` |
| `theories/Algebra/CRingNormalComplete.v` | matches | none | original; cites no numbered result |
| `theories/Algebra/CRingPolyMul.v` | matches | none | original; cites no numbered result |
| `theories/Algebra/CRingTermOrder.v` | matches | none | original; cites no numbered result |
| `theories/Algebra/CRingZperm.v` | matches | none | original; cites no numbered result |
| `theories/Combinatorics/MonomialOrder.v` | matches | none | original; cites no numbered result |
| `theories/Combinatorics/NatNormalComplete.v` | matches | none | original; cites no numbered result |
| `theories/Combinatorics/CantorStable.v` | matches | agda-unimath at `75518656`, `foundation/cantors-theorem.lagda.md`, "Alternative statements", its second and third subsections (lines 131-199), 2026-11-13 | the six cited names, upstream's statements, a subtype a map to the propositions of the kind |
| `theories/Combinatorics/CountableEmbed.v` | differs, says so | agda-unimath at `75518656`, `set-theory/countable-sets.lagda.md`, lines 115-303 and 593-599, 2026-11-13 | `is-countable'` and its two directions, and `exists-emb-ℕ-countable-discrete-Set`, for any type where upstream has sets, as named |
| `theories/Combinatorics/FiniteSelfMap.v` | differs, says so | Mathlib at `56a0058`, `Data/Fintype/Card.lean`, lines 320-350, 2026-11-13 | the five cited theorems, with Mathlib's surjective and bijective conclusions read as an equivalence, as named |
| `theories/Combinatorics/SchroederBernsteinWLPO.v` | matches | agda-unimath at `75518656`, `foundation/cantor-schroder-bernstein-decidable-embeddings.lagda.md`, lines 290-318, 2026-11-13 | `schroeder_bernstein_wlpo` is `Cantor-Schröder-Bernstein-WLPO`, a decidable embedding being an embedding with decidable fibers; the lemmas' differences are named |
