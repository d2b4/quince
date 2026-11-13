# Citation sweep, section 2: Numbers

The sweep's verdicts for the files of section 2 of the concept map
([../../concept-map/02-numbers.md](../../concept-map/02-numbers.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

Batch 115 (2026-11-11) swept the 19 files outside `theories/Numbers/`
that this section's map file names. None cites a numbered result of a
work; the check read the upstream modules and declarations their
headers and ledger rows name, at the ledger's pins: Coq-HoTT at
`fd312335`, UniMath at `5ed6c6b7`, Mathlib at `56a00585`, and Rocq
Stdlib 9.1.0's `Reals`. Batch 118 (2026-11-12) swept the 32 files under `theories/Numbers/`
that cite the HoTT Book's chapter 11: the 22 `Cuts*` files,
`ApproxIVT`, `ApproxIVTSteps`, `ConstructiveReals`, `OfQConstructive`
and the six `Premetric*` files, against the library's PDF of the first
edition, rendered, and Coq-HoTT at `fd312335`. Batch 121 (2026-11-12) swept the other 44 files under
`theories/Numbers/`, which cite upstream modules and declarations, not
numbered results, at the ledger's pins: Coq-HoTT at `fd312335`, UniMath
at `5ed6c6b7`, agda-unimath at `75518656`, Mathlib at `56a00585` and
Rocq Stdlib 9.1.0. Section 2's files are all swept. Batch 191
(2026-11-13) swept the four that landed after it, citing the HoTT Book.

## Candidates

Batch 98:

- HoTT Book, first edition, section 11.2, p. 381: Theorem 11.2.12, every
  Cauchy approximation in `R_d` has a limit; section 2, Numbers. Sort:
  present, Numbers/CutsConstructiveReals (`islimit_cut_lim`).

The HoTT Book, first edition, section 11.2 (batch 109):

- Corollary 11.2.16, p. 383: the Dedekind reals are Dedekind complete,
  every real-valued Dedekind cut is the cut of a unique real; section 2,
  Reals, constructed. Sort: row (Reals, constructive (c3)) added.

Coq-HoTT at `fd312335` and Rocq Stdlib 9.1.0, `Reals/Raxioms.v` (batch 115):

- Coq-HoTT `Classes.theory.integers`, `from_int_stmt`, line 135: a
  statement about one model of the integers transports to any other,
  under Univalence; section 2, Integers. Sort: dropped, a trivial restatement of `Algebra/Integers`' `equiv_integers` under univalence.
- Stdlib `Raxioms.v`, `archimed`, line 364: an integer part `up r` with
  `IZR (up r) > r` and `IZR (up r) - r <= 1`, for every real; section 2,
  Reals, axiomatic. Sort: row (Reals, axiomatic (b)) added.

The HoTT Book, first edition, sections 11.2 and 11.3 and the chapter 11
exercises (batch 118):

- Remark 11.2.5, p. 380: a real is invertible exactly when it is merely
  invertible; section 2, Reals, constructive. Sort: dropped, a remark; an inverse is unique, so being invertible is a proposition.
- Corollary 11.2.13, p. 382: a Cauchy sequence of Dedekind reals with
  the condition (11.2.9) has a limit; section 2, Reals, constructive (c). Sort: row (Reals, constructive (c2)) added.
- Theorem 11.2.14, p. 382: every archimedean ordered field admissible
  for Ω is a subfield of the Dedekind reals; section 2, Reals,
  constructive. Sort: row (Reals, constructive (c4)) added.
- Lemma 11.2.15, p. 383: the Dedekind completion of a field admissible
  for Ω is admissible; section 2, Reals, constructive. Sort: in row (Reals, constructive (c4)).
- Definition 11.3.2, p. 385, and Theorem 11.3.16, p. 392: the Cauchy
  reals as a higher inductive-inductive type, with the closeness `≈`;
  section 2, Reals, constructive. Sort: dropped, out of scope: the Cauchy reals are a higher inductive-inductive type, which Rocq cannot define.
- Theorem 11.3.47, p. 401: a Cauchy real is invertible exactly when it
  is apart from zero; section 2, Reals, constructive. Sort: dropped, out of scope: a theorem about the Cauchy reals, a higher inductive-inductive type.
- Theorem 11.3.50, p. 401: the Cauchy reals embed into every Cauchy
  complete archimedean ordered field; section 2, Reals, constructive (a). Sort: dropped, out of scope: a theorem about the Cauchy reals, a higher inductive-inductive type.
- Exercise 11.12, p. 424: a finite pointwise cover of `(a, b)` has a
  Lebesgue number; section 2, Reals, constructive (d). Sort: row (Reals, constructive (d3)) added.

Batch 121, from the upstream modules its files cite (Coq-HoTT at
`fd312335` unless named):

- `binary_naturals`, `binary_preserving` (296), `binnat_toR_unique` (451),
  `binnat_naturals` (461): `binary` a semiring map, every semiring map
  from `binnat` the canonical one, `binnat` a model of `Naturals`;
  Binary naturals. Sort: present, `Algebra/BinNatInitial` (`isringhom_of_binnat`, `of_binnat_unique`, `of_binnat_unique_hom`).
- `binary_naturals`, `pred_succ_minus` (671): `Pred (Succ m ∸ n) = m ∸ n`;
  Binary naturals. Sort: dropped, a one-line law of truncated subtraction, which `Numbers/BinNatSub`'s `binnat_of_nat_sub` carries from `nat`.
- `natpair_integers`, `Z_to_ring_unique` (906): every ring map from the
  integers is the canonical one; Integers. Sort: present, `Algebra/Integers` (`to_ring_unique`).
- `natpair_integers`, `Zle_cast_embedding` (548), `Z_full_pseudo_srorder`
  (844): the naturals' order embedding and the full pseudo semiring
  order of the integers; Integers. Sort: row (Integers (b)) added.
- `peano_naturals`, `S_strict_embedding` (596), `lt_strong_cotrans`
  (516), `nat_cut_minus_spec` (703): the successor a strict order
  embedding, strong cotransitivity of `<`, truncated subtraction's
  `CutMinusSpec`; Integers. Sort: dropped, laws of the kernel's `nat`: `Core.lt_succ`, and cotransitivity and truncated subtraction from decidable trichotomy.
- UniMath at `5ed6c6b7`, `Combinatorics/MetricTree.v`, `tree_deceq` (32),
  `tree_isaset` (39), `tree_induction` (46): a metric tree has decidable
  equality, is a set, and has induction outward from a point; section 2's
  `NatTree`. Sort: present, `Combinatorics/MetricTree` (`tree_decidable_paths`, `tree_ishset`, `tree_induction`).
- agda-unimath at `75518656`, `set-theory/countable-sets`,
  `is-countable-ℕ×ℕ` (486), `is-countable-Fin-Set` (501),
  `is-countable-decidable-subset-is-countable` (516); `CountableNumbers`. Sort: present, `Combinatorics/Countable` (`countable_nat_prod_nat`, `countable_fin`, `countable_decidable_subtype`).
- `field_of_fractions`, `Frac_inject` (32), `nonzero_num` (134), `lift`
  and `lift_respects` (206-213): the ring embeds in its fractions, a
  fraction is nonzero exactly when its numerator is, an injective
  semiring map carries fractions; Rationals (b). Sort: row (Rationals (b2)) added.
- `field_of_fractions`, `mult_num_den` (469), `recip_den_num` (479),
  `inject_injective` (499): `q = num q / den q`, `/q = den q / num q`,
  the integers inject; Rationals (b). Sort: in row (Rationals (b2)).
- `Classes.theory.rationals`, `Qmeet_plus_l` (282), `pos_gt_both` (442),
  `Qpos_neg_le` (554): `meet (a + b) (a + c) = a + meet b c`, a split of
  a positive rational above two bounds, `-a ≤ a` on `Q+`; Rationals (c). Sort: row (Rationals (c2)) added, without `Qpos_neg_le`, `-a ≤ a` for `0 < a`, a trivial restatement.
- `Classes.theory.rationals`, `pos_recip_through_plus` (177),
  `Qpos_sum_eq_join_meet` (234), `Qpos_enumerable` (606); Rationals (c). Sort: in row (Rationals (c2)), `Qpos_sum_eq_join_meet`; dropped `pos_recip_through_plus`, a field identity, and `Qpos_enumerable`, which `Numbers/CountableNumbers`' `countable_Q` with `Combinatorics/Countable`'s `countable_decidable_subtype` gives.
- `Analysis/Locator.v`, `equiv_locator_locator'` (162), `locator_left`
  and `locator_second` (86, 95), `all_reals_locators` (68): locators as
  Boolean tests, two locators of a rational, every real located under
  excluded middle; Reals, constructive (e). Sort: present, `Numbers/Locator` (`equiv_locator_bool`, `locator_of_Q`, `locator_of_Q_upper`, `locator_lem`).
- `Analysis/Locator.v`, `locator_recip` (635), `locator_meet` (715),
  `locator_join` (725), `locator_minus` (537); Reals, constructive (e). Sort: present, `Numbers/LocatorArith` (`locator_recip`, `locator_meet`, `locator_join`; `locator_neg` with `locator_plus` for `locator_minus`).

The HoTT Book, first edition, p. 424, read for `ApproxIVTUnit` (batch 191):

- Exercise 11.12, p. 424: a finite pointwise cover of `(a, b)` by rational intervals `(qᵢ, rᵢ)` has a Lebesgue number `ε : Q₊`; section 2, Reals, constructive. Sort: in row (Reals, constructive (d3)).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Numbers/Locator.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 250 names the field and `Bool` locator |
| `theories/Numbers/LocatorArith.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 252 names the changes; `locator_times` a separate row |
| `theories/Numbers/CutsField.v` | overstated, reworded | HoTT Book, first edition, Definition 11.2.7 and Theorem 11.2.8, p. 381, rendered 2026-11-08 | the header called it the Book's statement, which is constructive; this is the classical form under `ExcludedMiddle` and Univalence |
| `theories/Numbers/LinarithSound.v` | matches | none | cites Stdlib `Lra`'s design in outline, no numbered result |
| `theories/Numbers/LinarithPolyCheck.v` | matches | none | cites no work |
| `theories/Numbers/LinarithTests.v` | matches | none | cites no work; restates this library's lemmas |
| `theories/Hierarchy/CompleteField.v` | wrong result or page | the HoTT Book, first edition, section 11.2, Theorem 11.2.12, p. 381, and Corollary 11.2.16, p. 383, library PDF, rendered 2026-11-11 | called its least-upper-bound completeness the Book's section 11.2, which proves Cauchy and Dedekind completeness instead; header and note 141 now name the Stdlib's `Raxioms.completeness` |
| `theories/Algebra/BinNatInitial.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.implementations.binary_naturals`, section naturals (the six names, `IsSemiCRing` at line 366, `f_suc` at 372), 2026-11-11 | the semiring targets, the map by addition, initiality as uniqueness are named |
| `theories/Algebra/IntInitial.v` | differs, says so | Coq-HoTT at `fd312335`, `Algebra.Rings.Z` (the five names); Mathlib at `56a00585`, `Data.Int.Cast.Lemmas` (`eq_intCast`, line 338), 2026-11-11 | initiality among `IsRingHom` maps, not in a wild category, is named |
| `theories/Algebra/Integers.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.interfaces.integers` (lines 7-16), `Classes.theory.integers` (the fifteen names, `from_int_stmt` at 135), 2026-11-11 | upstream's targets are commutative rings and its maps `IsSemiRingPreserving`; both named, and `from_int_stmt` named as not ported |
| `theories/Algebra/IntegersAbs.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.interfaces.integers` (`IntAbs`, line 22), `Classes.theory.int_abs` (the fourteen names), 2026-11-11 | upstream's class of choices against one definition is named |
| `theories/Algebra/IntegersInduction.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.orders.integers` (`induction`, `induction_nonneg`, the instance `Biinduction Z` at line 69), `Classes.orders.nat_int` (three names), 2026-11-11 | the proofs by `± of_nat n` and the model of the integers are named |
| `theories/Algebra/IntegersOrder.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.orders.integers`, `nat_int`, `naturals` (the eleven names), 2026-11-11 | the decomposition proofs and where `orders.naturals` went are named |
| `theories/Algebra/RationalsInterface.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.interfaces.rationals` (both names); `Classes.theory.integers` for the pattern, no `to_field_unique` upstream, 2026-11-11 | the decidable-field targets and `IsOrderedField` are named |
| `theories/Algebra/RationalsInterfaceOrder.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.interfaces.round` (`RoundUpStrict`, line 9, over `IsSemiCRing`), `Classes.theory.rationals` (four names), 2026-11-11 | `RoundUpStrict` for any ordered ring and the lemmas left to section 12 are named |
| `theories/Algebra/RationalsToField.v` | wrong result or page | Coq-HoTT at `fd312335`, `Classes.interfaces.rationals` (three names), `Classes.interfaces.abstract_algebra` (`FieldCharacteristic`, line 170), 2026-11-11 | `FieldCharacteristic` was cited from `canonical_names`, which only uses it; header and ledger row now name `abstract_algebra` |
| `theories/Combinatorics/BoundedSearch.v` | differs, says so | UniMath at `5ed6c6b7`, `Combinatorics/BoundedSearch.v` (Auke Booij, Nov. 2017; `minimal` and `isapropminimal`, lines 21-27, by `impred_isaprop`); Coq-HoTT `Misc/BoundedSearch.v` exists, 2026-11-11 | the truncated minimality, avoiding function extensionality, is named |
| `theories/Hierarchy/ListPairs.v` | matches | none | original; cites no work |
| `theories/Hierarchy/OrderedField.v` | wrong result or page | Mathlib at `56a00585`: `Order.Defs.PartialOrder` lines 89-93, `Data.Nat.Cast.Order.Ring` line 30, `Data.Nat.Cast.Order.Basic` line 46, `Algebra.Order.Group.Unbundled.Basic` line 600, `Algebra.Order.GroupWithZero.Basic` line 836, 2026-11-11 | the header cited `Order.Basic` (aliases only), `Algebra.Order.Ring.Lemmas` (absent at the pin) and `Algebra.Order.Field.Basic`; reworded to the declaring modules, and `sub_pos`, `inv_pos` named as equivalences there |
| `theories/Reals/Axioms.v` | overstated, reworded | Rocq Stdlib 9.1.0, `Reals/Raxioms.v`, every declaration, 2026-11-11 | "under Stdlib's name and statement": two associativities reversed, `Rinv_l` in `Rinv_r`'s form, `archimed` as `archimedes`, `Rlt_asym` elsewhere, no `Rrepr` lemmas; header, ledger note 47 and map row reworded; no remainder, `Analysis/NatRound` has the floor on non-negatives |
| `theories/Reals/Completeness.v` | differs, says so | Rocq Stdlib 9.1.0, `Reals/Raxioms.v` (`is_upper_bound`, `bound`, `is_lub`, `completeness`), 2026-11-11 | the `HProp` predicates and truncated hypotheses are named |
| `theories/Reals/Derived.v` | matches | none | original; cites no work |
| `theories/Reals/Inequalities.v` | matches | Rocq Stdlib 9.1.0, `Reals/RIneq.v`, the 24 names shared, 2026-11-11 | each shared name has Stdlib's statement up to binders and `Empty` for `False` |
| `theories/Reals/Model.v` | matches | none | original; cites no work |
| `theories/Reals/Order.v` | matches | none | original; cites no work |
| `theories/Reals/Ring.v` | matches | none | uses Stdlib's ring and field tactic modules; cites no result |
| `theories/Numbers/Cuts.v` | matches | HoTT Book, first edition (current online build), library PDF, Definition 11.2.1, pp. 377-378, rendered 2026-11-12 | clauses (i)-(iv); the universe bump is the Book's option (i), p. 377 |
| `theories/Numbers/CutsAdd.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, section 11.2.1, p. 378, rendered 2026-11-12 | negation as `U_x(-q)`, equivalent to the Book's, now named; page added |
| `theories/Numbers/CutsAddLaws.v` | matches | HoTT Book, first edition (current online build), library PDF, section 11.2.1, p. 378, rendered 2026-11-12 | the Book's abelian group, stated without proof |
| `theories/Numbers/CutsApart.v` | matches | HoTT Book, first edition (current online build), library PDF, (11.2.3) and the apartness, p. 379, Definition 11.2.7, p. 380, rendered 2026-11-12 | tightness is extra and not attributed to the Book |
| `theories/Numbers/CutsApartRing.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, Theorem 11.2.4 and its proof, p. 380, rendered 2026-11-12 | `0 < x y` gives `x # 0`, more general than the Book's `x y = 1`; named |
| `theories/Numbers/CutsApprox.v` | wrong result or page | HoTT Book, first edition (current online build), library PDF, section 11.2, pp. 377-383, rendered 2026-11-12 | cited "the Book's approximation lemma", which does not exist; now the library's own statement, after the p. 379 remark on intervals |
| `theories/Numbers/CutsBox.v` | matches | HoTT Book, first edition (current online build), library PDF, section 11.2.1, the product, pp. 378-379, rendered 2026-11-12 | the corner products are the Book's `min`/`max` form |
| `theories/Numbers/CutsBoxDecide.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, section 11.2.1, p. 378, rendered 2026-11-12 | the Book neither states nor proves the product located; header reworded |
| `theories/Numbers/CutsComplete.v` | wrong result or page | HoTT Book, first edition (current online build), library PDF, Corollary 11.2.16, p. 383, remark (iii), p. 377, rendered 2026-11-12 | the least upper bound under `ExcludedMiddle` is not a Book result; header, note 32 and row (e) name Corollary 11.2.16 as the Book's different completeness |
| `theories/Numbers/CutsConstructiveField.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, Theorem 11.2.4, Definition 11.2.7, Theorem 11.2.8, pp. 380-381, rendered 2026-11-12 | Theorem 11.2.8 less its Archimedean clause; pointer moved from `cut_archimedean` to `iscofarchimedean_cut` |
| `theories/Numbers/CutsConstructiveReals.v` | matches | HoTT Book, first edition (current online build), library PDF, Theorem 11.2.6, p. 380, Definition 11.2.10 and Theorem 11.2.12, p. 381, rendered 2026-11-12 | the limit's predicates are the Book's; the proof route is named |
| `theories/Numbers/CutsInv.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, Theorem 11.2.4 and its proof, p. 380, rendered 2026-11-12 | "field structure (section 11.2)": now the reciprocal of the proof, restated, positive case only; note 29 reworded |
| `theories/Numbers/CutsInvLaw.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, Theorem 11.2.4, p. 380, rendered 2026-11-12 | one case of one half of Theorem 11.2.4, now said; the theorem is CutsConstructiveField's |
| `theories/Numbers/CutsMinMax.v` | matches | HoTT Book, first edition (current online build), library PDF, Definition 11.2.7 (iii), p. 380, rendered 2026-11-12 | the lattice clause only, as cited |
| `theories/Numbers/CutsModel.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, remark (iii), p. 377, Theorems 11.2.8 and 11.2.12, Corollary 11.2.16, rendered 2026-11-12 | section 11.2 states no classical model; header and note 143 reworded |
| `theories/Numbers/CutsMult.v` | matches | HoTT Book, first edition (current online build), library PDF, section 11.2.1, pp. 378-379, rendered 2026-11-12 | the Book's product formula |
| `theories/Numbers/CutsMultLaws.v` | matches | HoTT Book, first edition (current online build), library PDF, section 11.2.1, p. 379, rendered 2026-11-12 | the Book's commutative ring, stated without proof |
| `theories/Numbers/CutsOrder.v` | matches | HoTT Book, first edition (current online build), library PDF, section 11.2.1 and (11.2.3), p. 379, rendered 2026-11-12 | the Book's orders and weak linearity |
| `theories/Numbers/CutsOrderAlg.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, Definition 11.2.7 (vi), Theorem 11.2.6, p. 380, Theorem 11.2.8, p. 381, rendered 2026-11-12 | forward directions and positive-cone forms only; the Archimedean bound by a natural, not Theorem 11.2.6; header and ledger row reworded |
| `theories/Numbers/CutsRationals.v` | matches | HoTT Book, first edition (current online build), library PDF, Lemma 11.2.2, p. 379, rendered 2026-11-12 | both halves |
| `theories/Numbers/CutsRing.v` | matches | HoTT Book, first edition (current online build), library PDF, p. 379, rendered 2026-11-12 | cites no numbered result |
| `theories/Numbers/CutsSep.v` | matches | none | cites no work |
| `theories/Numbers/ApproxIVT.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, Exercise 11.13, p. 424, rendered 2026-11-12 | "follows the Book's hint": the hint is a piecewise linear map, the file walks a partition; the domain `F → F` on `[a, b]` named; remainder row (d2) |
| `theories/Numbers/ApproxIVTSteps.v` | overstated, reworded | HoTT Book, first edition (current online build), library PDF, Exercise 11.13, p. 424, rendered 2026-11-12 | the hint misquoted as a finite partition; reworded |
| `theories/Numbers/ConstructiveReals.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, Definition 11.2.7, p. 380, p. 381, section 11.3.4, p. 401, rendered 2026-11-12 | the field has Coq-HoTT's axioms, not Definition 11.2.7's list, now named; remainder row (a2) |
| `theories/Numbers/OfQConstructive.v` | matches | HoTT Book, first edition (current online build), library PDF, p. 381, rendered 2026-11-12 | the canonical embedding of `Q` |
| `theories/Numbers/Premetric.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes/theory/premetric.v`, lines 24-104 and 954-1008; HoTT Book, first edition (current online build), library PDF, p. 385, 2026-11-12 | nine renames now listed; the Book defines the notions only for the Cauchy reals |
| `theories/Numbers/PremetricInterval.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes/theory/premetric.v`, lines 623-686, 2026-11-12 | the subset generalisation and `interval_restrict_in` named |
| `theories/Numbers/PremetricMaps.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes/theory/premetric.v`, lines 273-442 and 1010-1028, 2026-11-12 | statements match; the Book's section 11.3 has no uniform or continuous maps, now said |
| `theories/Numbers/PremetricPairs.v` | wrong result or page | Coq-HoTT at `fd312335`, `Classes/theory/premetric.v`, lines 293-621, 2026-11-12 | `map2` cited in section map2, defined before section closeness; fixed, a rename added |
| `theories/Numbers/PremetricQ.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes/theory/premetric.v`, line 26 and lines 688-800, 2026-11-12 | `Q_triangular_one` and `Qclose_separating_not_lt` are proof steps here, now said |
| `theories/Numbers/PremetricQOps.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes/theory/premetric.v`, lines 688-952, `rationals.v` lines 521 and 559-563, 2026-11-12 | upstream's `_l`/`_r` are Quince's `_r`/`_l`, now named |
| `theories/Numbers/BinNat.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.implementations.binary_naturals`, sections basics, binary_equiv, semiring_struct, decidable (lines 14-145, 472-537), 2026-11-12 | renames, `nat_of_binnat` as the function and set-ness from decidable paths are named |
| `theories/Numbers/BinNatOrder.v` | differs, says so | Coq-HoTT at `fd312335`, `binary_naturals`, sections naturals, other_laws, trichotomy (lines 296-348, 539-590), 2026-11-12 | orders as `IsTotalOrder` and `IsStrictOrder` for `FullPseudoSemiRingOrder`, the decidable apartness, named |
| `theories/Numbers/BinNatSemiRing.v` | differs, says so | Coq-HoTT at `fd312335`, `binary_naturals`, section semiring_laws (lines 147-292), 2026-11-12 | every upstream law has a counterpart; `IsSemiRing` for `IsSemiCRing` named |
| `theories/Numbers/BinNatSub.v` | overstated, reworded | Coq-HoTT at `fd312335`, `binary_naturals`, section minus (lines 592-749), 2026-11-12 | said the predecessor lemmas serve only `pred_succ_minus`; `pred_double2` serves `binnat_minus_succ`; header now names what is not ported |
| `theories/Numbers/BinIntIter.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/BinInt/Equiv.v`, whole file, 2026-11-12 | mechanical; the renames are named |
| `theories/Numbers/BinIntLoopExp.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/BinInt/LoopExp.v`, lines 1-105, 2026-11-12 | mechanical; the renames are named |
| `theories/Numbers/BinIntLoopExpAdd.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/BinInt/LoopExp.v`, lines 106-198, 2026-11-12 | header right; ledger note 290 gave two Quince names wrong, now corrected |
| `theories/Numbers/Int.v` | wrong result or page | Coq-HoTT at `fd312335`, `Classes.implementations.natpair_integers` (`Z_ring`, `Z_zero_product`), `Classes.theory.integers` (`int_integral_domain`, line 181), 2026-11-12 | the integral domain is upstream's `Classes.theory.integers`, not `natpair_integers`; header and ledger row now say so, with the proof by signs |
| `theories/Numbers/IntOrder.v` | overstated, reworded | Coq-HoTT at `fd312335`, `natpair_integers`, lines 494-856 (`Zle`, `Zlt`, `Zapart`, `Z_full_psorder`, `Z_full_pseudo_srorder`, `Zle_cast_embedding`), 2026-11-12 | the apartness and three unstated upstream instances are now named |
| `theories/Numbers/IntAbs.v` | wrong result or page | Rocq Stdlib 9.1.0, `ZArith/Znat.v` (`Zabs2Nat`), `BinIntDef.v`, `Numbers/Integer/Abstract/ZSgnAbs.v`, 2026-11-12 | cited `Zabs_nat_opp`, which Stdlib 9.1.0 lacks; now `Zabs2Nat.id` and `Z.abs_opp` |
| `theories/Numbers/IntRing.v` | matches | none | original; cites no work |
| `theories/Numbers/IntSign.v` | matches | none | original; cites no work |
| `theories/Numbers/Nat.v` | wrong result or page | Coq-HoTT at `fd312335`, `Classes.implementations.peano_naturals` (712 lines), `Classes.theory.naturals`, `Classes.interfaces.naturals` (`NatDistance`, line 20), `Classes.theory.nat_distance` (`natdistance_cut_minus`, line 39), 2026-11-12 | the distance was cited from `peano_naturals`, which has none; header and ledger row now name its modules |
| `theories/Numbers/NatTree.v` | differs, says so | UniMath at `5ed6c6b7`, `Combinatorics/MetricTree.v` (`nat_tree`, lines 68-102), `MoreFoundations/Nat.v` (`nat_dist`), 2026-11-12 | the distance and the step are named |
| `theories/Numbers/CountableNumbers.v` | differs, says so | agda-unimath at `75518656`, `set-theory/countable-sets.lagda.md` (`is-countable-ℤ`, line 490), 2026-11-12 | the surjection route and the rationals as original are named |
| `theories/Numbers/Rationals.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.implementations.field_of_fractions`, module Frac (lines 6-191), 2026-11-12 | differences named; the account of the respect proofs (`int_eq_of_diff`) and of `Quotient_rec2` corrected |
| `theories/Numbers/RationalsRing.v` | matches | Coq-HoTT at `fd312335`, `field_of_fractions` (ring laws, lines 86-160; `F_ring`, line 347), 2026-11-12 | the proof route is named |
| `theories/Numbers/RationalsField.v` | wrong result or page | Coq-HoTT at `fd312335`, `field_of_fractions`, FracField (lines 395-466), `HIT/quotient.v`, 2026-11-12 | upstream decides paths through `classes_eq_related`, not the kernel's `path_quotient`; header corrected |
| `theories/Numbers/RationalsOrder.v` | matches | Coq-HoTT at `fd312335`, `natpair_integers` (`Zle`, line 502), 2026-11-12 | a pattern citation only |
| `theories/Numbers/RationalsOrderedField.v` | overstated, reworded | none, 2026-11-12 | said "no axiom"; `istightapart_Q` takes Funext, now said |
| `theories/Numbers/RationalsMinMax.v` | overstated, reworded | Rocq Stdlib 9.1.0, `QArith/QArith_base.v` (`Qmult_le_l`, `Qmult_le_r`), `Reals/RIneq.v`, 2026-11-12 | said its names follow Stdlib where one exists; `Q_mult_le_l` and `_r` are not Stdlib's iff lemmas; header names which do |
| `theories/Numbers/RationalsReduce.v` | matches | none | original; cites no work |
| `theories/Numbers/RationalsTactic.v` | matches | none | original; cites no work |
| `theories/Numbers/RationalsArchimedean.v` | matches | none | original; cites no work |
| `theories/Numbers/RationalsConstructive.v` | overstated, reworded | HoTT Book, first edition, library PDF, Definition 11.2.7, p. 380, rendered; `Hierarchy/ConstructiveOrderedField`, 2026-11-12 | said "in the sense of" chapter 11; the class is not shown to match Definition 11.2.7; remainder is Reals, constructive (a2) |
| `theories/Numbers/QAbs.v` | differs, says so | Coq-HoTT at `fd312335`, `Classes.theory.rationals`, lines 22-35 and 291-552 (the 17 names), 2026-11-12 | the abstract `Abs` against one definition is named |
| `theories/Numbers/QPos.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Classes.theory.rationals`, lines 41-275, 2026-11-12 | the ledger row's "`Qpos` through `Qpos_diff_pr`" spanned about 15 lemmas the file lacks; it now lists the ported names |
| `theories/Numbers/QIntervals.v` | matches | none | original; cites no work |
| `theories/Numbers/OfInt.v` | matches | Coq-HoTT at `fd312335`, `Classes.interfaces.integers` (lines 7, 15); Mathlib at `56a00585` (`Int.cast_add`, `Int.cast_mul`, `Int.cast_strictMono`), 2026-11-12 | each named statement has a counterpart |
| `theories/Numbers/OfQ.v` | matches | Coq-HoTT at `fd312335`, `Classes.interfaces.rationals` (lines 11, 25); Mathlib at `56a00585`, `Data/Rat/Cast/CharZero.lean`, `Defs.lean`, 2026-11-12 | each named statement has a counterpart |
| `theories/Numbers/OfQOrder.v` | wrong result or page | Coq-HoTT at `fd312335`, `Classes.orders.fields`, `Classes.theory.rationals`, `Classes.interfaces.archimedean` (`qinc`, line 17); Mathlib at `56a00585`, `Data/Rat/Cast/Order.lean`, 2026-11-12 | neither cited Coq-HoTT module has an order embedding of `Q`; the statement list is now Mathlib's alone; map row (a) too |
| `theories/Numbers/LocatorBounds.v` | differs, says so | Coq-HoTT at `fd312335`, `Analysis/Locator.v` (`lower_bound` 246, `upper_bound` 284, `tight_bound` 300, `archimedean_structure` 514), 2026-11-12 | the enumerations and Sperner's lemma upstream against bounded search here are named |
| `theories/Numbers/LocatorLimit.v` | differs, says so | Coq-HoTT at `fd312335`, `Analysis/Locator.v` (`locator_limit`, line 743), 2026-11-12 | sequences with a modulus upstream against Cauchy approximations named |
| `theories/Numbers/LocatorScale.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Analysis/Locator.v` (`locator_times`, line 712, aborted), 2026-11-12 | credited upstream's statement, which this file does not prove; now groundwork for `LocatorTimes` |
| `theories/Numbers/LocatorTimes.v` | matches | Coq-HoTT at `fd312335`, `Analysis/Locator.v` (`locator_times`, lines 712-713, `Abort`), 2026-11-12 | upstream's statement, which upstream leaves open |
| `theories/Numbers/Linarith.v` | differs, says so | Rocq Stdlib 9.1.0, `micromega/Lra.v`; Mathlib at `56a00585`, `Tactic/Linarith/Frontend.lean`, 2026-11-12 | interface and name only; soundness only, no certificate search, named |
| `theories/Numbers/LinarithAtoms.v` | matches | none | original; cites no work |
| `theories/Numbers/LinarithPoly.v` | matches | none | original; cites only this library's files |
| `theories/Numbers/LinearConstraint.v` | wrong result or page | Rocq Stdlib 9.1.0, `micromega/RingMicromega.v` (`check_normalised_formulas` 604, `checker_nf_sound` 611), `micromega/Fourier.v`, 2026-11-12 | cited `RingMicromega`'s `checker`, which does not exist, and `Fourier`, a five-line alias of `lra`; header, ledger row and map row (c) corrected |
| `theories/Numbers/LinearForm.v` | differs, says so | Rocq Stdlib 9.1.0, `micromega/EnvRing.v` (`Pol`, line 65), `RingMicromega.v`, 2026-11-12 | linear forms over `Q` against general polynomials, named |
| `theories/Numbers/LinearTerm.v` | wrong result or page | Rocq Stdlib 9.1.0, `micromega/EnvRing.v` (`PExpr` 24, `Pol` 65, `norm_aux_spec` 1093), 2026-11-12 | called `Pol` coefficient lists; it is sparse Horner form; header corrected |
| `theories/Numbers/Monomial.v` | matches | none | original; cites no work |
| `theories/Numbers/FourierMotzkin.v` | wrong result or page | Rocq Stdlib 9.1.0, `micromega/RingMicromega.v`, `micromega/Fourier.v`, 2026-11-12 | the same `checker` and `Fourier` citation as `LinearConstraint`, corrected |
| `theories/Numbers/DecFieldTactic.v` | matches | none | original; cites no work |
| `theories/Numbers/ApproxIVTUnit.v` | differs, says so | HoTT Book, first edition (current online build), library PDF, Exercise 11.13, p. 424, rendered 2026-11-13 | the Book's statement for `f` on `[0, 1]`, over any Archimedean constructive ordered field and at the Dedekind cuts, as named (§11.5 lets `R` be either reals); the modulus of uniform continuity is merely given, where Definition 11.5.5 gives a `Σ`, a weaker hypothesis; no remainder |
| `theories/Numbers/BookOrderedField.v` | matches | the same, Definition 11.2.7 and Remark 11.2.5, p. 380, rendered 2026-11-13 | the clauses (i)-(vi) one field each, with the three readings the header names; the instance from `IsConstructiveOrderedField` is the file's own, as it says |
| `theories/Numbers/BookOrderedFieldConverse.v` | matches | the same | the converse is the file's own, as it says; Remark 11.2.5 holds "in any ring", as cited |
| `theories/Numbers/CutsBookOrderedField.v` | matches | HoTT Book, first edition (current online build), library PDF, Theorem 11.2.8 and the definition of archimedean before it, p. 381, text, 2026-11-13 | the Book's statement, which it does not prove, at the Dedekind cuts under `Univalence`, as the header says |
