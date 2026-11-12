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
edition, rendered, and Coq-HoTT at `fd312335`. The other unswept files
under `theories/Numbers/` are next.

## Candidates

Batch 98:

- HoTT Book, first edition, section 11.2, p. 381: Theorem 11.2.12, every
  Cauchy approximation in `R_d` has a limit; section 2, Numbers. Sort:
  present, Numbers/CutsConstructiveReals (`islimit_cut_lim`).

The HoTT Book, first edition, section 11.2 (batch 109):

- Corollary 11.2.16, p. 383: the Dedekind reals are Dedekind complete,
  every real-valued Dedekind cut is the cut of a unique real; section 2,
  Reals, constructed.

Coq-HoTT at `fd312335` and Rocq Stdlib 9.1.0, `Reals/Raxioms.v` (batch 115):

- Coq-HoTT `Classes.theory.integers`, `from_int_stmt`, line 135: a
  statement about one model of the integers transports to any other,
  under Univalence; section 2, Integers.
- Stdlib `Raxioms.v`, `archimed`, line 364: an integer part `up r` with
  `IZR (up r) > r` and `IZR (up r) - r <= 1`, for every real; section 2,
  Reals, axiomatic.

The HoTT Book, first edition, sections 11.2 and 11.3 and the chapter 11
exercises (batch 118):

- Remark 11.2.5, p. 380: a real is invertible exactly when it is merely
  invertible; section 2, Reals, constructive.
- Corollary 11.2.13, p. 382: a Cauchy sequence of Dedekind reals with
  the condition (11.2.9) has a limit; section 2, Reals, constructive (c).
- Theorem 11.2.14, p. 382: every archimedean ordered field admissible
  for Ω is a subfield of the Dedekind reals; section 2, Reals,
  constructive.
- Lemma 11.2.15, p. 383: the Dedekind completion of a field admissible
  for Ω is admissible; section 2, Reals, constructive.
- Definition 11.3.2, p. 385, and Theorem 11.3.16, p. 392: the Cauchy
  reals as a higher inductive-inductive type, with the closeness `≈`;
  section 2, Reals, constructive.
- Theorem 11.3.47, p. 401: a Cauchy real is invertible exactly when it
  is apart from zero; section 2, Reals, constructive.
- Theorem 11.3.50, p. 401: the Cauchy reals embed into every Cauchy
  complete archimedean ordered field; section 2, Reals, constructive (a).
- Exercise 11.12, p. 424: a finite pointwise cover of `(a, b)` has a
  Lebesgue number; section 2, Reals, constructive (d).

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
