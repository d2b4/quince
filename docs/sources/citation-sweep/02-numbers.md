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
Stdlib 9.1.0's `Reals`. The 63 unswept files under
`theories/Numbers/` are next.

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
