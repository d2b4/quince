# Citation sweep, section 10: Number theory

The sweep's verdicts for the files of section 10 of the concept map
([../../concept-map/10-number-theory.md](../../concept-map/10-number-theory.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- Mathlib `RingTheory.ZMod.UnitsCyclic`, line 326, `ZMod.isCyclic_units_iff`:
  `(ZMod n)ˣ` cyclic exactly for `n` in 0, 1, 2, 4, `pᵐ`, `2pᵐ`; section 10,
  Elementary number theory II (a2). Sort: row (Elementary number theory II
  (a5)) added.
- Mathlib `GroupTheory.Exponent`, line 529, `Group.exponent_dvd_card`;
  section 10, Elementary number theory II (a2). Sort: in row (Elementary
  number theory II (a3)).
- Mathlib `NumberTheory.LegendreSymbol.Basic`, lines 166–170, 250, 279:
  `(a/p)² = 1`, `prime_dvd_of_eq_neg_one`, `at_neg`; section 10,
  Elementary number theory II (b). Sort: row (Elementary number theory II
  (b5)) added.
- Mathlib `LegendreSymbol.QuadraticReciprocity`, lines 65–80, `at_neg_two`
  and `exists_sq_eq_neg_two_iff`; lines 133–164, reciprocity by residues
  mod 4 and the square criteria; section 10, (b2) and (b3). Sort: row
  (Elementary number theory II (b5)) added.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Algebra/PolyRoots.v` | matches | Mathlib at `56a00585`, `Algebra.Polynomial.Div` lines 596–640, `Roots` 50, 134–136, 2026-11-07 | the remainder by `x − a`, the factor theorem (Mathlib's iff in two lemmas) and the root bound, roots a list without repetition, as the header says |
| `theories/Algebra/ElementOrder.v` | differs, says so | Mathlib at `56a00585`, `GroupTheory.OrderOfElement` lines 52, 175–201, 276, 416–422, 975–1006, 2026-11-07 | Mathlib's lemmas hold in any monoid; here in a finite group, which the header's first sentence said and the citation now says |
| `theories/Algebra/OrderProduct.v` | differs, says so | Mathlib at `56a00585`, `OrderOfElement` 484–487, `GroupTheory.Exponent` 52–73, 436–447, 2026-11-07 | the coprime product for orders `v` and `pᵏ` in a finite abelian group, and the exponent as an order every order divides, both named |
| `theories/Algebra/CyclicUnits.v` | wrong result or page | Mathlib at `56a00585`, `RingTheory.IntegralDomain` 119–150, `SpecificGroups.Cyclic.Subgroup` 37, 134, 2026-11-07 | `IsCyclic.exists_generator` is in `GroupTheory.SpecificGroups.Cyclic.Subgroup`, not `Cyclic`; the finite-field case of the domain instance now named; new absent row Elementary number theory II (a4) |
| `theories/NumberTheory/PrimitiveRoot.v` | matches | Mathlib at `56a00585`, `RingTheory.ZMod.UnitsCyclic` lines 14–80, 2026-11-07 | `ZMod.isCyclic_units_prime` with the generator's order added, as the header says |
| `theories/Algebra/EulerCriterion.v` | differs, says so | Mathlib at `56a00585`, `NumberTheory.LegendreSymbol.Basic` lines 44–78, 2026-11-07 | for a finite field whose units number `2m`, as the header's first sentence says, so not `ZMod 2`; the citation now says so |
| `theories/NumberTheory/Legendre.v` | matches | agda-unimath at `75518656`, `elementary-number-theory.legendre-symbol` (64 lines); Mathlib at `56a00585`, `LegendreSymbol.Basic` 109–190, 2026-11-07 | the definition and periodicity agda-unimath's, the three values Mathlib's, rephrased by divisibility |
| `theories/NumberTheory/LegendreEuler.v` | differs, says so | Mathlib at `56a00585`, `LegendreSymbol.Basic` lines 116, 154, 274–286, 2026-11-07 | for odd `p`, as header and ledger say, where `eq_pow`, `mul` and `exists_sq_eq_neg_one_iff` hold at `p = 2`; `(−1)^(p/2)` for `χ₄ p` now named; map row (b) now says odd `p`; new absent row (b4) |
| `theories/NumberTheory/GaussFold.v` | differs, says so | Mathlib at `56a00585`, `GaussEisensteinLemmas` lines 30–35, 94–97, 2026-11-07 | the count is `gauss_lemma`'s exponent; the permutation, a multiset identity upstream, is an equivalence of `Fin h` for odd `p`, now named |
| `theories/NumberTheory/GaussLemma.v` | matches | Mathlib at `56a00585`, `GaussEisensteinLemmas` lines 94–97, 2026-11-07 | `gauss_lemma`'s hypotheses and count |
| `theories/NumberTheory/LegendreTwo.v` | overstated, reworded | Mathlib at `56a00585`, `LegendreSymbol.QuadraticReciprocity` lines 57–75, 2026-11-07 | `χ₈ p` as `(−1)^(h − h/2)`, named; the header said "that is, when `p ≡ ±1 (mod 8)`", which is not proved; reworded; new absent row (b4) |
| `theories/NumberTheory/FloorSum.v` | differs, says so | Mathlib at `56a00585`, `GaussEisensteinLemmas` lines 144–145, 169–174, 2026-11-07 | for odd `p` and `q` with no point on the diagonal, as the header's first sentence says, where Mathlib takes prime `p ∤ q` and any `q`; the citation now says so; new absent row (b4) |
| `theories/NumberTheory/Eisenstein.v` | matches | Mathlib at `56a00585`, `GaussEisensteinLemmas` lines 106–142, 205–207, 2026-11-07 | `eisenstein_lemma`'s hypotheses and sum |
| `theories/NumberTheory/Reciprocity.v` | differs, says so | Mathlib at `56a00585`, `QuadraticReciprocity` lines 103–126, 2026-11-07 | for distinct odd primes, as the header's first sentence says; `quadratic_reciprocity'` upstream also covers `p = q`, now named; new absent row (b4) |
| `theories/Combinatorics/InfinitePrimes.v` | differs, says so | Euclid, *Elements*, IX.20, Heath's translation in Joyce's online edition, read 2026-11-08 | a prime above every natural from `n! + 1`, where Euclid takes the least number measured by the given primes; "in the factorial form" named |
