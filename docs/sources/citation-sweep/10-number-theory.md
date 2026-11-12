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

Batch 145 (2026-11-12), Rocq Stdlib 9.1.0 and Mathlib at `56a00585`, the modules read for section 10's citations:

- Stdlib `ZArith/Znumtheory.v`, line 457, `rel_prime_cross_prod`: `a/b` and `c/d` in lowest terms with `b, d > 0` and `a d = b c` give `a = c`, `b = d`; Divisibility, gcd and Bézout.
- Stdlib `Numbers/Integer/Abstract/ZGcd.v`, line 240, `gcd_mul_mono_l`: `gcd (p n) (p m) = |p| gcd n m`; Divisibility, gcd and Bézout.
- Stdlib `ZGcd.v`, line 263, `divide_mul_split`: `n ≠ 0` dividing `m p` is `n₁ n₂` with `n₁ ∣ m`, `n₂ ∣ p`; Divisibility, gcd and Bézout.
- Stdlib `ZArith/Zdivisibility.v`, line 84, `coprime_pow_r`: coprimality passes to powers; Divisibility, gcd and Bézout.
- Stdlib `Zdivisibility.v`, line 123, `divide_prime_r_iff`: `a ∣ p` for prime `p` exactly when `a` is `±1` or `±p`; Primes.
- Stdlib `Zdivisibility.v`, line 174, `divide_prime_pp`: primes `p ∣ qⁿ` give `p = q`; Primes.
- Mathlib `Data/Nat/Totient.lean`, line 208, `Nat.totient_prime_pow`: `φ (pⁿ) = pⁿ⁻¹ (p − 1)` for `0 < n`; Fermat … (a).
- Mathlib `Data/Nat/Totient.lean`, line 216, `Nat.totient_eq_iff_prime`: `φ p = p − 1` exactly when `p` is prime, for `0 < p`; Fermat … (a).
- Mathlib `Data/Nat/Totient.lean`, lines 60 and 122, `Nat.totient_le`, `Nat.totient_even`: `φ n ≤ n`, and `φ n` even for `2 < n`; Fermat … (a).
- Mathlib `Data/ZMod/Basic.lean`, line 825, `ZMod.isUnit_prime_iff_not_dvd`: the class of a prime `p` a unit modulo `n` exactly when `p ∤ n`; The integers modulo `n`.
- Mathlib `Data/Nat/ModEq.lean`, line 483, `Nat.chineseRemainder_lt_mul`: the solution below `m n`; The Chinese remainder theorem.
- Mathlib `NumberTheory/Wilson.lean`, line 52, `ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq`: `(p − 1)! = (−1)^((p−1)/2) ((p−1)/2)!²` for odd `p`; Fermat … (b).
- Mathlib `NumberTheory/Wilson.lean`, line 92, `ZMod.half_factorial_sq_eq_neg_one`: `p % 4 ≠ 3` gives `((p−1)/2)!² = −1`; Fermat … (b), Elementary number theory II (c).
- Mathlib `FieldTheory/Finite/Basic.lean`, line 593, `ZMod.pow_card_pow`: `x ^ (pⁿ) = x` in `ZMod p`; Fermat … (a).
- Mathlib `FieldTheory/Finite/Basic.lean`, line 626, `ZMod.orderOf_dvd_card_sub_one`: the order of a non-zero `a` divides `p − 1`; Elementary number theory II (a2).
- Mathlib `NumberTheory/SumTwoSquares.lean`, lines 57 and 212, `Nat.sq_add_sq_mul`, `Nat.eq_sq_add_sq_iff`: sums of two squares closed under products, and which naturals are sums of two squares; Elementary number theory II (c).
- Mathlib `Data/Nat/Sqrt.lean`, line 37, `Nat.le_sqrt`: `m ≤ sqrt n` exactly when `m m ≤ n`; Elementary number theory II (c).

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
| `theories/Algebra/Divisibility.v` | wrong result or page | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`Zone_divide`, line 47; `Zdivide_0`, 49; `Zdivide_plus_r`, 55; `Zdivide_mult_l`, 59; `Zdivide_opp_l`, 76), `Numbers/NatInt/NZGcd.v` (`Z.divide_0_l`, 66; `Z.divide_refl`, 100; `Z.divide_trans`, 105), 2026-11-12 | `Zdivide_refl`, `Zdivide_trans` and `Zdivide_0_l` are not in 9.1.0, now their `Z.divide_*` forms; the file proves `1 ∣ x`, `Zone_divide`, not `Zdivide_1`; the rest match, in a commutative ring |
| `theories/Combinatorics/PrimeDividesPrime.v` | matches | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`prime_div_prime`, line 702), 2026-11-12 | primes `p ∣ q` give `p = q`, for natural primes, as the header says |
| `theories/NumberTheory/IntDivides.v` | wrong result or page | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`Zdivide_1`, line 111; `Zdivide_bounds`, 116; `Zdivide_dec`, 134), `Numbers/Integer/Abstract/ZGcd.v` (`Z.divide_antisym`, 72), 2026-11-12 | `Zdivide_antisym` is not in 9.1.0, now `Z.divide_antisym`; decidability, the bound for `b ≠ 0` and the divisors of 1 match, by the natural absolute value; ledger note 52 fixed |
| `theories/NumberTheory/IntGcd.v` | wrong result or page | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`Zis_gcd`, line 221), `BinIntDef.v` (`Z.gcd`, 244), `Numbers/NatInt/NZGcd.v` (`Z.gcd_unique`, 197; `Z.gcd_comm`, 239; `Z.gcd_assoc`, 245; `Z.gcd_1_r`, 268; `Z.gcd_eq_0`, 289), `Numbers/Integer/Abstract/ZGcd.v` (`Z.gcd_opp_l`, 91; `Z.gcd_0_r`, 119), 2026-11-12 | the `Z.gcd_*` laws are not in `Znumtheory`, modules corrected; `int_gcd_unique` has the shape of `Z.gcd_unique`, not `Zis_gcd_unique`, now cited |
| `theories/NumberTheory/IntBezout.v` | differs, says so | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`Zis_gcd_bezout`, line 378; `rel_prime`, 407; `rel_prime_bezout`, 424; `bezout_rel_prime`, 430; `Gauss`, 440; `rel_prime_mult`, 452; `rel_prime_sym`, 521), 2026-11-12 | Bézout for `int_gcd` only, not every `d` with `Zis_gcd`; `rel_prime_mult` not proved; Stdlib has no product-of-coprime-divisors lemma; all named; new absent row (Divisibility, gcd and Bézout (b)); ledger note 53 |
| `theories/NumberTheory/PrimeDivides.v` | wrong result or page | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`prime_rel_prime`, line 644; `prime_mult`, 666), `ZArith/Zdivisibility.v` (`Z.coprime_prime_l_iff`, 143), 2026-11-12 | `rel_prime_prime` is not in 9.1.0; `int_coprime_prime` is `Z.coprime_prime_l_iff`, for a natural prime cast to the integers, now said; ledger note 55 fixed |
| `theories/NumberTheory/PrimeFactorization.v` | wrong result or page | Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`prime`, line 592), `Sorting/Permutation.v` (`Permutation`, 27); Coq-HoTT at `fd312335`, `Spaces/Nat/Division.v` (comment, line 1341), 2026-11-12 | Stdlib does not state the theorem, only the predicate `prime`; the module is `Sorting.Permutation`, not `Lists.Permutation`; upstream's comment leaving uniqueness open confirmed |
| `theories/NumberTheory/IntResidue.v` | overstated, reworded | Rocq Stdlib 9.1.0, `ZArith/BinInt.v` (`Z.mod_pos_bound`, line 789), `Numbers/Integer/Abstract/ZDivFloor.v` (`Z.mod_unique`, 100), `ZLcm.v` (`Z.mod_divide`, 89), 2026-11-12 | the bound matches; uniqueness is `Z.mod_unique`'s case `0 ≤ r < b`, by `n ∣ x − r`; `Z.mod_divide` is not proved, header reworded; new absent row (Fermat … (a2)) |
| `theories/Algebra/RingUnits.v` | wrong result or page | Mathlib at `56a00585`, `Algebra/Group/Units/Defs.lean` (`Units`, line 49; `Units.instCommGroupUnits`, 266; `IsUnit`, 364), 2026-11-12 | `Units.instCommGroup` does not exist, now `Units.instCommGroupUnits`; over a commutative ring, not a monoid, now said; ledger note 77; new absent row (The integers modulo `n` (b)) |
| `theories/NumberTheory/IntMod.v` | differs, says so | Mathlib at `56a00585`, `Data/ZMod/Basic.lean` (`ZMod.intCast_zmod_eq_zero_iff_dvd`, line 513; `ZMod.intCast_eq_intCast_iff_dvd_sub`, 516); Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`Zdivide_dec`, 134), 2026-11-12 | both match, with an integer modulus where Mathlib's is natural, now said; the Stdlib citation narrowed to `Zdivide_dec` |
| `theories/NumberTheory/IntModUnits.v` | differs, says so | Mathlib at `56a00585`, `Data/ZMod/Basic.lean` (`ZMod.unitOfCoprime`, line 794; `ZMod.isUnit_iff_coprime`, 813); Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`rel_prime_bezout`, 424; `bezout_rel_prime`, 430), 2026-11-12 | `zmod_unit_iff_coprime` is `isUnit_iff_coprime` for integer `x` and `n`; the Stdlib pair are proof steps, not statements here; both said |
| `theories/NumberTheory/IntModField.v` | differs, says so | Mathlib at `56a00585`, `Algebra/Field/ZMod.lean` (`ZMod.instField`, line 27); Rocq Stdlib 9.1.0, `ZArith/Znumtheory.v` (`prime_rel_prime`, 644), 2026-11-12 | the decidable field for prime `p`, with `/0 = 0`, is Mathlib's; `prime_rel_prime` is one proof step, now said |
| `theories/NumberTheory/IntModFinite.v` | matches | Mathlib at `56a00585`, `Data/ZMod/Defs.lean` (`ZMod.fintype`, line 155; `ZMod.card`, 163), 2026-11-12 | `0 < n` for `NeZero n`; finiteness and `fcard_zmod = n` |
| `theories/NumberTheory/Totient.v` | matches | Mathlib at `56a00585`, `Data/Nat/Totient.lean` (`Nat.totient`, line 37; `ZMod.card_units_eq_totient`, 111; `Nat.totient_prime`, 213), 2026-11-12 | the count, `totient 0 = 0`, the units' count for `0 < n`, and `totient p = p − 1` |
| `theories/NumberTheory/IntCRT.v` | wrong result or page | Mathlib at `56a00585`, `Data/Nat/ModEq.lean` (`Nat.chineseRemainder`, line 473; `Nat.chineseRemainder_modEq_unique`, 490), 2026-11-12 | `Int.chineseRemainder` does not exist at this commit and `Znumtheory` has no such result; now the `Nat` pair, over the integers; existence and uniqueness modulo `m n` match; ledger note 64 |
| `theories/NumberTheory/IntModCRT.v` | differs, says so | Mathlib at `56a00585`, `Data/ZMod/Basic.lean` (`ZMod.chineseRemainder`, line 889), 2026-11-12 | the ring isomorphism for coprime `m`, `n`, here positive, where Mathlib's includes `m n = 0`; now said; ledger note 65; new absent row (The Chinese remainder theorem (b)) |
| `theories/Algebra/FiniteAbelianPower.v` | differs, says so | Mathlib at `56a00585`, `GroupTheory/OrderOfElement.lean` (`pow_card_eq_one`, line 1222), 2026-11-12 | Mathlib's holds in any finite group; the header names the commutative case; the credit to Ivory (1806) has no locator and was not checked; new absent row (Fermat … (a2)) |
| `theories/Algebra/InversePairs.v` | source unread | Gauss, *Disquisitiones Arithmeticae*, art. 77, not read, 2026-11-12 | whether art. 77 is the pairing proof is unchecked; no copy at hand (backlog 2026-11-12) |
| `theories/Algebra/WilsonField.v` | source unread | Gauss, *Disquisitiones Arithmeticae*, art. 77, not read, 2026-11-12 | the same citation; the file's general form, any decidable field, cites no other work (backlog 2026-11-12) |
| `theories/NumberTheory/Euler.v` | differs, says so | Mathlib at `56a00585`, `FieldTheory/Finite/Basic.lean` (`ZMod.pow_totient`, line 557; `ZMod.pow_card_sub_one_eq_one`, 612; `Int.ModEq.pow_card_sub_one_eq_one`, 641), 2026-11-12 | here `n > 0` and the class of an `x` coprime to `n`, where `pow_totient` takes any unit of `ZMod n`; module and commit now named; the credits to Euler and Fermat have no locator and were not checked |
| `theories/NumberTheory/WilsonResidues.v` | differs, says so | Mathlib at `56a00585`, `NumberTheory/Wilson.lean` (`ZMod.prod_Ico_one_prime`, line 102), 2026-11-12 | Mathlib's product over `Ico 1 p` is `−1`; this file proves it the class of `m!`, and `Wilson` the rest; "for the shape only" now said |
| `theories/NumberTheory/Wilson.v` | differs, says so | Mathlib at `56a00585`, `NumberTheory/Wilson.lean` (`ZMod.wilsons_lemma`, line 62; `Nat.prime_iff_fac_equiv_neg_one`, 128), 2026-11-12 | `wilson_zmod` is `wilsons_lemma`; only the forward direction of the iff, now said; credits to Lagrange and Gauss not checked (no locator); new absent row (Fermat … (b2)) |
| `theories/NumberTheory/NatSqrt.v` | wrong result or page | Mathlib at `56a00585`, `Data/Nat/Sqrt.lean` (`Nat.sqrt_le'`, line 30; `Nat.lt_succ_sqrt'`, 32), 2026-11-12 | both match, `r * r` for `r ^ 2`; `Nat.sqrt` itself is not defined in Mathlib's `Data.Nat.Sqrt` but upstream of Mathlib; corrected |
| `theories/NumberTheory/Thue.v` | matches | Mathlib at `56a00585`, `NumberTheory/SumTwoSquares.lean` (`Nat.Prime.sq_add_sq`, line 36), 2026-11-12 | Mathlib proves two squares through the Gaussian integers, as the header says; the credit to Thue has no locator and was not checked |
| `theories/NumberTheory/TwoSquares.v` | differs, says so | Mathlib at `56a00585`, `NumberTheory/SumTwoSquares.lean` (`Nat.Prime.sq_add_sq`, line 36), 2026-11-12 | Mathlib's `p % 4 ≠ 3` admits `p = 2`; here `p ≠ 2` and `p/2` even, so `p ≡ 1 (mod 4)`; the missing case now named; new absent row (Elementary number theory II (c2)) |
