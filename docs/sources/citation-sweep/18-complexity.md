# Citation sweep, section 18: Computational complexity

The sweep's verdicts for the files of section 18 of the concept map
([../../concept-map/18-complexity.md](../../concept-map/18-complexity.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised
2018-06-06 (batch 53):

- section 14.7.2, Definition 14.7.5 and Lemma 14.7.6, p. 631: `f = O(g)`
  iff `limsup |f|/g < ∞`, and a limit, finite or infinite, equals the
  limsup; section 18, Asymptotic notation (a). Sort: row (Asymptotic notation
  (a2)) added.
- section 14.7.2, Proposition 14.7.12, p. 633: `a_k x^k + ... + a_0 =
  O(x^k)`; section 18, Asymptotic notation (b). Sort: dropped, `GrowthScale`'s
  `pow_little_o_pow_S` under (a)'s closure under multiples and sums; a trivial
  restatement.
- section 14.7.5, Definition 14.7.16, p. 636: little omega, `f = ω(g)`
  iff `g = o(f)`; section 18, Asymptotic notation (a). Sort: dropped, a
  definition, `f = ω(g)` read as `g = o(f)`; nothing to prove.
- section 22.3.2, p. 1006: for a root `r` of the characteristic equation
  of multiplicity `k`, `rⁿ, n rⁿ, ..., n^(k-1) rⁿ` are solutions;
  section 18, Recurrences (b). Sort: row (Recurrences (b2)) added.

Leighton, "Notes on better master theorems for divide-and-conquer
recurrences", MIT, 1996-10-09 (batch 54):

- p. 2, Remark: if `\|g'(x)\|` is bounded by a polynomial in `x`, `g`
  meets the polynomial-growth condition, so `x^α log^β x` does for any
  real `α`, `β`; section 18, Recurrences (c2). Sort: dropped, a remark without
  proof, false as stated: `g x = e^{-x}` has `\|g'\| ≤ 1` and no polynomial
  growth.
- p. 2, Examples: five recurrences with their `p` and solutions, among
  them `T(x) = T(x/2) + Θ(log x)` with `p = 0` and `T = Θ(log² x)`;
  section 18, Recurrences (c3). Sort: dropped, worked instances of Leighton's
  Theorem 1, which (c3) proves; examples, not results.
- Morin, *Open Data Structures (in Java)*, edition 0.1G, Theorem 11.6, p. 238:
  the expected number of comparisons of any comparison-based sort on a random
  permutation of `{1,...,n}` is at least `log(n!)`; section 18, Lower bounds
  by counting. Sort: row (Lower bounds by counting (b2)) added.
- The same, Exercises 11.12 and 11.13, p. 245: a binary tree with `k` leaves
  has height at least `log k`, and a random leaf has expected height at least
  `log k`; section 18, Lower bounds by counting. Sort: row (Lower bounds by
  counting (b2)) added.
- Forster, Kunze and Roth, arXiv 1902.07515v1, Theorem 2, p. 3: over a finite
  alphabet, `f` into `{true, false}` L-computable in time `T` and space `S`,
  both `Ω(n)`, is computable by a Turing machine in `poly(T(n))` and
  `O(S(n))`, and conversely; section 18, A reasonable machine model. Sort: row
  (A reasonable machine model (b3)) added.
- The same, p. 3: `s_E` reduces to `true` in `Θ(n)` steps through a term of
  size `Ω(2ⁿ)`, the size explosion; section 18, A reasonable machine model.
  Sort: row (A reasonable machine model (a2)) added.
- Gäher and Kunze, ITP 2021, p. 6: in Definition 4 any certificate type `Y`
  may replace L-terms when its encoding is injective and decodable in
  polynomial time; section 18, Complexity classes. Sort: in row (Complexity
  classes (a2)).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Complexity/Asymptotic.v` | wrong result or page | Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, Definitions 14.7.9, p. 632, 14.7.13, p. 633, and 14.7.15, p. 636, rendered 2026-11-07 | the header and ledger note 78 put all three definitions on p. 632; 14.7.13 is on p. 633 and 14.7.15 on p. 636. The statements match, over `nat` with `\|g\|` for the book's nonnegative `g`, as the header says |
| `theories/Complexity/AsymptoticSmall.v` | differs, says so | the same, Definition 14.7.1 and Lemma 14.7.2, p. 630, Lemmas 14.7.7, p. 631, and 14.7.8, p. 632, text; Balbach, *The Cook-Levin theorem*, AFP generated document, section 2.1.4, `big-oh`, text, 2026-11-07 | Lemma 14.7.8 for `g` eventually nonzero and `o` as a limit for `g` never zero, both named; the `nat` form is Balbach's `big-oh` |
| `theories/Complexity/GrowthScale.v` | matches | Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, Lemmas 14.7.2 and 14.7.3, p. 630, and Corollary 14.7.4, p. 631, text, 2026-11-07 | along `n`, with the hypotheses `0 ≤ a` and `a > 1` dropped, as the header says |
| `theories/Complexity/PolyBound.v` | overstated, reworded | Balbach, *The Cook-Levin theorem*, AFP generated document, section 2.1.4, `big-oh-poly`, `big-oh-poly-offset`, `big-oh-poly-composition`, text; Gäher and Kunze, ITP 2021, Definition 1, p. 20:5, text, 2026-11-07 | `big-oh-poly-offset` also gives `d > 0`, which `poly_bounded_offset` left out unsaid; the header now says so, and `poly_bounded_offset_pos` proves Balbach's form |
| `theories/Combinatorics/DigitCount.v` | matches | none | cites no work |
| `theories/Complexity/DivideConquer.v` | matches | Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, Theorem 22.4.2, p. 1015, rendered 2026-11-07, and p. 1013, text | the unfolding and the size of its first term, on which the theorem's cases rest, as the header says; the first paragraph of p. 1015 and p. 1013 say floors do not change the solution |
| `theories/Complexity/MasterTheorem.v` | differs, says so | the same, Theorem 22.4.2, case 3, p. 1015, rendered 2026-11-07 | `g ≥ 0`, `T 0 ≥ 0` and the floor named; `a g(n/b) ≤ c g(n)` is weaker than the book's `<` |
| `theories/Complexity/MasterCase1.v` | differs, says so | the same, case 1, p. 1015, rendered, and p. 1013, text, 2026-11-07 | `g ≥ 0`, `T 0 > 0` and the floor named; p. 1013 sets the zero boundary case aside, as the header says |
| `theories/Complexity/MasterCase2.v` | differs, says so | the same, case 2, p. 1015, rendered 2026-11-07 | for a natural `k` where the book's `k ≥ 0` is real, with `g ≥ 0`, `T 0 ≥ 0` and the floor named; the real case is absent row (a3c) |
| `theories/Complexity/LinearRecurrence.v` | matches | Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised 2018-06-06, Theorem 22.3.1, p. 1004, and section 22.3.2, p. 1006, text, 2026-11-07 | over any commutative ring, with the indices named; `rⁿ` a solution for any root, where the book asks a nonrepeated one. Repeated roots are a candidate |
| `theories/Complexity/AkraBazziExponent.v` | matches | Leighton, "Notes on better master theorems for divide-and-conquer recurrences", MIT, 1996-10-09, Theorem 1, p. 2, text, 2026-11-07 | the notes take "the unique real number `p`" without proof; the file proves it exists and is unique, under conditions 3-5, as the header says |
| `theories/Complexity/LeightonLemma.v` | differs, says so | the same, Lemma 1 and its proof, p. 3, and the polynomial-growth condition, p. 2, text | integrability a hypothesis, named; the notes' bound for `c₃` has `c₂` where `c₁` is meant, as the header says |
| `theories/Complexity/AkraBazzi.v` | differs, says so | the same, Theorem 1, p. 2, and its proof, pp. 3-4, text | the bound, the integral and the induction's levels, with integrability a hypothesis, named; Theorem 1 itself is `AkraBazziTheorem1` |
| `theories/Complexity/AkraBazziTheorem1.v` | differs, says so | the same, Equation 1 and Theorem 1, p. 2, text | the bounds for every real `x ≥ 1`, with integrability a hypothesis and `Θ(1)` as two constants, named |
| `theories/Complexity/LeightonLemma2.v` | differs, says so | the same, Lemma 2, p. 6, rendered 2026-11-07 | on any window `[y, x]` inside `[β x, β' x]` where the notes take `y = bᵢ x + hᵢ(x)`, with integrability a hypothesis, named |
| `theories/Complexity/AkraBazziPerturbedSteps.v` | matches | the same, proof of Theorem 2, pp. 6-7, rendered p. 6, text p. 7 | the induction's steps, cited as such; the departures are `AkraBazziPerturbed`'s |
| `theories/Complexity/AkraBazziPerturbed.v` | differs, says so | the same, Equation 2 and conditions 1-4, p. 5, text, Lemma 2 and Theorem 2, p. 6, rendered, and the proof, p. 7, text | `φ` any function meeting corrected 4(a) and 4(b), the start `x₁`, the window for the bound on `hᵢ`, all named; the bounds for every real `x ≥ x₁` |
| `theories/Complexity/AkraBazziCorrection.v` | differs, says so | the same, conditions 2 and 4(a)-(d) and footnote 2, p. 5, text | `log` as `ln` and the corrected 4(a), 4(b), named; footnote 2 is quoted as printed |
| `theories/Complexity/AkraBazziTheorem2.v` | overstated, reworded | the same, Equation 2 and conditions 1-3, p. 5, text, and Theorem 2, p. 6, rendered 2026-11-07 | the notes' `T(x) = Θ(...)` is over real `x`; `leighton_theorem2` gives it along the naturals. Ledger note 92 said so, but map row (c4b2) called it "Theorem 2 as stated" and the header's citation did not name it. Both now do; the real form is absent row (c4b3) |
| `theories/Complexity/AkraBazziNatSteps.v` | matches | none | cites no work |
| `theories/Complexity/AkraBazziNat.v` | matches | the same, p. 6, rendered 2026-11-07 | `hᵢ(x) = ⌈bᵢ x⌉ - bᵢ x` with `\|hᵢ(x)\| < 1`, as quoted; the theorem over the naturals and the floor are original, as the header says |
| `theories/Analysis/NatRound.v` | matches | none | cites no work |
| `theories/Complexity/DecisionTree.v` | overstated, reworded | Morin, *Open Data Structures (in Java)*, edition 0.1G, proof of Theorem 11.5, p. 237, rendered 2026-11-07 | the header and map row (a) cited Theorem 11.5 and named `n!` leaves; the file proves the counting step for any injective evaluation. Theorem 11.5 is `SortingBound`'s. Reworded; (a)'s remainder is (b) |
| `theories/Complexity/SortingBound.v` | overstated, reworded | the same, Theorem 11.5, p. 237, p. 235, and Exercise 11.11, p. 245, rendered | the header cited Exercise 11.11; the file proves `n! ≤ nⁿ ≤ (n!)⁴`. Reworded; the `n log n - O(n)` form is absent row (c) |
| `theories/Complexity/LogFactorial.v` | wrong result or page | the same, pp. 235 and 245, rendered | the header and ledger note 98 said p. 237 for the sentence on p. 235; Exercise 11.11 is on p. 245. Corrected, with the unproved error term named |
| `theories/Complexity/WeakCbv.v` | differs, says so | Forster, Kunze and Roth, arXiv 1902.07515v1, Definitions 3 and 4, and the remark after Definition 4, p. 6, rendered 2026-11-07 | the capturing substitution replaced by `inst` on closed terms, named |
| `theories/Complexity/WeakCbvMeasures.v` | matches | the same, Definition 1, p. 2, text, and section 2.1's size and `⇓`, p. 6, rendered | `path_space` takes the maximum over the first and last terms as well, as Definition 1 does |
| `theories/Complexity/ScottEncoding.v` | matches | the same paper, p. 3, rendered 2026-11-07, `true := λxy.x`; Gäher and Kunze, ITP 2021, p. 5, rendered 2026-11-07 | the Scott encodings of strings are written out here, as ledger note 100 says neither paper does |
| `theories/Complexity/LComputable.v` | differs, says so | Forster, Kunze and Roth, p. 3, rendered | no space bound, the program an abstraction, a given size: named in the header, the docstring and ledger note 100. The space bound is absent row (b2) |
| `theories/Complexity/ComplexityClasses.v` | overstated, reworded | Gäher and Kunze, section 3, Definitions 1-4, p. 5, and 5 and Lemma 7.3, p. 6, rendered | Definition 4's certificates are L-terms, the file's bit strings, and neither the header, the docstring nor ledger note 101 said so. They do now; the general form is absent row (a2) |
| `theories/Complexity/NPHardness.v` | differs, says so | the same, Definition 6 and Lemma 7.1-7.2, p. 6, rendered | over bit strings, named in ledger note 102 and now in the header; the general form is absent row (a2) |
| `theories/Complexity/Cost.v` | source unread | Niu, Sterling, Grodin and Harper, arXiv 2107.04663v2, section 1.1, p. 3, text, 2026-11-12; Danielsson, POPL 2008, author's version, unread (the author's server did not answer) | Niu et al.'s cost monad, the writer `C × −` for a monoid `(C, 0, +)`, is the file's `writer_monad`, as cited; Danielsson's section 3 (the tick, `return`, `>>=`, append at cost `1 + 2 m`), whose citation ledger note 94 took from the hint, is unchecked; backlog line |
| `theories/Complexity/Amortised.v` | source unread | Erickson, *Algorithms*, lecture 9 "Amortized Analysis" [Fa'13], sections 9.1 and 9.2.4, p. 4, rendered, 2026-11-12; Danielsson, POPL 2008, unread (as for `Cost`) | Erickson's `Σ aᵢ = Σ cᵢ + Φₙ − Φ₀` and the counter's amortised cost 2 are as cited; the file states the bound `Σ cᵢ ≤ Σ aᵢ + Φ₀` with per-step inequalities over `nat`, Danielsson's subtraction-free form, named; Danielsson's section 9.3 invariant, which ledger note 95 took from the hint, is unchecked; backlog line |
