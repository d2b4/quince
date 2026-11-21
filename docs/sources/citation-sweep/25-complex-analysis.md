# Citation sweep, section 25: Complex analysis

The sweep's verdicts for the files of section 25 of the concept map
([../../concept-map/25-complex-analysis.md](../../concept-map/25-complex-analysis.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, pp. 24–29, 60–65 and 121 (batch 29):

- Beck, p. 28, Proposition 2.2.8: for open `G`, `H` and a bijection
  `f : G → H` with inverse `g` continuous at `w₀`, `f` differentiable at
  `g (w₀)` with `f' (g (w₀)) ≠ 0` gives `g' (w₀) = 1 / f' (g (w₀))`;
  section 25, Holomorphic functions (a). Sort: row (Holomorphic functions
  (a3)) added.
- the same, p. 28, Proposition 2.2.6: a map holomorphic at `a` with
  `f' (a) ≠ 0` preserves the angle between smooth paths through `a`;
  section 25, Holomorphic functions (a). Sort: row (Holomorphic functions
  (a4)) added.
- the same, p. 27, Example 2.2.4: `z ↦ z̄` is nowhere differentiable;
  section 25, Holomorphic functions (a). Sort: dropped, an example: the
  Cauchy–Riemann equations of `CauchyRiemann`'s `cauchy_riemann` fail for `z̄`
  at every point.
- the same, p. 65, Example 4.2.3: `sin` is an antiderivative of `cos` on
  `C`; and Example 4.2.4: `Log` is one of `1 / z` on `C ∖ R≤0`; section 25,
  Holomorphic functions (c). Sort: row (Holomorphic functions (c3)) added.
- the same, p. 121, Example 8.1.3: the series `Σ zᵏ / k!` equals `exp z`,
  by Theorem 8.1.2 and a vanishing derivative; section 25, Holomorphic
  functions (b). Sort: present, Analysis/ComplexExp (`Cexp_unique`,
  `Cexp_Ci`); `exp` is the series there.

Tao, Math 246A Notes 3 (2016-10-02), Theorem 8 to Corollary 29, and Beck,
edition 1.6, pp. 68, 71 and 123–124 (batch 30):

- Tao, Corollary 11: on a convex open set, the integral of a holomorphic
  map round every closed polygonal path is zero; section 25, Cauchy's
  theorem for a disc (a). Sort: in row (Cauchy's theorem for a disc (a2)).
- Beck, p. 71, Corollary 4.3.10: an entire map's integral round every
  piecewise smooth closed path is zero; section 25, Cauchy's theorem for a
  disc (a). Sort: in row (Cauchy's theorem for a disc (a2)).
- Beck, p. 124, Corollary 8.1.10: the power series of a map holomorphic
  on `G` about `z₀` has radius at least the distance from `z₀` to `∂G`;
  section 25, Cauchy's theorem for a disc (c). Sort: in row (Cauchy's theorem
  for a disc (c2)).
- the same, p. 124, Corollary 8.1.12: `f⁽ᵏ⁾ (w) = k! / (2πi) ∫ f (z) /
  (z - w)ᵏ⁺¹ dz` round a positively oriented simple closed path about `w`
  homotopic to `0`; section 25, Cauchy's theorem for a disc (c). Sort: in row
  (Cauchy's theorem for a disc (c2)).
- the same, p. 124, Example 8.1.11: the series of `1 / (z² + 1)` about
  `0` is `Σ (-1)ᵏ z²ᵏ`, with radius `1`; section 25, Cauchy's theorem for a
  disc (c). Sort: dropped, a worked example, the geometric series at `−z²`.

Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, pp. 71–72, 85–86 and 126–127, and Geuvers, Wiedijk and Zwanenburg, "A Constructive Proof of the Fundamental Theorem of Algebra without using the Rationals", authors' preprint of the TYPES 2000 paper (16 pp.), pp. 7–13 (batch 31):

- Beck, p. 126, Corollary 8.2.3: maps holomorphic on a region that agree
  at `aₖ → w ∈ G`, `aₖ ≠ w`, are equal on `G`; section 25, Liouville (b).
  Sort: in row (Liouville (b2)).
- the same, p. 127, Corollary 8.2.5: for `f` holomorphic on a bounded
  region and continuous on its closure, `sup_G |f| = max_∂G |f|`;
  section 25, Liouville (b). Sort: row (Liouville (b2b)) added.
- the same, p. 127, Corollary 8.2.6: the minimum modulus theorem, `|f|`
  has no weak relative minimum at `a` unless `f (a) = 0`; section 25,
  Liouville (b). Sort: row (Liouville (b2b)) added.
- the same, p. 127, Corollary 8.2.7: a nonconstant harmonic map on a
  region has no weak relative maximum or minimum; section 25, Liouville (b).
  Sort: proposed; row (Liouville (b2c)) added on the owner's approval,
  2026-11-16.
- the same, p. 86: every polynomial factors into linear terms `z - a`;
  section 25, The fundamental theorem of algebra (a). Sort: row (The
  fundamental theorem of algebra (a2)) added.
- the same, p. 86, Example 5.3.3: `2x⁴ + 5x² + 3 = (x + i)(x - i)(√2 x +
  √3 i)(√2 x - √3 i)`; section 25, The fundamental theorem of algebra (a).
  Sort: dropped, a worked example of (a2)'s factorization.
- GWZ, p. 12, Lemma 6 and Corollary 1: a polynomial of degree at most `n`
  is apart from zero at one of any `n + 1` distinct points, so a
  nonconstant one is apart from zero somewhere; section 25, The
  fundamental theorem of algebra (b3). Sort: present, Algebra/PolyRoots
  (`roots_in_length_decfield`), `C` a decidable field by Analysis/Complex
  (`C_decfield`).

Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, pp. 129–131, 144 and 148–149 (batch 32):

- Beck, p. 129, Example 8.3.4: `1 / sin z = z⁻¹ + z / 6 + 7 z³ / 360 +
  31 z⁵ / 15120 + ⋯` for `0 < |z| < π`; section 25, Laurent series (a). Sort:
  dropped, a worked example of Laurent coefficients.
- the same, p. 131, Corollary 8.3.7: two Laurent series that converge to
  the same function on an annulus have the same coefficients; section 25,
  Laurent series (a). Sort: row (Laurent series (a2)) added.
- the same, p. 131, Corollary 8.3.8: a map holomorphic on `G ∖ {z₀}` has a
  Laurent series about `z₀` converging for `0 < |z - z₀| < R`, with `R` at
  least the distance from `z₀` to `∂G`; section 25, Laurent series (a). Sort:
  present, Complex/CLaurent (`laurent`, at `R1 = 0`).
- the same, p. 148, Definition 9.3.1: `f` is meromorphic on a region if it
  is holomorphic there except for poles; section 25, Laurent series (c1).
  Sort: in row (Laurent series (c3)).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Complex/CLimit.v` | overstated, reworded | Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, Propositions 2.1.6 and 2.1.11, pp. 24–25, rendered, 2026-11-07 | said "the statements are theirs"; 2.1.11 is, but of 2.1.6 the file has (a) for `c = 1` and opposites. Header, ledger and map row (a) now say so; the rest is row (a2) |
| `theories/Complex/CLimitAlgebra.v` | overstated, reworded | the same, Proposition 2.1.6, p. 24, rendered | said "the statements are theirs"; (b) is, (c) only for reciprocals. Header and ledger now say so |
| `theories/Complex/CDerivative.v` | matches | the same, Definition 2.2.1 and Proposition 2.2.5 (a), (b), (e), (f), pp. 26–27, rendered | on maps defined on all of `C`; the derivative at a point depends only on a ball, `C_derivable_pt_lim_ball` |
| `theories/Complex/CDerivativeRational.v` | overstated, reworded | the same, Proposition 2.2.5 (c), (d), p. 27, rendered | (d) holds for every nonzero integer `n`; the file has positive `n`. Header and ledger now say so; the rest is row (a2) |
| `theories/Complex/CauchyRiemann.v` | differs, says so | the same, Theorem 2.3.1, p. 29, rendered | the header names the square for the disc and `ExcludedMiddle` for (b) |
| `theories/Complex/CSeriesAlgebra.v` | matches | none | cites no work |
| `theories/Complex/CPowerRemainder.v` | matches | the same, Theorem 8.1.2, p. 121, rendered | cites the theorem whose proof the bound serves; the bound is the file's own |
| `theories/Complex/CPowerDerivative.v` | overstated, reworded | the same, Theorem 8.1.2, p. 121, rendered | named the radius difference but not that the derived series' sum is a hypothesis, nor that its radius is only bounded below. Header, ledger and map row (b) now do; the rest is row (b2) |
| `theories/Complex/CIntegral.v` | differs, says so | the same, (4.1), p. 60, and Proposition 4.1.8 (a), (d), p. 63, rendered | the header names (a) and (d) on an interval, along a path in `CPathIntegral` and `CPathPrimitive` |
| `theories/Complex/CPath.v` | differs, says so | the same, section 4.1, p. 60, rendered | the header names C¹ without a nonzero derivative |
| `theories/Complex/CPathIntegral.v` | differs, says so | the same, Definition 4.1.1, p. 60, Proposition 4.1.8 (a)–(c), p. 63, rendered | the header names the one integral over the pieces and (b) missing; (b) is now row (c2) |
| `theories/Complex/CPathPrimitive.v` | differs, says so | the same, Proposition 4.1.8 (d), p. 63, Theorem 4.2.5 and Corollary 4.2.7, p. 65, rendered | the header names `F` differentiable only on the path and the bound `M` for the maximum |
| `theories/Complex/CCircle.v` | differs, says so | the same, Examples 4.1.7, p. 63, and 4.2.8, p. 65, rendered | the header names `cos` and `sin` for the exponential, and any `c` and `r` for the unit circle |
| `theories/Complex/CSegment.v` | matches | none | cites Tao for the segments of a triangle, no numbered result |
| `theories/Complex/CSegmentSplit.v` | matches | none | the same |
| `theories/Complex/CTriangle.v` | differs, says so | Tao, Math 246A Notes 3 (2016-10-02), the page's HTML, Theorem 8, 2026-11-07 | one step of the descent in Theorem 8's proof, as the header says |
| `theories/Complex/CGoursatNested.v` | differs, says so | the same | the nested triangles of the proof, on any closed convex set, as the header says |
| `theories/Complex/CGoursatConvex.v` | differs, says so | the same | Theorem 8 on a closed convex set where `f` has a derivative at every point, in place of an open `U`, as the header says |
| `theories/Complex/CHalfBall.v` | matches | none | cites no work |
| `theories/Complex/CGoursatVertex.v` | differs, says so | the same | the header says Theorem 8 has no exceptional point and the vertex case is written here |
| `theories/Complex/CGoursat.v` | differs, says so | the same | Theorem 8 on a disc with an exceptional point, as the header says |
| `theories/Complex/CDiscPrimitive.v` | overstated, reworded | the same, Corollary 13, and Beck, Marchesi, Pixton and Sabalka, edition 1.6, authors' PDF, Theorem 4.3.4, p. 68, rendered | said "Corollary 13 ... here the disc"; nothing named piecewise C¹ paths for rectifiable curves, or the missing equal integrals along paths with the same ends. Header, ledger and map row (a) now do; the rest is row (a2) |
| `theories/Complex/CWinding.v` | matches | none | cites no numbered result |
| `theories/Complex/CIntegralFormula.v` | differs, says so | Beck, Marchesi, Pixton and Sabalka, edition 1.6, authors' PDF, Theorem 4.4.1, p. 71, rendered, and Tao, Math 246A Notes 3 (2016-10-02), the page's HTML, Theorem 17 | the header names Beck's centre case and Tao's curve homotopic to a circle |
| `theories/Analysis/IntegralUniform.v` | matches | none | cites no work; the limit's integrability is a named hypothesis |
| `theories/Complex/CCoefficient.v` | differs, says so | Beck, Marchesi, Pixton and Sabalka, edition 1.6, authors' PDF, Corollary 8.1.13, p. 124, rendered, and Tao, Math 246A Notes 3 (2016-10-02), the page's HTML, Corollary 29 | the header names the coefficient for the derivative and the bound on the circle; the derivative form is now row (c2) |
| `theories/Complex/CAnalytic.v` | overstated, reworded | Beck, Marchesi, Pixton and Sabalka, edition 1.6, authors' PDF, Theorem 8.1.8, p. 123, rendered, and Tao, Math 246A Notes 3 (2016-10-02), the page's HTML, Corollary 20 | cited both; the statement is Tao's on a disc, where Beck's takes any simple closed path and gives one series on the whole disc. Header, ledger and map row (c) now say so; the rest is row (c2) |
| `theories/Complex/CAnalyticDeriv.v` | matches | Beck, Marchesi, Pixton and Sabalka, edition 1.6, authors' PDF, Theorems 8.1.2 and 8.1.8, pp. 121 and 123, rendered | cites the two theorems as the steps of its proof, as the header says |
| `theories/Complex/CPsIdentity.v` | differs, says so | Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, the proof of Theorem 8.2.1, p. 126, rendered, 2026-11-07 | the argument of the proof, as a lemma on power series, redone one coefficient at a time, as the header says; batch 32 corrected the verdict from "matches", a step of a proof being "differs, says so" as in batch 30 |
| `theories/Complex/CLiouville.v` | matches | the same, Corollary 5.3.4, p. 86, rendered | the statement is Beck's; the proof through the coefficients, as the header says |
| `theories/Analysis/IntegralPositive.v` | matches | none | cites no work |
| `theories/Complex/CIdentityDisc.v` | differs, says so | the same, Theorem 8.2.2 and Corollary 8.2.3, pp. 126–127, rendered | the header names the disc for Beck's region; the points avoid the limit, as in Corollary 8.2.3, where 8.2.2 has distinct points; the region form is now row (b2) |
| `theories/Complex/CMaxModulus.v` | overstated, reworded | the same, Corollary 4.4.2, pp. 71–72, and Theorem 8.2.4 and its proof, p. 127, rendered | cited Corollary 4.4.2 for the mean value, which the file has for `f` only, not for `Re f` and `Im f`, and named only "on a disc" for 8.2.4, whose maximum may be anywhere in a region. Header, docstring, ledger and map row (b) now say so; the rest is row (b2) |
| `theories/Complex/CPolyBound.v` | matches | the same, Proposition 5.3.1, p. 85, rendered | both bounds for `\|z\| ≥ R`, with a positive `R` |
| `theories/Complex/CFta.v` | matches | the same, Theorem 5.3.2, p. 85, rendered | a merely existing root of a polynomial with a nonzero coefficient past the constant at its degree |
| `theories/Complex/CSqrt.v` | matches | none | cites no work |
| `theories/Complex/COddRoot.v` | matches | none | cites no work |
| `theories/Complex/CRoot.v` | matches | none | cites no work, and says GWZ's sources were not read |
| `theories/Complex/KneserTop.v` | differs, says so | Geuvers, Wiedijk and Zwanenburg, "A Constructive Proof of the Fundamental Theorem of Algebra without using the Rationals", authors' preprint of the TYPES 2000 paper (16 pp.), Lemma 2 and its proof, p. 7, rendered, 2026-11-07 | the header names the exact maximum for theirs up to `ε` and an induction in place of the sequences `kⱼ`, `rⱼ`; `top_step` iterated gives their sequence, so no row is added |
| `theories/Complex/KneserMain.v` | matches | the same, Lemma 3, p. 8, rendered | `kneser_main` is Lemma 3 at degree `n + 1` |
| `theories/Complex/CPolySum.v` | matches | none | cites no work |
| `theories/Complex/Kneser.v` | matches | the same, Lemma 4 and its proof, pp. 9–11, rendered | Lemma 4 with their `q = 1 - 3^(-2n²-n)` in the proof |
| `theories/Algebra/PolyTranslate.v` | matches | none | cites no numbered result |
| `theories/Complex/KneserSeq.v` | differs, says so | the same, the proof of Lemma 5, (3) and (4), p. 11, rendered | one step of the proof, the sequence and its limit, as the header says; Lemma 5 itself is `KneserFta`'s |
| `theories/Complex/KneserFta.v` | matches | the same, Lemma 5, pp. 11–12, and Theorem 1 and its proof, pp. 12–13, rendered | `fta_monic` is Lemma 5 and `fta_nonconstant` Theorem 1, with `≠` for their apartness; the proof's differences are in the header |
| `theories/Complex/CAnnulus.v` | matches | Beck, Marchesi, Pixton and Sabalka, edition 1.6, authors' PDF, Theorem 8.3.5, p. 129, rendered, 2026-11-07 | cites the theorem for the annulus `A` only |
| `theories/Complex/CCircleJoint.v` | matches | none | cites no work |
| `theories/Complex/CCircleRadius.v` | differs, says so | the same, the proof of Theorem 8.3.5, p. 131, rendered | the step Beck takes from Theorem 4.3.4, on circles only and by differentiating under the integral, as the header says |
| `theories/Complex/CSeriesOutside.v` | differs, says so | the same, pp. 130–131, rendered | the proof's expansion of the integral over `γ₁`, as the header says |
| `theories/Complex/CLaurent.v` | matches | the same, Theorem 8.3.5, pp. 129–131, rendered | Beck's statement, with `b k = c₋ₖ₋₁` as the header says; the coefficients are named by their integrals, which `path_integral_exists` gives |
| `theories/Complex/CPrincipalPart.v` | differs, says so | the same, Definition 9.2.1, p. 144, rendered | cites the definition for `c₋₁` only; a principal part is defined by its integrals, as the header says |
| `theories/Complex/CResidue.v` | differs, says so | the same, Definition 9.2.1 and Theorem 9.2.2, p. 144, and Corollary 8.3.9, p. 131, rendered | the header names the residue as the integral around small circles, where Beck's is the coefficient `c₋₁` |
| `theories/Complex/CPoleRemoved.v` | matches | none | cites no work |
| `theories/Complex/CResidueTheorem.v` | overstated, reworded | the same, Theorem 9.2.2 and its proof, p. 144, rendered | named the circle, but not that the singularities are a given list, all inside the circle, where Beck proves that finitely many lie inside the path and allows others outside it. Header, docstring and ledger now say so; the rest is row (b2) |
| `theories/Complex/CArgument.v` | differs, says so | the same, Theorem 9.3.2 and its proof, p. 148, rendered | the header names the circle, no poles, zeros listed with repetition and the factorization a hypothesis; the rest is row (c3) |
| `theories/Complex/CRouche.v` | differs, says so | the same, Theorem 9.3.3 and its proof, p. 149, rendered | the header names the circle and the counts of given factorizations; the rest is row (c3) |
| `theories/Complex/CDiscCompact.v` | matches | none | cites no work |
| `theories/Complex/CZeroOrder.v` | differs, says so | the same, the proof of Theorem 9.3.2, p. 148, rendered | the factorization in the proof, on a disc, as the header says |
| `theories/Complex/CZerosFactor.v` | differs, says so | the same, the proof of Theorem 9.3.2, Theorem 9.3.3 and Example 9.3.4, pp. 148–149, rendered | Theorem 9.3.3 on a circle with counts that exist, the circle's hypotheses at every point of modulus `r`, as the header says; `zero_count_beck` is Example 9.3.4 |
| `theories/Complex/CPrincipalSeries.v` | differs, says so | the same, Definition 9.2.1, p. 144, rendered | cites the definition for `c₋₁` only, as the header says |
| `theories/Complex/CIsolatedSplit.v` | differs, says so | the same, Definition 9.2.1 and the proof of Theorem 9.2.2, p. 144, rendered | a step of the proof, the singularity split off by the Laurent series in place of moving the path, as the header says |
