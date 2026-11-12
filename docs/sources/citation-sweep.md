# Citation sweep

The owner's decision of 2026-11-07 (`docs/process/selecting-sources.md`,
item 0): check that every formal statement matches the numbered result its
header, docstring or ledger row cites, or that the citation names each
difference. The check is the one in `docs/process/review-checklist.md`.
Each file gets one row, with one verdict:

- **matches**: stated as the source states it;
- **differs, says so**: the citation names each added hypothesis, weaker
  conclusion, special case or proof step;
- **overstated, reworded**: the citation claimed more than the file
  proves, and this sweep reworded the header, docstring, ledger row and
  map row to say what it proves;
- **wrong result or page**: the citation names the wrong result,
  edition or page, corrected here;
- **source unread**: the work could not be read; a backlog line asks for
  it.

A row names the source's version and the locator read, and the date.

## Order

1. The files behind present map rows that were split (a row marked
   "split" whose state is present).
   A present row's state cell reads either `present` or `present: `
   followed by its files; batch 52 found eighteen files behind rows of
   the second form, section 17's (d5f3c1) to (e1), that batches 50 and
   51 had passed over.
2. The files whose ledger row mentions a hypothesis. Finished in batch
   100 (2026-11-08).
3. The rest, by map section.

The back-fill of 2026-11-11 gave the 92 verdicts "differs, says so" and
"overstated, reworded" recorded before batch 22 their remainders under
part (i): 43 files name an absent map row in their notes, 29 rows in all
in sections 13, 23 and 24. The other 49 differ by a representation, an
indexing, a weaker hypothesis, a generalisation, or a proof step whose
theorem is present, and leave no remainder. Their sections were not
reread for candidates.

A ledger row or header that says a work was "read through" a hint means
the work itself was not read: the second sweep batch found seven such rows
in section 23, and five of them cited statements stronger than the files'.
Treat them as high-risk.
The fourth batch found six more, in section 23's calculus of variations:
none overstated, but three cited the wrong page or result.
The forty-seventh batch found five more, in section 17's gluing rows:
none overstated, but one cited the wrong page and one the wrong section.

## Counts

| Verdict | Files |
| --- | --- |
| matches | 665 |
| differs, says so | 522 |
| overstated, reworded | 153 |
| wrong result or page | 110 |
| source unread | 10 |

## Report (2026-11-11)

Step (4), for the owner. The high-risk files are swept: those behind
split map rows (Order step 1) and those whose ledger row mentions a
hypothesis (Order step 2, finished in batch 100), in 101 batches from
2026-11-07 to 2026-11-11, with the back-fill of batch 101. That is 1,460
of the library's 2,953 files, not counting `Smoke.v`.

| Verdict | Files | Share |
| --- | --- | --- |
| matches | 665 | 45.5% |
| differs, says so | 522 | 35.8% |
| overstated, reworded | 153 | 10.5% |
| wrong result or page | 110 | 7.5% |
| source unread | 10 | 0.7% |

One file in ten claimed more than it proves, and one in thirteen named
the wrong result, edition or page; every one is now reworded or
corrected, and no theorem statement changed. Overstated files were most
frequent in `Measure/` (18 of 58), `Algebra/` (11 of 44), `MDP/` (4 of
13) and `Differential/` (22 of 167); `TypeTheory/` had 15 of 268. Wrong
citations were most frequent in `SyntheticHomotopy/` (23 of 111) and
`Categories/` (13 of 67).

What the literature holds that the library lacks: 98 absent map rows
marked "citation sweep", the remainders of results cited in part, and
331 unsorted candidates below. The ten unread sources each have a
backlog line.

Next, by item 0 of `docs/process/selecting-sources.md`: the
restructuring of `docs/process/restructuring.md`, then the batch that
sorts the candidates, then the rest of the files by map section, one
sweep batch between every two other batches.

## Timing

The first sweep batch (2026-11-07), section 23's seven remaining Teschl files behind split
rows, took from 09:24 to 09:30 by the session's clock, reading pp. 36–38 and 42–46 and
rendering four of them, then rewording five files, five ledger rows and two map rows. `make verify` then took seven minutes more. Files
citing one source the session already holds go at about one a minute; a new source adds the
time to get and read it.

## Candidates

Results near a cited one, in a section a sweep batch read, that the batch
did not check against the library (`docs/process/selecting-sources.md`,
item 0, part (ii)). One line each: locator, statement, the map node it
would extend. Unsorted; a later batch searches the library for each and
proposes map rows.

Avigad, Hölzl and Serafin, arXiv 1405.7012v3 (batch 22):

- section 4.2, p. 28, `char_distr_setsum`: the characteristic function of
  a finite sum of mutually independent variables is the product; section
  22, Characteristic functions (a1).
- section 4.2, p. 28, `char_approx3'`: for `E X = 0` and `Var X = σ²`,
  `|φ(t) - (1 - t²σ²/2)| ≤ (t²/6) E min(6X², |t| |X|³)`; section 22,
  Characteristic functions (a1).
- section 4.2, pp. 28–29, `std_normal_moment_even` and `_odd`: the
  standard normal's moments `E Z^{2k} = (2k)!/(2^k k!)` and
  `E Z^{2k+1} = 0`; section 22, Characteristic functions (a3).
- section 4.3, p. 29, Lévy's inversion theorem: for continuity points
  `a < b`, `μ(a, b] = lim_{T→∞} (1/2π) ∫_{-T}^{T} (e^{-ita} - e^{-itb})/(it) φ(t) dt`;
  section 22, Characteristic functions (b3).

Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), p. 88 (batch 22):

- Theorem 1.36, Skorokhod's representation: `Xₙ → X` in distribution
  gives `Yₙ =ᵈ Xₙ`, `Y =ᵈ X` with `Yₙ → Y` almost surely; section 22,
  Characteristic functions (c2).
- Theorem 1.38, the central limit theorem for iid variables with
  `0 < σ² < ∞`, by characteristic functions; section 22, The delta
  method (a).

Mathlib, commit 56a00585 (batch 22):

- `MeasureTheory/Measure/IntegralCharFun.lean`, `integral_charFun_Icc`:
  `∫_{-r}^{r} φ = 2r ∫ sinc(r x) dμ`; section 22, Characteristic functions
  (c3a).
- the same file, `measureReal_abs_dual_gt_le_integral_charFunDual`: the
  truncation bound in a normed space, through a dual vector; section 22,
  Characteristic functions (c3a).
- `MeasureTheory/Measure/LevyConvergence.lean`,
  `ProbabilityMeasure.tendsto_iff_tendsto_charFun`: weak convergence iff
  pointwise convergence of characteristic functions, in a finite
  dimensional inner product space; section 22, Characteristic functions
  (c4).

Batch 23:

- Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, p. 25, the
  Portmanteau theorem's items 2 and 4: `∫ f dμₙ → ∫ f dμ` for bounded `f`
  continuous almost everywhere, and `μₙ(A) → μ(A)` for Borel `A` with
  `μ(∂A) = 0`; section 6, Convergence in distribution (b).
- the same, p. 25, Skorokhod's theorem, as Gentle's Theorem 1.36 above;
  section 22, Characteristic functions (c2).
- Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), p. 222,
  Corollary 3.1.1: the order statistics of a sample from a distribution
  dominated by a σ-finite measure are sufficient (and, he remarks, without
  the domination); section 22, Sufficiency (b4).
- the same, p. 264, Definitions 3.12 and 3.13: a rule dominating another,
  and admissible rules; section 22, Sufficiency (b1).

Batch 24:

- Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), p. 518,
  Example 7.4: the binomial test of `π = 1/4` against `π = 3/4` with
  `n = 30` at `α = 0.05` has `c = 3⁻⁴` and `γ = (α - α₋)/(α₊ - α₋)`;
  section 22, The Neyman–Pearson lemma (a).
- the same, p. 57, (1.125): the density of `h(X)` is
  `p_X(h⁻¹(y)) |J_{h⁻¹}(y)|`, and of `AX` is `f_X |det A⁻¹|`; section 22,
  The normal family (d2b1).
- the same, p. 59, Table 1.1's other rows: sums of independent Poisson,
  Bernoulli, binomial, geometric, negative binomial, exponential and gamma
  variables, and of `χ²_{νᵢ}`; and the inverse Gaussian sum below it;
  section 22, The normal family (c).
- the same, p. 59, (1.129): the density of a product,
  `f_U(u) = ∫ f_X(u/v) f_Y(v) v⁻¹ dv`; section 22, The normal family (d4a).
- the same, p. 432, Theorem 5.12: any two of Theorem 5.11's (a)–(c) give
  `rank A = Σ rank Aᵢ`; section 22, The normal family (d3b).
- the same, p. 841, Table A.3: the t law's mean `0` and variance
  `ν/(ν - 2)`, the F law's mean and variance, the noncentral χ² variance
  `2(ν + 2λ)`, the Wishart, noncentral t and noncentral F densities;
  section 22, The normal family (d3a), (d4b) and (d4c).

Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), and Durrett,
*Probability: Theory and Examples*, 5th edition (version of January 11,
2019) (batch 25):

- Gentle, p. 24, Theorem 1.11: `X₁, …, X_k` are independent iff
  `σ(X₁), …, σ(X_k)` are; section 22, The normal family (d3d2).
- the same, p. 24, Definition 1.19: exchangeable random variables, whose
  joint law is unchanged by permuting them; section 22, The normal family
  (d2a).
- the same, p. 60, (1.132): the characteristic function of a sum of `n`
  independent copies of `X` is `φ_X(t)ⁿ`; section 22, The normal family
  (d1).
- the same, p. 186: the matrix normal `MN_{n×m}(M, Ψ, Σ)`, its density,
  and `V(vec X) = Ψ ⊗ Σ`; section 22, The normal family (d2b2).
- Durrett, p. 46, Theorem 2.1.6: Dynkin's π–λ theorem; section 22, The
  normal family (d3d2).
- the same, p. 47, Theorem 2.1.8: `X₁, …, X_n` are independent when
  `P(X₁ ≤ x₁, …, X_n ≤ x_n) = Π P(Xᵢ ≤ xᵢ)` for all `xᵢ ∈ (-∞, ∞]`;
  section 22, The normal family (d3d2).

Poisat, *Introduction to Large Deviations* (lecture notes, Paris-Dauphine,
dated December 19, 2025), and Gentle, pp. 337–338 (batch 26):

- Poisat, p. 3, Exercise 2: (1.3) gives `E|X₁|ᵏ < ∞` for every `k`;
  section 22, Large deviations (a).
- the same, p. 3, step (1) of the lower bound: `M` and `log M` twice
  differentiable, `E_λ X₁ = (log M)'(λ)`, `V_λ(X₁) = (log M)''(λ)`;
  section 22, Large deviations (b2).
- the same, p. 4, Exercise 4: Theorem 1.1 for lower deviations,
  `P(Sₙ ≤ an)` with `a < E X₁`; section 22, Large deviations (b3).
- the same, p. 4, Exercise 6: `M` and `log M` smooth, `log M` convex,
  `I` convex where finite; section 22, Large deviations (a).
- the same, p. 4, Exercise 7: `E f(Z) g(Z) ≥ E f(Z) E g(Z)` for
  non-increasing `f`, `g` (1.8), and `P_λ(X₁ ≤ x) ≤ P(X₁ ≤ x)` for
  `λ > 0`; section 22, Large deviations (b2).
- Gentle, p. 337, (4.22)–(4.23): the general conjugate prior for a
  density in the exponential class; section 22, Bayesian inference (a).
- the same, p. 338, Table 4.1's other rows: geometric–beta,
  normal–normal, normal–inverted gamma, uniform–Pareto and
  exponential–inverted gamma; section 22, Bayesian inference (a).

Wellner, Statistics 581 handout "Revision of Section 4.4: Consistency of
Maximum Likelihood Estimates" (2001-11-30); Balakrishnan, CMU 36-705
Lecture 19 (Fall 2019); Gentle, pp. 136–138 (batch 27):

- Wellner, p. 2, Theorem 1 (Le Cam): for compact `Θ`, `f(x, ·)`
  continuous and `|f| ≤ F` with `E F < ∞`,
  `sup_θ |ℙₙ f(·, θ) - P f(·, θ)| → 0` almost surely; section 22,
  Maximum likelihood (a2).
- the same, p. 2, Theorem 2: under (a)–(d),
  `limsup sup_θ ℙₙ f(·, θ) ≤ sup_θ P f(·, θ)` almost surely; section 22,
  Maximum likelihood (a2).
- the same, p. 4, Lemma 1: under Theorem 2's conditions
  `g(θ) = P f(·, θ)` is upper semicontinuous; section 22, Maximum
  likelihood (a1).
- Balakrishnan, p. 19-4, Example: for `Exp(θ)` the estimator `1/X̄`
  with `θ̂ - θ → N(0, θ²/n)`; section 22, Maximum likelihood (b2b2).
- Gentle, p. 136, (1.290): the Dvoretzky–Kiefer–Wolfowitz–Massart
  inequality `Pr(sup_x √n |Fₙ(x) - F(x)| > z) ≤ 2e^{-2z²}`; section 22,
  The Glivenko–Cantelli theorem.
- the same, p. 138, Theorem 1.72: `F ∈ L¹` gives
  `‖Fₙ - F‖_p → 0` with probability one (its proof is a placeholder in
  this PDF); section 22, The Glivenko–Cantelli theorem.

Gentle, pp. 43, 170, 222, 234 and 518 (batch 28):

- Gentle, p. 222: a statistic of which a sufficient statistic is a
  measurable function is sufficient (stated as an exercise); section 22,
  Sufficiency (a).
- the same, p. 222, Corollary 3.1.1: the order statistics of a sample
  from a dominated distribution are sufficient; section 22,
  Sufficiency (b4).
- the same, p. 234, the proof of Lemma 3.7.2: the covariance inequality
  `V(Y) ≥ Cov(Y, Z)² / V(Z)` and its vector form
  `V(T) ≥ Cov(T, S)ᵀ V(S)⁻¹ Cov(T, S)`; section 22, Fisher
  information (b2).
- the same, p. 518, Example 7.4: the most powerful Bernoulli test of
  `π = 1/4` against `3/4` with `n = 30`, `c = 3⁻⁴` and `γ` from
  (7.16)–(7.18); section 22, The Neyman–Pearson lemma (a).

Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, pp. 24–29, 60–65 and 121 (batch 29):

- Beck, p. 28, Proposition 2.2.8: for open `G`, `H` and a bijection
  `f : G → H` with inverse `g` continuous at `w₀`, `f` differentiable at
  `g (w₀)` with `f' (g (w₀)) ≠ 0` gives `g' (w₀) = 1 / f' (g (w₀))`;
  section 25, Holomorphic functions (a).
- the same, p. 28, Proposition 2.2.6: a map holomorphic at `a` with
  `f' (a) ≠ 0` preserves the angle between smooth paths through `a`;
  section 25, Holomorphic functions (a).
- the same, p. 27, Example 2.2.4: `z ↦ z̄` is nowhere differentiable;
  section 25, Holomorphic functions (a).
- the same, p. 65, Example 4.2.3: `sin` is an antiderivative of `cos` on
  `C`; and Example 4.2.4: `Log` is one of `1 / z` on `C ∖ R≤0`; section 25,
  Holomorphic functions (c).
- the same, p. 121, Example 8.1.3: the series `Σ zᵏ / k!` equals `exp z`,
  by Theorem 8.1.2 and a vanishing derivative; section 25, Holomorphic
  functions (b).

Tao, Math 246A Notes 3 (2016-10-02), Theorem 8 to Corollary 29, and Beck,
edition 1.6, pp. 68, 71 and 123–124 (batch 30):

- Tao, Corollary 11: on a convex open set, the integral of a holomorphic
  map round every closed polygonal path is zero; section 25, Cauchy's
  theorem for a disc (a).
- Beck, p. 71, Corollary 4.3.10: an entire map's integral round every
  piecewise smooth closed path is zero; section 25, Cauchy's theorem for a
  disc (a).
- Beck, p. 124, Corollary 8.1.10: the power series of a map holomorphic
  on `G` about `z₀` has radius at least the distance from `z₀` to `∂G`;
  section 25, Cauchy's theorem for a disc (c).
- the same, p. 124, Corollary 8.1.12: `f⁽ᵏ⁾ (w) = k! / (2πi) ∫ f (z) /
  (z - w)ᵏ⁺¹ dz` round a positively oriented simple closed path about `w`
  homotopic to `0`; section 25, Cauchy's theorem for a disc (c).
- the same, p. 124, Example 8.1.11: the series of `1 / (z² + 1)` about
  `0` is `Σ (-1)ᵏ z²ᵏ`, with radius `1`; section 25, Cauchy's theorem for a
  disc (c).

Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, pp. 71–72, 85–86 and 126–127, and Geuvers, Wiedijk and Zwanenburg, "A Constructive Proof of the Fundamental Theorem of Algebra without using the Rationals", authors' preprint of the TYPES 2000 paper (16 pp.), pp. 7–13 (batch 31):

- Beck, p. 126, Corollary 8.2.3: maps holomorphic on a region that agree
  at `aₖ → w ∈ G`, `aₖ ≠ w`, are equal on `G`; section 25, Liouville (b).
- the same, p. 127, Corollary 8.2.5: for `f` holomorphic on a bounded
  region and continuous on its closure, `sup_G |f| = max_∂G |f|`;
  section 25, Liouville (b).
- the same, p. 127, Corollary 8.2.6: the minimum modulus theorem, `|f|`
  has no weak relative minimum at `a` unless `f (a) = 0`; section 25,
  Liouville (b).
- the same, p. 127, Corollary 8.2.7: a nonconstant harmonic map on a
  region has no weak relative maximum or minimum; section 25, Liouville (b).
- the same, p. 86: every polynomial factors into linear terms `z - a`;
  section 25, The fundamental theorem of algebra (a).
- the same, p. 86, Example 5.3.3: `2x⁴ + 5x² + 3 = (x + i)(x - i)(√2 x +
  √3 i)(√2 x - √3 i)`; section 25, The fundamental theorem of algebra (a).
- GWZ, p. 12, Lemma 6 and Corollary 1: a polynomial of degree at most `n`
  is apart from zero at one of any `n + 1` distinct points, so a
  nonconstant one is apart from zero somewhere; section 25, The
  fundamental theorem of algebra (b3).

Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, pp. 129–131, 144 and 148–149 (batch 32):

- Beck, p. 129, Example 8.3.4: `1 / sin z = z⁻¹ + z / 6 + 7 z³ / 360 +
  31 z⁵ / 15120 + ⋯` for `0 < |z| < π`; section 25, Laurent series (a).
- the same, p. 131, Corollary 8.3.7: two Laurent series that converge to
  the same function on an annulus have the same coefficients; section 25,
  Laurent series (a).
- the same, p. 131, Corollary 8.3.8: a map holomorphic on `G ∖ {z₀}` has a
  Laurent series about `z₀` converging for `0 < |z - z₀| < R`, with `R` at
  least the distance from `z₀` to `∂G`; section 25, Laurent series (a).
- the same, p. 148, Definition 9.3.1: `f` is meromorphic on a region if it
  is holomorphic there except for poles; section 25, Laurent series (c1).

Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, pp. 241, 340, 344 and 355; Lebl, *Basic Analysis II*, version 6.3, pp. 199, 202 and 204; and C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021), complete notes from OCW, pp. 83, 85 and 87 (batch 33):

- Axler, p. 355, before 11.30: the Fourier series of a function in
  `L² (∂D)` converges to it almost everywhere (Carleson), named and not
  proved there; section 26, Fourier series (c2).
- the same, p. 355, the proof of 11.30: twice continuously differentiable
  functions are dense in `L² (∂D)`; section 26, Fourier series (b3).
- Lebl, p. 202, after Theorem 11.8.10: `f` continuously differentiable at
  `x` gives convergence at `x` (an exercise); section 26, Fourier series
  (c1).
- the same, p. 204, the proof of Theorem 11.8.13 through Exercise 11.7.8:
  trigonometric polynomials approximate a continuous `2π`-periodic
  function uniformly, by Stone–Weierstrass; section 26, Fourier series
  (b2).
- the notes, p. 85, after Theorem 174: a continuous periodic function
  whose Fourier series diverges at a point; section 26, Fourier series
  (c1).
- the notes, p. 87, the proof of Theorem 177 through Proposition 176:
  `‖σ_N f‖₂ ≤ ‖f‖₂`; section 26, Fourier series (b2).

Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, pp. 171, 205 and 363–376 (batch 34):

- Axler, pp. 363–364, Example 11.48: the transforms of `χ_[b, c]` and of
  `e^{−2π|x|}`, the latter `1 / (π (t² + 1))`; section 26, Fourier
  transform (a2).
- the same, p. 364, after 11.49, Exercise 8: a formula for the `n`th
  derivative of `f̂`; section 26, Fourier transform (a3).
- the same, p. 367, 11.56–11.58: the transform of `e^{−2πy|t|} e^{2πixt}`
  is `y / (π ((t − x)² + y²))`; section 26, Fourier transform (a3).
- the same, p. 374, after 11.76: if `f` and `f̂` are in `L¹ (R)`, `f`
  agrees almost everywhere with a uniformly continuous function; and
  Example 11.78, the transform of `P_y` is `e^{−2πy|x|}`; section 26,
  Fourier transform (a4b).
- the same, p. 375, 11.81: convolution on `L¹ (R)` is associative, by
  injectivity of the transform; section 26, Fourier transform (a4b).
- the same, p. 171, Exercise 14 (c): the extension can fail when the
  target is only a normed space; and Exercise 13, the completion of a
  normed space is a Banach space; section 26, Fourier transform (b2).

Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, pp. 163–169 (batch 35):

- Axler, p. 163, Example 6.34: `‖·‖₁` and `‖·‖∞` on `Fⁿ`, `‖·‖₁` on
  `ℓ¹`, the sup norm on the bounded functions `b(X)` and `∫|f|` on
  `C([0, 1])` are norms; section 27, normed spaces (a1).
- the same, p. 165, Examples 6.38–6.39: `ℓ¹` with `‖·‖₁` is a Banach
  space; `C([0, 1])` with `∫|f|`, and `ℓ¹` with the sup norm, are not;
  section 27, normed spaces (a1).
- the same, p. 166, 6.40–6.41: a normed space is a Banach space exactly
  when every series with `Σ ‖gₖ‖ < ∞` converges; section 27, normed
  spaces (a1).
- the same, p. 167, Example 6.44: `(T f) (x) = x² f (x)` on `C([0, 3])`
  is bounded with `‖T‖ = 9`; section 27, normed spaces (a2).
- the same, p. 168, Example 6.45: `(a₁, 2a₂, 3a₃, …)` on the finitely
  supported sequences with the sup norm is linear and not bounded;
  section 27, normed spaces (a2).

Coq-HoTT at `fd312335`, agda-unimath at `75518656`, the HoTT Book, Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1, and Licata and Finster, LICS 2014 (batch 36):

- Coq-HoTT `Homotopy/ClassifyingSpace/Core`, `ClassifyingSpace_rec_hset`:
  a map `B G -> P` into a set from a point and a loop for each element;
  section 31, homotopy groups (b).
- Coq-HoTT `Pointed/Loops`, `loops_prod` and `iterated_loops_prod`:
  `Ωⁿ (X × Y) ≃* Ωⁿ X × Ωⁿ Y`; section 31, homotopy groups (a).
- the same, `loops_inv` and `is1natural_loops_inv`: reversal a pointed
  self-equivalence of `loops A`, natural in `A`; section 31, homotopy
  groups (a).
- the same, `hfiber_fmap_loops` and `istrunc_fmap_loops`: the fibres of
  `Ω f`, so `Ω` lowers the truncation level of a map; section 31,
  homotopy groups (a).
- the same, `equiv_loops_image`: `Ω` of the `(n+1)`-image of `f` is the
  `n`-image of `Ω f`; section 31, homotopy groups (a).
- agda-unimath `acyclic-types`,
  `is-contr-pointed-endomaps-loop-space-is-acyclic-loop-space`: for `ΩA`
  acyclic, the pointed maps `ΩA →* ΩA` are contractible; section 31,
  acyclic maps and types (a).
- agda-unimath `eckmann-hilton-argument`, `eckmann-hilton-interchange-Ω²`
  and the interchange connections: Eckmann–Hilton from the interchange
  law; section 31, Eckmann–Hilton 3-loops (a).
- agda-unimath `dependent-universal-property-pushouts`,
  `uniqueness-dependent-universal-property-pushout` and
  `dependent-pullback-property-dependent-universal-property-pushout`;
  section 31, descent (a).
- agda-unimath `equivalences-descent-data-pushouts`,
  `inv-equiv-descent-data-pushout` and
  `extensionality-equiv-descent-data-pushout`; section 31, descent (a).
- agda-unimath `epimorphisms`, `universal-property-pushout-is-epimorphism`:
  `f` an epimorphism exactly when the codiagonal cocone under `f, f` is a
  pushout; section 31, acyclic maps and types (a).
- the HoTT Book, first edition, p. 282, Lemma 8.5.5: the multiplications
  of a connected H-space are equivalences; and p. 283, Lemma 8.5.8, the
  H-space structure on `S¹`; section 31, homotopy groups (d3a).
- arXiv 2301.02636v1, p. 7, Proposition 2.14: `Sⁿ` merely admits an
  H-space structure exactly when `[ιₙ, ιₙ] = 0`, so not for even
  `n > 0`; and Corollary 2.16, `π₅ (S³) → π₆ (S⁴)` an isomorphism;
  section 31, homotopy groups (d3a).
- Licata and Finster, LICS 2014, authors' PDF, p. 6, Theorem 4.3:
  `π₂ (ΣA) = π₁ (A)` for a 0-connected 1-type `A` with an h-structure;
  section 31, homotopy groups (d2).

Coq-HoTT at `fd312335`, Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1, Lurie's *Higher Topos Theory* (April 9, 2017) and *Higher Algebra* (September 18, 2017), and Escardó, arXiv 1903.01211v4 (batch 37):

- arXiv 2301.02636v1, Example 2.28, p. 9: `HSpace(S¹) ≃ 1` and
  `HSpace(S³) ≃ Ω⁶S³`; section 32, H-spaces (b).
- arXiv 2301.02636v1, Proposition 2.29, p. 9: for `α : πₘ(Sⁿ)`, `m, n ≥ 2`,
  the evaluation fibration of the component of `α` merely has a section
  iff the Whitehead product `[α, ιₙ]` vanishes; section 32, H-spaces (b).
- arXiv 2301.02636v1, Lemma 2.30, p. 9: if `HSpace(A)` is contractible, its
  structure is coherently abelian; section 32, H-spaces (b).

Coq-HoTT at `fd312335`, Christensen, Opie, Rijke and Scoccola, arXiv 1807.04155v4, Christensen, arXiv 2109.06670v3, and Kraus, Escardó, Coquand and Altenkirch, arXiv 1610.03346v2 (batch 38):

- arXiv 1807.04155v4, Lemma 2.19, p. 9: every family of `L`-local types
  over `X` extends uniquely along `X → L′X`; section 32, Modalities (a).
- arXiv 2109.06670v3, Proposition 2.8, p. 5: for `n ≥ 0`, an `n`-truncated
  `X` is small iff `π₀(X)` and every `πᵢ(X, x)` are; section 32,
  Universes (a).

Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), Artin, *The Gamma Function* (transl. Butler, 1964), van Handel's APC 550 notes (2016), Avigad, Hölzl and Serafin, arXiv 1405.7012v3, and Ross, arXiv 1109.1880v1 (batch 39):

- Flajolet and Sedgewick, p. 4: `log n! ∼ n log (n / e)`; section 5, The
  Gamma function (e1).
- Flajolet and Sedgewick, p. 744: `Γ (−1/2) = −2√π`; section 5, The Gamma
  function (b3).
- Flajolet and Sedgewick, p. 744: `Γ` continued to the plane, with residue
  `(−1)ᵐ / m!` at `−m`; section 5, The Gamma function (b4).
- Flajolet and Sedgewick, p. 747, Note B.9: the duplication formula
  `2^(2s−1) Γ s Γ (s + 1/2) = √π Γ (2s)`; section 5, The Gamma function (c2).
- Flajolet and Sedgewick, p. 747: `Γ (s + 1) = sˢ e⁻ˢ √(2πs) e^(θ/(12s))`,
  `0 < θ < 1`, for `s ≥ 1`; section 5, The Gamma function (e2).
- Flajolet and Sedgewick, p. 747, Note B.10: `B (p, q) = ∫₀^∞ y^(p−1) /
  (1 + y)^(p+q) dy` and the trigonometric form; section 5, The Gamma
  function (d2).
- Artin, Theorem 1.6, p. 7: products and positive limits of log-convex
  functions are log-convex; section 5, The Gamma function (c1).
- Artin, Theorems 1.9 and 1.10, p. 10: `∫ φ t^(x−1) dt` log-convex for
  positive continuous `φ`; `f (x + c)` and `f (c x)` log-convex with `f`;
  section 5, The Gamma function (c1).
- Artin, p. 19: `g = g 1 · Γ` for any `g` with (1) and (2) of Theorem
  2.1; section 5, The Gamma function (c2).
- Artin, (2.14), p. 19: `Γ (1/2) = √π` from `B (1/2, 1/2)` by `t = sin² φ`;
  section 5, The Gamma function (d2).
- van Handel, Lemma 3.7 and Corollary 3.9, p. 51: Azuma's lemma for
  conditionally subgaussian increments, and Azuma–Hoeffding with
  `Aₖ ≤ Δₖ ≤ Bₖ`; section 6, Concentration (b1).
- van Handel, Example 3.10 and Theorem 3.11, p. 52: Hoeffding for averages;
  McDiarmid with variance proxy `¼ Σ ‖Dₖ f‖²`; section 6, Concentration (d).
- Avigad, Hölzl and Serafin, pp. 25–26: Skorohod's theorem; a measure has
  countably many atoms; section 6, Convergence in distribution (c).
- Ross, Proposition 3.21, p. 30: the zero-bias version of a sum; section
  6, The central limit theorem (c).

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- UniMath `Core.Functors`, line 907, `isaprop_essentially_surjective`;
  `Equivalences.Core`, line 207, `adj_equivalence_from_right_adjoint`,
  and line 534, an adjoint equivalence of univalent categories is an
  equivalence on objects; section 7, Equivalences of categories (a).
- UniMath `Monoidal.Categories`, line 975, `leftwhiskering_fullyfaithful`:
  `I ⊗ -` is fully faithful; section 7, Monoidal categories (c).
- UniMath `Monoidal.Functors`, lines 205–245: the inverse laws of a
  monoidal functor; section 7, Monoidal categories (b).
- UniMath `Limits.Kernels`, line 494, `KernelCompMonic`; `Limits.Zero`,
  line 160, `ZIsoToisZero`; section 7, Additive and abelian categories (a).
- UniMath `PreAdditive`, line 244, `PreAdditive_cancel_inv`; section 7,
  Additive and abelian categories (b).
- UniMath `Limits.BinDirectSums`, line 607, a binary product in a
  preadditive category is a direct sum, and line 854, `A ⊕ 0 ≅ A`;
  section 7, Additive and abelian categories (c).
- UniMath `Abelian`, line 378, monics have pullbacks, and line 1114, the
  map `CoIm f → Im f` is an isomorphism; section 7, Additive and abelian
  categories (d).
- UniMath `AbelianPushoutPullback`, lines 75–316: the pushout of a monic
  is monic and a pullback, the pullback of an epi a pushout;
  `PseudoElements`, line 368, monic iff pseudo-injective;
  `ShortExactSequences`, line 1007, `LeftShortExact_Equalizer`; section
  7, Additive and abelian categories (e).
- Coq-HoTT `Pointed/Core`, lines 1035–1095: `pointify`, left adjoint to
  the forgetful functor, and `pHom`, `pfmap`; section 7, Wild categories (h).
- Coq-HoTT `Categories.Adjoint.HomCoercions`, lines 100–115: the unit's
  universal property is a proposition; section 7, Adjunctions (b).
- Coq-HoTT `AbGroups.AbelianGroup`, line 77, `equiv_path_abgroup_group`:
  paths in `AbGroup` are paths in `Group`; section 9, Short exact sequences
  of abelian groups (a).
- Coq-HoTT `AbGroups.AbelianGroup`, lines 213–245, transport of a
  homomorphism along `equiv_path_abgroup phi` is composition with `phi` or
  its inverse; section 9, Short exact sequences of abelian groups (a).
- Coq-HoTT `AbGroups.AbelianGroup`, line 298, `ab_cokernel_embedding_rec`,
  and line 309, `grp_issurj_epi_ab`, an epimorphism into an abelian group
  surjective under Univalence; section 9, Abelian groups (b).
- Coq-HoTT `AbGroups.Biproduct`, lines 325–330, `ab_triagonal_twist` and
  `ab_cotriagonal_twist`; section 9, Short exact sequences of abelian
  groups (b).
- Mathlib `GroupTheory.Sylow`, line 699,
  `exists_subgroup_card_pow_prime_le_le`: a subgroup of order `pⁿ` between
  `H` and `L`; section 9, Group structure (b).
- Mathlib `GroupTheory.Solvable`, line 187, products of solvable groups
  solvable, and line 283, `Equiv.Perm.not_isSolvable_fin_5`; section 9,
  Group structure (d).
- Mathlib `GroupTheory.Nilpotent`, line 1288, `IsPGroup.isNilpotent`, and
  line 1082, `Group.isNilpotent_prod`; section 9, Group structure (d2).
- Mathlib `Order.JordanHolder`, line 82, a weakly lower modular lattice a
  Jordan–Hölder lattice; line 175, `CompositionSeries.total`; line 289,
  `Equivalent.smash`; section 9, Group structure (c).
- Mathlib `Algebra.Group.Subgroup.Pointwise`, line 264,
  `set_mul_normalizer_comm`, and line 318, `mul_inf_assoc` (Dedekind's
  modular law); section 9, Group structure (c2).
- Mathlib `GroupTheory.QuotientGroup.Basic`, line 29, `comapMk'OrderIso`:
  the correspondence theorem; section 9, normal subgroups and the
  isomorphism theorems.
- Mathlib `RingTheory.ZMod.UnitsCyclic`, line 326, `ZMod.isCyclic_units_iff`:
  `(ZMod n)ˣ` cyclic exactly for `n` in 0, 1, 2, 4, `pᵐ`, `2pᵐ`; section 10,
  Elementary number theory II (a2).
- Mathlib `GroupTheory.Exponent`, line 529, `Group.exponent_dvd_card`;
  section 10, Elementary number theory II (a2).
- Mathlib `NumberTheory.LegendreSymbol.Basic`, lines 166–170, 250, 279:
  `(a/p)² = 1`, `prime_dvd_of_eq_neg_one`, `at_neg`; section 10,
  Elementary number theory II (b).
- Mathlib `LegendreSymbol.QuadraticReciprocity`, lines 65–80, `at_neg_two`
  and `exists_sq_eq_neg_two_iff`; lines 133–164, reciprocity by residues
  mod 4 and the square criteria; section 10, (b2) and (b3).
- Axler, 4th ed., 3.28, p. 65: more equations than variables, some
  constant terms unsolvable; section 11, Gaussian elimination.
- Axler, 4th ed., exercises 3F.31 and 3F.33, pp. 117–118: `null i′ = U⁰`,
  `range i′ = U′`, and `(V/U)′ ≅ U⁰`; section 11, Dual spaces (b).
- Treil (2017-09-04), ch. 2, Prop. 3.2, p. 48: an independent system in
  `Fⁿ` has at most `n` vectors; section 11, Dimension and rank–nullity (a).
- Tao (2011), Exercise 1.3.13, p. 66: `∫ f` the measure of the region
  under the graph of `f ≥ 0`; section 13, Integration on `R`ⁿ (a1).
- Tao (2011), Exercise 1.2.23, p. 42: Lebesgue measure the only
  translation-invariant measure on `Rᵈ` giving `[0, 1]ᵈ` measure 1;
  section 13, Integration on `R`ⁿ (a3).
- Tao (2011), Exercise 1.1.15, p. 12: a translation-invariant finitely
  additive measure on Jordan sets is `c m`; section 13, Integration on
  `R`ⁿ (a3).
- Tao (2011), Exercise 1.7.21, p. 199: associativity of product
  σ-algebras and product measures; section 13, Integration on `R`ⁿ (a1).
- Tao (2011), Exercise 1.7.4 (ii), p. 185: for a finitely additive `μ₀`,
  countable subadditivity suffices for a pre-measure; section 13, the
  Carathéodory extension theorem (a).
- Tao (2011), Exercise 1.7.8, p. 188: σ-finiteness cannot be dropped in
  Exercise 1.7.7; section 13, the Carathéodory extension theorem (b).
- Durrett, 5th ed., Lemma 1.1.7, p. 4: the finite disjoint unions of a
  semialgebra's members form an algebra; section 13, the Carathéodory
  extension theorem (c1).
- Axler (2020), 9.33, p. 270: `h dμ ≪ μ`; section 13, the Radon–Nikodym
  theorem (b1).
- Axler (2020), Exercise 7A.23(b), p. 201: dilation `f(tx)` continuous
  in `Lᵖ` at `t = 1`; section 13, Density in `Lᵖ` (d).
- Axler (2020), Exercise 7A.16, p. 200: on a finite measure space
  `‖f‖ₚ → ‖f‖∞` as `p → ∞`; section 13, `Lᵖ` spaces.
- Axler (2020), the remark after 3.46, p. 97: `‖g‖₁ = Σ |aₖ| |Iₖ|` for a
  step function on disjoint intervals; section 13, Density in `Lᵖ` (b2).
- Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 5,
  p. 27: cartesian closed categories equivalent to small contextual scwfs
  with `N₁`-, `×`- and `⇒`-structures; section 17, Models of dependent
  type theory (e3b2).
- Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, Proposition 2.3
  (2), (3), p. 5: a monad morphism restricts to a relative monad morphism,
  and restriction a functor `Mon(C) → RMon(J)`; section 17, Syntax with
  binding (d).
- The same, Theorem 3.5, p. 17: `RMon(J) ≅ SkewMon` as categories;
  section 17, Syntax with binding (c2).
- Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, p. 12: the
  initial ucwf is contextual; p. 18: so is the free scwf over a set;
  section 17, Models of dependent type theory (e3a), (e3b1).
- The same, p. 36: a democratic cwf has an `N₁`-structure; section 17,
  Models of dependent type theory (d1).
- Jacobs (1999), p. 614, examples (ii), (iii): the simple comprehension
  category of a category with products, and the subobject one; section
  17, Models of dependent type theory (c3).
- Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 7,
  p. 34: the free cwf `T` on one base type bi-initial among cwfs with a
  base type under pseudo cwf-morphisms; section 17, Models of dependent
  type theory (e3c1b2).
- The same, p. 35, after Definition 24: with extensional identity types,
  `r_{A,a}[γ] = r_{A[γ],a[γ]}`, forced by reflection; section 17, Models
  of dependent type theory (d1).
- The same, p. 36, after Definition 26: a contextual cwf with `N₁`- and
  Σ-structures is democratic, and `Γ · A · B ≅ Γ · Σ(A, B)` in any cwf
  with a Σ-structure; section 17, Models of dependent type theory (d1).
- The same, p. 40, after Definition 29: a pseudo cwf-morphism preserving
  application preserves abstraction; section 17, Models of dependent type
  theory (e3c3c5).
- The same, Theorem 11, p. 43: the base category of
  `T^{Iext,N₁,Σ,Π,o}` the bifree locally cartesian closed category on one
  object; Theorem 12, p. 44: its equality undecidable; section 17, Models
  of dependent type theory (e3c3c5).
- Hofmann, "Syntax and semantics of dependent types" (1997), preprint,
  section 2.1.6, p. 13: rule U-N, a code of the natural numbers in the
  universe, with `El (N̂) = N` as the economic form; section 17, Models of
  dependent type theory (d5).
- The same, pp. 13-14: rules U-∀, U-∀-I, U-∀-E, U-∀-C, impredicative
  quantification in the universe; section 17, Models of dependent type
  theory (d6).
- The same, section 3.5, p. 41: the soundness clauses for context and
  type equality, `[[Γ]] = [[Δ]]` and `[[Γ; σ]] = [[Γ; τ]]`, and the
  substitution lemma on p. 42 relating syntactic and semantic
  substitution; section 17, Models of dependent type theory (e3c2c).
- The same, section 4.2, p. 46: Π-types in the presheaf model, an element
  of `Π(σ, τ)` at `(I, γ)` a natural family over later stages
  `w : J → I`; section 17, Models of dependent type theory (e1).
- Fiore, "Semantic analysis of normalisation by evaluation for typed
  lambda calculus", PPDP 2002, author's copy, Proposition 6, p. 8: the
  forgetful functor from the glueing category to `S` preserves the
  cartesian closed structure; section 17, Gluing and normalisation by
  evaluation (a).
- The same, p. 10, Corollary 13 and the list after it: every
  interpretation of the base types gives the same normalisation function,
  and normalisation commutes with renaming, `(nf t)[ρ] = nf(t[ρ])`;
  section 17, Gluing and normalisation by evaluation (c2).
- Altenkirch, Hofmann and Streicher, "Categorical reconstruction of a
  reduction free normalization proof", CTCS 1995, author's copy, p. 1:
  every closed term of type `(o → o) → (o → o)` βη-equals a Church
  numeral `λxy.xⁱy`; section 17, Gluing and normalisation by evaluation
  (c3).
- Coquand, arXiv 1810.09367v1, sections 3.2 and 3.3, p. 5: the universes
  `U*ₙ` and the booleans `N*₂` of the reducibility model; Theorem 4.1,
  p. 5: in the initial model a boolean is `0` or `1`, and `0 ≠ 1`;
  section 17, Gluing and normalisation by evaluation (e).
- Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), section 6,
  p. 114: a discrete cubical set `K A` is Kan, with unique fillers;
  section 17, Kan fibrations of cubical sets (c2).
- Buchholtz and Morehouse, arXiv 1701.08189v2, Proposition 1, p. 6: the
  canonical cube category of a language is isomorphic to the monoidal
  subcategory of Top generated by `[0, 1]`; section 17, Cube categories
  and cubical sets (b1).
- Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, Theorem 2.12,
  p. 8: the splittings of a relative monad form a category, the Kleisli
  splitting initial and the Eilenberg–Moore one terminal; section 17,
  Syntax with binding (c1).
- Orton and Pitts, arXiv 1712.04864v4, Theorem 5.13, p. 13: an object
  `N` with decidable equality is fibrant; Theorem 5.14, p. 14: fibrant
  coproducts; section 17, Kan fibrations of cubical sets (d1).
- The same, Remark 5.16, p. 15: function extensionality for the path
  types of (5.27); section 17, Kan fibrations of cubical sets (e2b).
- The same, Corollary 8.5, p. 28: presheaves on a small category with
  finite products and a non-trivial connection algebra `i`, with
  decidable `C(c, i)`, satisfy every axiom of Figure 1 with `I = yi` and
  `Cof = Ω_dec`; section 17, Kan fibrations of cubical sets (f2).
- Hofmann, "Syntax and semantics of dependent types" (1997), preprint,
  section 4.2, p. 46: the presheaf model supports natural numbers and
  other inductive types, and universes when the ambient set theory does,
  remarked without proof; section 17, Kan fibrations of cubical sets
  (b1).
- Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), Theorem 7,
  p. 120: Kan structures on identity types; section 17, Kan fibrations of
  cubical sets (e2b).
- Angiuli et al., MSCS 31(4) (2021), Theorem 2, p. 461 (stated on
  p. 434): for `Cof ⊆ Ω_dec` closed under `=_I`, `∨` and `∀`, a universe
  `Uᵢ` of families with diagonal Kan composition, closed under Π, Σ,
  path and glue types and itself Kan; section 17, Glue types and a
  univalent universe.
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 14,
  p. 19: the cwf of cubical sets with Π, Σ and natural numbers extends
  to fibrant types; section 17, Kan fibrations of cubical sets (d1).
- The same, p. 19, and Appendix C: the singular cubical set of a
  topological space is fibrant; section 17, Kan fibrations of cubical
  sets.
- The same, section 6.1, Figure 4, p. 13: the rules
  `glue [1_F ↦ t] (f t) = t` and `b = glue [φ ↦ b] (unglue b)`, and
  `Γ, φ ⊢ b : T` for `b` in Glue; section 17, Glue types and a
  univalent universe (b2a).
- Angiuli et al., MSCS 31(4) (2021), section 2.7, p. 443: "any partial
  element of `A` extends to a total element" is fibrant, a
  `(−1)`-type, and equivalent to `Contractible(A)`, remarked without
  proof; section 17, Glue types and a univalent universe (c1b).
- Orton and Pitts, arXiv 1712.04864v4, Corollary 6.14, p. 22: from
  `(A, α) : Fib(Γ|Φ)`, `(B, β) : Fib Γ` and a map
  `f : (x : Γ)(v : [Φ x]) → A(x, v) → B x`, a `(G, γ) : Fib Γ` with
  `(A, α) = (G, γ)[ι]`, by strict glueing (Theorem 6.12, p. 21, which
  asks `f` to be an equivalence) and ax9; section 17, Glue types and a
  univalent universe (c4b).
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1,
  p. 16, Remark: the equivalence of a line `E` also as
  `transpⁱ (Equiv A E) id_A`; section 17, Glue types and a univalent
  universe (d4d2).
- The same, section 8.3, p. 21: with tiny and small sets, `U₀ ⊆ U₁`
  and the code of `U₀` a term of `U₁`; section 17, Glue types and a
  univalent universe (d1).
- Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450: the full
  univalence axiom from `ua(f)` and `uaβ(f)`, by Licata's internal
  argument; section 17, Glue types and a univalent universe (f1).

- Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Remark 7.5,
  p. 25: a Tarski-style universe of CCHM fibrations is univalent by
  Theorem 7.4 once path equalities between decoded fibrations give paths
  between their codes, which the genericity of Cohen et al.'s universe
  supplies; section 17, Glue types and a univalent universe (f1).
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2,
  p. 16, Corollary 11: for any `t : (A B : U) → Path U A B → Equiv A B`,
  each `t A B` is an equivalence, from Corollary 10 and the contractible
  `(X : U) × Path U A X`; section 17, Glue types and a univalent
  universe (f3e).
- The same, Appendix B, p. 32: two further proofs of the univalence
  axiom for `Path` from glueing alone, one direct and one through
  Corollary 10's formulation; section 17, Glue types and a univalent
  universe (f3e).

- Licata, Orton, Pitts and Spitters, FSCD 2018, LIPIcs 108, section 6,
  p. 22:13: in crisp type theory the CwF of crisp CCHM fibrations models
  univalent foundations once (a) it has Π and inductive types, (b) the
  universe of Theorem 5.2 is fibrant and (c) its classifying fibration
  is univalent; section 17, Glue types and a univalent universe (d5f3e).

Lehman, Leighton and Meyer, *Mathematics for Computer Science*, revised
2018-06-06 (batch 53):

- section 14.7.2, Definition 14.7.5 and Lemma 14.7.6, p. 631: `f = O(g)`
  iff `limsup |f|/g < ∞`, and a limit, finite or infinite, equals the
  limsup; section 18, Asymptotic notation (a).
- section 14.7.2, Proposition 14.7.12, p. 633: `a_k x^k + ... + a_0 =
  O(x^k)`; section 18, Asymptotic notation (b).
- section 14.7.5, Definition 14.7.16, p. 636: little omega, `f = ω(g)`
  iff `g = o(f)`; section 18, Asymptotic notation (a).
- section 22.3.2, p. 1006: for a root `r` of the characteristic equation
  of multiplicity `k`, `rⁿ, n rⁿ, ..., n^(k-1) rⁿ` are solutions;
  section 18, Recurrences (b).

Leighton, "Notes on better master theorems for divide-and-conquer
recurrences", MIT, 1996-10-09 (batch 54):

- p. 2, Remark: if `\|g'(x)\|` is bounded by a polynomial in `x`, `g`
  meets the polynomial-growth condition, so `x^α log^β x` does for any
  real `α`, `β`; section 18, Recurrences (c2).
- p. 2, Examples: five recurrences with their `p` and solutions, among
  them `T(x) = T(x/2) + Θ(log x)` with `p = 0` and `T = Θ(log² x)`;
  section 18, Recurrences (c3).
- Morin, *Open Data Structures (in Java)*, edition 0.1G, Theorem 11.6, p. 238: the expected number of comparisons of any comparison-based sort on a random permutation of `{1,...,n}` is at least `log(n!)`; section 18, Lower bounds by counting.
- The same, Exercises 11.12 and 11.13, p. 245: a binary tree with `k` leaves has height at least `log k`, and a random leaf has expected height at least `log k`; section 18, Lower bounds by counting.
- Forster, Kunze and Roth, arXiv 1902.07515v1, Theorem 2, p. 3: over a finite alphabet, `f` into `{true, false}` L-computable in time `T` and space `S`, both `Ω(n)`, is computable by a Turing machine in `poly(T(n))` and `O(S(n))`, and conversely; section 18, A reasonable machine model.
- The same, p. 3: `s_E` reduces to `true` in `Θ(n)` steps through a term of size `Ω(2ⁿ)`, the size explosion; section 18, A reasonable machine model.
- Gäher and Kunze, ITP 2021, p. 6: in Definition 4 any certificate type `Y` may replace L-terms when its encoding is injective and decodable in polynomial time; section 18, Complexity classes.
- Pfenning, 15-317 Lecture 9 (2017), Theorem 6, p. L9.7: `⇒ ¬¬A ⊃ A` has no derivation for arbitrary `A`; section 19, Cut elimination (b).
- Pfenning, 15-317 Lecture 10 (2017), Theorem 3, p. L10.8: a deduction using cut has a cut-free one; section 19, Cut elimination (a).
- Forster, Kirst and Wehr, arXiv 2006.04399v2, Lemma 4, p. 5: given `Γ`, `φ` and `ψ` one can compute a fresh variable `x`, with `↑Γ ⊢ φ` iff `Γ ⊢ φ[x]`; section 19, Propositional and first-order logic (a).
- Forster, Kirst and Wehr, arXiv 2006.04399v2, Fact 45, p. 18: every LJT sequent `Γ ⇒ φ` translates into a normal derivation `Γ ⊢ φ`; section 19, Kripke semantics (b).
- The same, Fact 7, p. 6: `MP` holds iff all enumerable predicates on discrete types are stable; section 19, Kripke semantics (e).
- Abramsky and Tzevelekos, arXiv 1102.1313v1, Exercise 76, p. 55: `C` has exponentials iff there is a bijection `C(C × A, B) ≅ C(C, B^A)` natural in `C`; section 7, the cartesian closed row.
- The same, Exercise 90, p. 63: `λx. xx` and `λf.(λx. f(xx))(λx. f(xx))` cannot be typed; section 19, Proofs as morphisms (a).
- The same, p. 69: `t[t₁/x₁, ..., tₖ/xₖ] = t[t₁/x₁] ... [tₖ/xₖ]`; section 19, Proofs as morphisms (a).
- Jacobs, *Categorical Logic and Type Theory* (1999), Examples 1.8.3 (iii), p. 81: a finite-limit-preserving functor induces morphisms of codomain and subobject fibrations preserving fibred finite limits; section 19, Subobjects and regular logic (a).
- The same, p. 184: for conditional equations in a model `⋀ Eq(M_i, M'_i)` is isomorphic to the single equaliser of the two tupled context morphisms; section 19, Subobjects and regular logic (a).
- Butz, BRICS LS-98-2 (1998), p. 19: the interpretation `{· | p}^(M) ↣ 1` is `∃_{!} {x̄ | p}^(M)` when `X^(M)` has global support, which holds iff `M ⊨ ∃x. x = x`; section 19, Subobjects and regular logic (c2).
- The same, Lemma 4.2 (ii), p. 22: `p(x̄) ∧ x̄ = x̄′ ⊢ p(x̄′)`; section 19, Subobjects and regular logic (c1).
- Butz, BRICS LS-98-2 (1998), Example 3.2, p. 14: an interpretation is a model of `h(x) = g(f(x))` iff `h^(M) = g^(M) ∘ f^(M)`; section 19, Subobjects and regular logic (c3).
- Butz, BRICS LS-98-2 (1998), p. 16: models of a theory in a regular category form a category `Mod(T, C)`, a morphism being a family `h_X : X^(M) → X^(N)` commuting with the basic operations; section 19, Subobjects and regular logic (c3).
- Butz, BRICS LS-98-2 (1998), p. 22: classical first-order logic is conservative over regular logic, provided empty domains are allowed; stated without proof; section 19, Subobjects and regular logic (d1).
- Butz, BRICS LS-98-2 (1998), p. 27: with objects up to provable equivalence the terminal object and products of R(T) are unique, not only up to isomorphism, and the quotient is not necessary (Exercise E.13); section 19, Subobjects and regular logic (d2c).
- The same, Exercise E.2, p. 33: the pullback `X ×_Z Y` is the pullback of `f × g` along the diagonal `Δ_Z`; section 19, Subobjects and regular logic (d3c).
- The same, Exercise E.4, p. 33: the graph of `f : X → Y` is the equaliser of `fπ₁, π₂ : X × Y ⇉ Y`; section 19, Subobjects and regular logic (b2).
- The same, Exercises E.8 and E.9, p. 33: functor categories `[D, C]` and slices `C/C` of a regular category are regular; section 19, Subobjects and regular logic (b2).
- The same, Lemma 2.3, p. 3: in a regular category a regular epi is the coequaliser of its kernel pair, a monic regular epi is an isomorphism, regular epis compose, and `g` is one when `g ∘ f` and `f` are; section 19, Subobjects and regular logic (b2).
- The same, p. 30: the functors `RegCat(R(T), C) → Mod(T, C)` and back, an equivalence natural in `C`; section 19, Subobjects and regular logic (d5d).
- The same, Exercise E.13, p. 34: the category `R'(T)` with formulae-in-contexts as objects is equivalent to `R(T)`; can formulae-in-contexts also serve as arrows; section 19, Subobjects and regular logic (d2c2).
- Jacobs, *Categorical Logic and Type Theory* (1999), p. 227: classical coherent logic is the same as classical first-order logic, since `⊃` and `∀` are definable there; section 19, Subobjects and regular logic (e2a).
- The same, Definitions 4.1.3 and 4.1.4, p. 227: first-order, regular and coherent specifications and theories, the closure `Th(Σ, Π, A)` under derivability, and the category `FoSpec` of specifications; section 19, Subobjects and regular logic (e2a).
- The same, Example 4.5.6 (ii) and (iii), pp. 268-269: the category `PER` of partial equivalence relations is a logos, with images and coproducts given; `Fam(A)` for a frame `A` is a logos; section 19, Subobjects and regular logic (e3a).
- Jacobs, *Categorical Logic and Type Theory* (1999), Lemma 4.1.8, p. 230: the rules for `∃` and `∀` of Fig. 4.1 are equivalent to two double rules, the mates, `∃` left and `∀` right adjoint to weakening; section 19, Subobjects and regular logic (e3c).
- The same, pp. 230-231 (p. 231 in the text only): the strengthening rule, dropping a variable not free in the sequent, is not assumed since it may fail where a type is empty; harmless in single-typed logic with a non-empty type; section 19, Subobjects and regular logic (e3c).
- The same, Definition 4.3.2 and Remark, p. 249: a model of a specification extended with external equations is a morphism over a quotient base category; Hyperdoctrines (d2).
- The same, Lemma 4.3.4 (Completeness), p. 249: a sequent is derivable from `A` iff it holds in the generic model, the fibration `L(Σ, Π, A)` over `Cl(Σ)`; Hyperdoctrines (d2).
- The same, Example 4.5.6 (i), p. 268: every topos is a logos, proved in chapter 5; section 19, Subobjects and regular logic (e3a).
- Jacobs, *Categorical Logic and Type Theory* (1999), Lemma 1.9.12 (ii), p. 102: in a fibred CCC, coproducts `∐_u` along any `u` satisfy Frobenius, as an isomorphism; section 19, Hyperdoctrines (a).
- The same, Examples 4.2.2 (i)-(iii), pp. 234-235: the classifying fibration `L(Σ, Π, A)` over `Cl(Σ)` of a theory is regular, coherent or first-order as its logic is; section 19, Hyperdoctrines (a).
- The same, Example 4.2.4, p. 236: the category `Alg(Σ, Π)` of models and their homomorphisms, and Kripke models as functors from a poset to it; section 19, Hyperdoctrines (b).
- The same, section 3.4, p. 191: in the presence of fibred exponents, left adjoints to the contractions `δ^*` induce right adjoints to them (Exercise 3.4.2); section 19, Hyperdoctrines (a).
- The same, Theorem 4.4.4, p. 258: for a category with finite limits, being regular is equivalent to the inclusion `Sub(B) → B^→` having a fibred left adjoint, to `Sub` having coproducts `∐_u` satisfying Frobenius, to its having simple coproducts satisfying Frobenius, and to `Sub` being a regular fibration; section 19, Subobjects and regular logic (c).
- Jacobs, *Categorical Logic and Type Theory* (1999), Definition 4.3.1, p. 248: morphisms of regular, coherent and first-order fibrations, preserving their structure; section 19, Hyperdoctrines (d2).
- The same, Example 4.2.5, pp. 239-240: the frame `O(X)` of a space gives Tarski's interpretation, the coproduct `∪`, the product `Int(∩)` and implication `Int((X - U) ∪ V)`; section 19, Hyperdoctrines (e).
- The same, Example 4.2.6, p. 240: Kleene's realisability as a set-indexed preorder of non-standard predicates `(PN)^I`; section 19, Hyperdoctrines (f).
- Hyland, Johnstone and Pitts, "Tripos theory" (1980), Remark 1.3 (i), p. 207, and Remark 1.5, p. 210: preservation of implication is equivalent to either Frobenius reciprocity or its dual for `∀`; section 19, Hyperdoctrines (f).
- The same, Example 1.6 (ii), p. 211: a filter on a locale, and on any tripos, gives a new tripos; section 19, Hyperdoctrines (f).
- The same, Example 1.6 (iii), p. 211: maps with finite image into an infinite Heyting algebra form an indexed preorder with no generic predicate, so no tripos; section 19, Hyperdoctrines (f).
- The same, Example 1.7, p. 211: realizability triposes over a partial applicative structure; section 19, Hyperdoctrines (f).

- UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PERCategory.v`, lines 19-25: the category of partial setoids of the trivial hyperdoctrine on sets is not univalent; section 19, Hyperdoctrines (g2b2).
- The same, lines 25-29: the tripos-to-univalent-topos construction by the Rezk completion of the category of partial setoids, by the universal property of the tripos-to-topos construction, Theorem 3.6 of Pitts (2002), not read; section 19, Hyperdoctrines (g2h2).

- UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PERMonomorphisms.v`, lines 19-23: subobjects of any partial setoid, with the requirements of Formulas (7) and (8) of Pitts (2002), Lemma 3.3, not read, vacuous for constant objects; section 19, Hyperdoctrines (g2e3b).
- The same, lines 25-29: formulas and monomorphisms into a constant object form equivalent fibres, so the functor is a morphism of first-order hyperdoctrines; section 19, Hyperdoctrines (g2e3b).
- UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PERSubobjectClassifier.v`, lines 5-9: in a tripos the power object of the terminal object is a generic object `Ω`, whose terms represent propositions; section 19, Hyperdoctrines (g2f1).
- UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/ExponentialPER.v`, lines 27-31: power objects of partial setoids constructed directly, as in Pitts (2002), not read, a route to the topos of a tripos other than exponentials; section 19, Hyperdoctrines (g2h2).
- UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/TriposToTopos.v`, lines 43-45: the tripos-to-topos construction is left biadjoint to the subobject hyperdoctrine of a topos, by Theorem 3.6 of Pitts, "Tripos Theory in Retrospect", not read; section 19, Hyperdoctrines (g2h2).
- The same, lines 47-52: `H`-valued sets for a Heyting algebra `H`, and realizability toposes, as instances of the construction; section 19, Hyperdoctrines (g2h2).
- UniMath at `5ed6c6b7`, `CategoryTheory/SubobjectClassifier/Operations.v`, lines 12-15: every topos has a strict initial object, since toposes have finite colimits and initial objects in a cartesian closed category are strict; section 19, Elementary toposes (c2).
- The same, lines 21-25: every topos is regular, so the map `Ω + Ω -> Ω × Ω` has an epi-mono factorisation, which gives disjunction; section 19, Elementary toposes (c2).
- Kirst and Peters, CSL 2023, LIPIcs 252, Fact 6, p. 30:5: reductions `H10 ⪯ Q⊢` and `H10 ⪯ PA⊢`; section 19, Incompleteness and ordinal analysis (e4a).
- Kirst and Peters, CSL 2023, LIPIcs 252, Theorem 22, p. 30:9: if PA is complete, then `H10` is decidable; section 19, Incompleteness and ordinal analysis (e4a).
- The same, Fact 26, p. 30:10: `CTQ` for total functions, with the simpler capture `Q ⊢ ∀y′. φ(x, y′) ↔ y′ ≡ f x`; section 19, Incompleteness and ordinal analysis (c3).
- The same, Theorem 28 (1), p. 30:11: every enumerable predicate over `ℕ` is weakly `Σ₁`-representable in Q; section 19, Incompleteness and ordinal analysis (c1).
- Forster, Kirst and Wehr, arXiv 2006.04399v2, Fact 7, p. 6: Markov's principle holds exactly when all enumerable predicates on discrete types are stable; section 19, Incompleteness and ordinal analysis (a).
- Castéran et al., *Hydras & Co.*, 19 February 2024, section 4.1.6, p. 79: `compare` as a three-valued comparison reflecting `lt` (`Comparable lt compare`), and `lt` a strict total order; section 19, Incompleteness and ordinal analysis (d).
- The same, section 4.1.7, p. 81: `LE`, the non-strict order restricted to normal forms, and `plus_is_zero` for terms in normal form; section 19, Incompleteness and ordinal analysis (d), (f1).
- The same, section 4.2.1.2, p. 88: `Acc_strong_stronger`, a normal term strongly accessible is accessible, through `α < ω^α`; section 19, Incompleteness and ordinal analysis (d).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, Lemma 10.1, p. 35:24: the relational semantics agrees with the cost-aware big-step semantics of Figure 3; section 19, Incompleteness and ordinal analysis (e1).
- Kirst and Peters, CSL 2023, LIPIcs 252, remark after Lemma 32, p. 30:12: Q does not recognise addition as commutative, so both bounded forms are needed; section 19, Incompleteness and ordinal analysis (e3b2a).
- Kirst and Hermes, J. Autom. Reason. 67:13 (2023), Theorem 26, p. 11: `H10` reduces to `Q′`, `Q` and `PA`; section 19, Incompleteness and ordinal analysis (e4a).
- The same, Theorem 27, p. 11: assuming `LEM`, completeness of any extension of `Q′` satisfied by ℕ decides the halting problem; section 19, Incompleteness and ordinal analysis (e4a).
- The same, Fact 28, p. 11: `H10` reduces to any axiomatisation satisfied by ℕ; section 19, Incompleteness and ordinal analysis (e4a).
- The same, remarks, p. 12: `Q′` is incomplete under `LEM` by ℕ and the trivial model, and `∀x. Sx ≠ x` is independent in `Q`, violated by ℕ with a maximal number added; section 19, Incompleteness and ordinal analysis (e4a).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, proof of Theorem 4.3, p. 35:13: the equation's size is linear in the length of the list, and its degree is less than 4; section 19, Incompleteness and ordinal analysis (e4b2).
- Mathlib `NumberTheory/PellMatiyasevic` at `56a005855ea1`, `eq_of_xn_modEq`, line 699: for `i, j ≤ 2n`, with an exceptional case at `a = 2`, `n = 1`, `x_i ≡ x_j` modulo `x_n` gives `i = j`; section 19, Incompleteness and ordinal analysis (e4c3).
- The same, `eq_pellZd`, line 312: every Pell element of `ℤ√d` that is at least `1` is a power of `a + √d`; section 19, Incompleteness and ordinal analysis (e4c1).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.1, p. 35:15: for the sequence `α_b`, `n = α₂(n) ≡ α_b(n)` modulo `b − 2`, `α_b(k) ∣ α_b(m) ↔ k ∣ m` and `α_b(k)² ∣ α_b(m) ↔ kα_b(k) ∣ m`; section 19, Incompleteness and ordinal analysis (e4c2).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, remark after Definition B.3, p. 35:38: the order `a ≼ b` does not depend on which base-2 representations are taken, trailing zeros included; section 19, Incompleteness and ordinal analysis (e4d1).
- The same, Appendix C, p. 35:38: any power of 2 greater than `2^(2q+1)` serves as the base; section 19, Incompleteness and ordinal analysis (e4d3c).
- The same, Appendix C, p. 35:39: `&` commutes with the digit by digit OR, and OR is `+` when the binary digits do not overlap; section 19, Incompleteness and ordinal analysis (e4d3a).
- The same, Appendix C, p. 35:40: with Matiyasevich's `r = 2^(2q)` the digit `bᵢcⱼ + bⱼcᵢ = 2^(2q+1) − 2^(q+2) + 2` overflows for `q > 1` when all four are `2^q − 1`; section 19, Incompleteness and ordinal analysis (e4d3c).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, note 10, p. 35:11: the constraint `u = v` is redundant, replaced by `z = 0` and `u = z + v` for a fresh `z`; section 19, Incompleteness and ordinal analysis (e4d4a).
- The same, note 11, p. 35:11: proving Theorem 3.1 directly renames existential variables and can blow up the number of constraints exponentially; section 19, Incompleteness and ordinal analysis (e4d4a).
- The same, note 18, p. 35:18: no FRACTRAN program can stop when it contains a fraction with an integer value such as `2/1`; section 19, Incompleteness and ordinal analysis (e4e2).
- The same, Theorem 7.4, p. 35:20: the reduction chain Halt to PCP to MM to FRACTRAN to DIO FORM to DIO ELEM to DIO SINGLE to H10, so H10 is undecidable; section 19, Incompleteness and ordinal analysis (e4e2).
- The same, section 6.1, p. 35:17: the more specific halting problem `MM0`, a run from `(1, v)` ending at `(0, 0)`, also undecidable; section 19, Incompleteness and ordinal analysis (e4e3).
- The same, p. 35:18 and note 17: without spare registers the empty predicate is not MM-recognisable, since a machine on large register values runs off its last instruction; section 19, Incompleteness and ordinal analysis (e4e3).
- The same, Corollary 6.4, p. 35:19: Halt reduces to FRACTRAN; section 19, Incompleteness and ordinal analysis (e4e4b).
- The same, Corollary 10.6, p. 35:26: µ-rec reduces to MM, the halting problem of µ-recursive algorithms to that of Minsky machines; section 19, Incompleteness and ordinal analysis (e4f7).
- Kirst and Peters, CSL 2023, LIPIcs 252, p. 30:13, after Fact 34: the authors expect that `CTQ` implies `EPFµ`, by the proof of Fact 25 done for µ-recursive functions, stated as an expectation and not proved; section 19, Incompleteness and ordinal analysis (e5c).
- Bryce and Goré, arXiv 2603.00487v1, Theorem 4, p. 10: strong induction over ordinals in normal form; section 19, Incompleteness and ordinal analysis (f1).
- The same, p. 10: predecessor and multiplication on notations, closed under normal forms; section 19, Incompleteness and ordinal analysis (f1).
- The same, Lemma 5, p. 14: a formula `((C ∨ A) ∨ B)` is a theorem of `PA_ω` iff `(C ∨ (A ∨ B))` is; section 19, Incompleteness and ordinal analysis (f2).
- The same, Lemma 6, p. 14: the height of a derivation in `PA_ω` is in normal form; section 19, Incompleteness and ordinal analysis (f2).
- Bryce and Goré, arXiv 2603.00487v1, Theorem 10, p. 20: a closed theorem of PA derivable in `PA_ω` at some height and degree; section 19, Incompleteness and ordinal analysis (f5b2).
- The same, Example 13, p. 33: the Hilbert axiom `A → (B → A)` derived in `PA_ω` from excluded middle by weakening and exchange; section 19, Incompleteness and ordinal analysis (f5b1).
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21; the authors' host returns an error page), Theorem 6.8, pp. 72-73: the quantitative fundamental theorem, two-sided sample complexities of uniform convergence, agnostic and PAC learning in `d`, `ε`, `δ`; section 20, VC dimension (b3).
- The same, Remark 6.3, p. 73: for other learning tasks, learnability without uniform convergence, and learners other than ERM; section 20, VC dimension (b3).
- The same, Lemma 26.7, p. 380: the convex hull of a set of vectors has its Rademacher complexity; section 20, Rademacher complexity (b).
- The same, Lemma 26.9, p. 381: contraction, `R(φ ∘ A) ≤ ρ R(A)` for `ρ`-Lipschitz coordinates; section 20, Rademacher complexity (b).
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), Theorem 26.3, pp. 377-378: ERM in expectation, `E [L_D(ERM(S)) - L_S(ERM(S))] ≤ 2 E R(ℓ ∘ H ∘ S)`, and against `h*`; section 20, Rademacher complexity (a2b).
- The same, Lemma 26.6, p. 379: `R({c a + a₀}) ≤ \|c\| R(A)`; section 20, Rademacher complexity (b).
- Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, Lemma 5.4 (a), (c), p. 78: a `σ`-subgaussian variable has mean zero and variance at most `σ²`; sums of independent ones; section 20, Online learning and bandits (b1).
- Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, Lemma 4.6, p. 63: for a measurable action space, `R_n = E Σ_t Δ_{A_t} = ∫ Δ_a dG(a)`, with `G(U) = E Σ_t 1{A_t ∈ U}`; section 20, Online learning and bandits (b4c).
- The same, Proposition 4.8, p. 64: two measures on an outcome space satisfying the conditions (a), (b) of the interaction protocol give the outcome the same law; section 20, Online learning and bandits (b4c).
- The same, (4.7), p. 65: the density of the canonical bandit model's law with respect to the product of counting and a dominating measure; section 20, Online learning and bandits (b4c).
- The same, section 4.6, p. 65: the random table and reward-stack models give the outcome the same law (Exercise 4.4); section 20, Online learning and bandits (b4a), (b4b).
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), Remark 31.1, p. 417: the learning rule returning a posterior minimising `L_S(Q) + √((D(Q‖P) + ln m/δ)/(2(m-1)))`; section 20, PAC-Bayes bounds (c).
- McAllester, arXiv 1307.2118v1, Theorem 2, (2), p. 5: `L(Q) ≤ (1/(1 - 1/(2λ))) (L̂(Q) + (λ L_max/N)(D(Q, P) + ln 1/δ))` for fixed `λ > 1/2`, and (3), a union over `k` values of `λ`; section 20, PAC-Bayes bounds (a).
- Bach, *Learning Theory from First Principles*, PDF of May 26, 2025, section 9.3.1, p. 257: piecewise affine functions approximate any function in `L₂` of the interval; the extension to dimension `d` through the Fourier transform and one-dimensional sine and cosine; section 21, ReLU networks in one dimension (b2), Universal approximation (b2).
- Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Lemma 2.2, p. 13: `F_cos,d` universal, the separating function `cos((z - x')ᵀ(x - x')/‖x - x'‖²)`; section 21, Universal approximation (b1).
- Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Remark 5.1, p. 34: `Δᴸ` replicates its input; parity on the hypercube of dimension `2ᴸ`, `∏ xᵢ = Δᴸ⁻¹((d + Σ xᵢ)/2d)`; section 21, Depth separation (a1).
- The same, Lemma 5.2 (1), p. 36: `N_A(f + g) ≤ N_A(f) + N_A(g)`, the first of the combination rules for affine pieces; section 21, Depth separation (a2).
- The same, p. 90: the sanity checks `URad({u}) = 0`, `URad({±1}ⁿ) = n`, and `URad({(-1, …, -1), (1, …, 1)}) = Θ(√n)`; section 21, Generalisation of norm-bounded networks (a1).
- The same, Remark 14.2 (4), p. 100: the union bound holds for `URad` with absolute values directly; section 21, Generalisation of norm-bounded networks (a1).
- Bartlett and Mendelson, JMLR 3 (2002), Theorem 12 (2), (3), (5)-(7), p. 469: `R_n` of the convex and absolutely convex hulls, of `cF` for every real `c`, the bounded shift, the loss classes `L_{F,h,q}` and sums of classes; section 21, Generalisation of norm-bounded networks (a2).
- Golowich, Rakhlin and Shamir, arXiv 1712.06541v5, eq. (8), p. 6: the plain peeling inequality, whose factor `2` gives `2^d`; section 21, Generalisation of norm-bounded networks (b2b).
- The same, Remark 1, p. 8: Theorem 1's argument for vector-valued networks composed with a Lipschitz loss, by a variant of Lemma 1, details omitted; section 21, Generalisation of norm-bounded networks (b3).
- Telgarsky, arXiv 1602.04485v2, Lemma 3.10, p. 9: `σ(2σ(z) - 4σ(z - 1/2))`, `min{σ(2z), σ(2 - 2z)}` and `4z(1 - z)` are `(1, [0, 1])`-triangle; section 21, Depth separation (d).
- Soudry, Hoffer, Nacson, Gunasekar and Srebro, JMLR 19 (2018), arXiv 1710.10345v7, footnote 1, p. 2: the loss need only be monotone decreasing and bounded below, a shift by its limit giving Assumption 2; section 21, Implicit bias (c1).
- The same, footnote 2, p. 3: the exponential loss has no global smoothness parameter, but with `η < 1/L(w(0))` the iterates keep bounded local smoothness; section 21, Implicit bias (c1).
- The same, eq. (6), p. 4: the KKT conditions, `ŵ = Σ αₙ xₙ` with `αₙ ≥ 0` on the support vectors and `0` elsewhere; section 21, Implicit bias (b1).
- The same, proof of Lemma 17, p. 40: `E(s) = Σ βₙ exp(-Σⱼ sⱼ v_{j,n})` is strictly convex, its Hessian `Σ βₙ (qᵀvₙ)² exp(·)` positive when the `vₙ` span, and tends to `∞` in every direction when `Σ αₙ vₙ = 0` for some `α > 0`; section 21, Implicit bias (c3c1).
- The same, proof of Lemma 18, p. 42: `rank(A Aᵀ) = rank A` for any real matrix; section 21, Implicit bias (c3c2).
- The same, proof of Lemma 16, eqs. 77-78, p. 30: `∫_{t₁}^∞ (log t)^ν / t^{1+ε} dt < ∞` for `ε > 0`, by integrating by parts until the power of `log t` is negative; section 21, Implicit bias (c3b).
- The same, p. 36: `e^{-x} ≤ 1 - x + x²/2` for `x > 0`; section 21, Implicit bias (c3d3a).

Batch 97:

- Axler, *Linear Algebra Done Right*, 4th ed., after 7.29, p. 245: a real
  spectral theorem applying simultaneously to several operators (Exercise
  17); section 11, The spectral theorem (b).
- nLab, "compact space", revised 2025-08-18, section "Compactness via
  convergence": assuming the ultrafilter theorem, `X` is compact iff every
  ultrafilter on `X` converges to some point; section 12, Compactness.

Batch 98:

- HoTT Book, first edition, section 11.2, p. 381: Theorem 11.2.12, every
  Cauchy approximation in `R_d` has a limit; section 2, Numbers.
- HoTT Book, first edition, section 9.9, p. 332: Lemma 9.9.2, precomposition
  with an essentially surjective and full functor is fully faithful;
  section 7, Category theory.
- Buchholtz and Rijke, arXiv:1610.01134, Definition (imaginaroid H-space):
  the join of an associative imaginaroid's suspension with itself as an
  H-space; section 32, H-spaces (b2).

Batch 99:

- Tsitsiklis, Machine Learning 16, 1994, p. 189: Theorem 2, under the
  monotone Assumption 4 with bounded iterates, `x(t) → x*`; section 15,
  Stochastic approximation (b4).
- Tsitsiklis, the same, pp. 199-201, Theorem 4 and Lemma 9: undiscounted
  Q-learning under Assumption 7; section 15, Q-learning.
- Dvoretzky, Third Berkeley Symposium, 1956, p. 53: Result 3, a minimax
  bound for the Robbins-Monro procedure; and p. 47, (5.2), the bound with
  an extra summable `δₙ`; section 15, Stochastic approximation (a3).
- Jaakkola, Jordan and Singh, Neural Computation 6(6), 1994, Theorem 3,
  p. 1194: TD(λ) converges for absorbing Markov chains; section 15,
  Temporal differences.

Batch 100:

- Azar, Munos and Kappen, Machine Learning 91(3), 2013, authors'
  manuscript hal-00831875v1, Theorem 3, p. 7: the lower bound
  `β³N log(N/δ)/ε²` on the transitions of any `(ε, δ)`-correct algorithm;
  section 15, the sample complexity rows.
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning*, authors'
  online copy, Corollary 4.4, p. 55: uniform convergence with sample
  complexity `m^UC` makes `H` agnostically PAC learnable by ERM; section
  20, Learning.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Differential/DifferentiableDependence.v` | overstated, reworded | Teschl, author's preliminary version (preface April 2012), Theorem 2.10 and its proof, pp. 46–47, 2026-11-07 | cited Theorem 2.10 for `k = 1`; proves the differentiability step of its proof at one point, with the solutions, a global Lipschitz bound, `A` bounded and continuous, and `uniformly_linearized` assumed. The case that started the sweep. Back-fill (2026-11-11): remainder is map row section 23's (g3b3)–(g3b5) |
| `theories/Differential/LinearizeAlong.v` | overstated, reworded | the same, p. 47, (2.52) | `differentiable_dependence_deriv`'s docstring cited Theorem 2.10 for `k = 1`; the header's (2.52) citation matched. `Differential/DependenceSine` (2026-11-07) meets every hypothesis for `x' = sin x` at `0`. Back-fill (2026-11-11): remainder is map row section 23's (g3b4) |
| `theories/Differential/DependenceRemainder.v` | differs, says so | the same, pp. 46–47 | cites the case `k = 1` of the proof, with the remainder bound after (2.52) as the hypothesis `linearizes_along`. Back-fill (2026-11-11): remainder is map row section 23's (g3b4) |
| `theories/Differential/PicardMap.v` | matches | Teschl, author's preliminary version (preface April 2012), section 2.2, (2.11) and (2.13), p. 36, 2026-11-07 | the map `K` of (2.13) on `C([a, b], Rⁿ)` with `t₀ = a`, for a field the header calls jointly continuous on `R × Rⁿ` |
| `theories/Differential/PicardBounds.v` | differs, says so | the same, (2.14)–(2.20), p. 37, rendered 2026-11-07 | the header names the factor `n`; `picard_bound`'s docstring citing (2.15) did not, and now does |
| `theories/Differential/PicardLindelof.v` | overstated, reworded | the same, Theorem 2.2 and its proof, p. 38, rendered 2026-11-07 | the header and ledger named the smaller `T₀` (`n L T₀ < 1`); `picard_lindelof`'s docstring said "Theorem 2.2, existence", and nothing named `f` continuous on all of `R × Rⁿ` (his `U` open) or the missing backward interval. All three now say so. Back-fill (2026-11-11): remainder is map row section 23's (g2a) |
| `theories/Differential/PicardUnique.v` | overstated, reworded | the same, Theorem 2.2, p. 38, rendered 2026-11-07 | `picard_lindelof_unique` proves uniqueness only among solutions that stay in the ball, which the theorem does not assume; its docstring said "Theorem 2.2, uniqueness". Header, docstring, ledger and map row now name the ball, `T₀` and `U = Rⁿ⁺¹`. Back-fill (2026-11-11): remainder is map row section 23's (g2a) |
| `theories/Differential/PicardDependence.v` | differs, says so | the same, Theorem 2.8 and (2.43), pp. 43–44, rendered 2026-11-07 | the header names `n L` and `f` Lipschitz on all of `[a, b] × Rⁿ`, Teschl's set `V` taken as `[a, b] × Rⁿ`; the docstring and ledger row now name `V` too. Back-fill (2026-11-11): remainder is map row section 23's (g3a2) |
| `theories/Differential/VariationalEquation.v` | overstated, reworded | the same, (2.49)–(2.50), p. 46, rendered 2026-11-07 | the solutions `Ψ v` are hypotheses, not constructed, and they are vectors where (2.50) solves for the matrix from `I`; nothing said so. Header, ledger and map row now do. Back-fill (2026-11-11): remainder is map row section 23's (g3b3) |
| `theories/Analysis/Gronwall.v` | differs, says so | the same, Lemma 2.7, p. 42, and (2.37)–(2.38) with `γ = 0`, p. 43, rendered 2026-11-07 | the header names the constant case and a continuous `φ`; the ledger row now names `φ` continuous on `R` too. Back-fill (2026-11-11): remainder is map row section 23's (g3a1) |
| `theories/Differential/MeanValueCurve.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 2.2.3, p. 7, author's PDF, 2026-11-07 | said "the statement is Wang's"; Wang bounds the increment by `‖f' (c)‖ ‖x - y‖` at some `c`, `mvi_curve` by a bound `M` on every derivative. Header and ledger now say so. Back-fill (2026-11-11): remainder is map row section 23's (b1a) |
| `theories/Differential/MeanValueIneq.v` | overstated, reworded | the same, and Lebl, *Basic Analysis II*, version 6.3, Proposition 8.4.2, p. 46, text, 2026-11-07 | the same weaker form, for `f` on all of `E`; Lebl's Proposition 8.4.2 is that form, matched one segment at a time. Header and ledger now say so. Back-fill (2026-11-11): remainder is map row section 23's (b1a) |
| `theories/Differential/StrictDeriv.v` | matches | Wang, *Banach Calculus* (2012-04-26), 3.2, p. 10, author's PDF, 2026-11-07 | cites the contraction estimate of Wang's proof as such; the notion is Mathlib's. Until now read only through the hint |
| `theories/Differential/InverseFunction.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 3.2, pp. 10–11, and Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.1, p. 51, both rendered 2026-11-07 | cited both "for the statement". The inverse here is unique in a closed ball, with no open `V`, `W` and no continuity or differentiability, where theirs is `Cᵖ` and `C¹`. The hypothesis, strict differentiability at `x₀`, is weaker. Header and ledger now say so. Back-fill (2026-11-11): remainder is map row section 23's (b2a) |
| `theories/Differential/InverseFunctionDeriv.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 3.2, p. 11, rendered 2026-11-07 | `(f⁻¹)' (b) = f' (f⁻¹ (b))⁻¹` at every `b`, with `f⁻¹` of class `Cᵖ`, in Wang; here at `b = f x₀` only. Header and ledger now say so; map row (b2) says "at the centre". Back-fill (2026-11-11): remainder is map row section 23's (b2a) |
| `theories/Differential/ImplicitLift.v` | matches | Wang, *Banach Calculus* (2012-04-26), 3.3, p. 11, rendered, and Lebl, *Basic Analysis II*, version 6.3, p. 55, text, 2026-11-07 | the lift of Wang's proof and Lebl's "complete the basis" remark after Proposition 8.5.5, cited as such; the ledger's locator now names the remark |
| `theories/Differential/ImplicitFunction.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), 3.3, p. 11, rendered, and Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.6, p. 55, text, 2026-11-07 | Wang's `g` is the unique continuous one and `Cᵖ`, Lebl's `C¹` on an open `W`; here `g` is unique pointwise in a closed ball and differentiable at `a` only, with no continuity. Header, ledger and map row (b3) now say so. Back-fill (2026-11-11): remainder is map row section 23's (b3a) |
| `theories/Differential/InverseFunctionRn.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.1, p. 51, rendered 2026-11-07 | the header named Lebl's stronger hypothesis but not his stronger conclusion, open `V`, `W` and `g` `C¹` on `W`; here `g` has a derivative at `f x₀` only. Now named. Back-fill (2026-11-11): remainder is map row section 23's (b4a) |
| `theories/Differential/ImplicitFunctionRn.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 8.5.6, p. 55, text, 2026-11-07 | Lebl's `g` is `C¹` on an open `W`; here it has a derivative at `a` only, the value his formula gives. Now named. Back-fill (2026-11-11): remainder is map row section 23's (b4a) |
| `theories/Functional/NormBall.v` | matches | none | cites no numbered result, only a step of `docs/hints/23-calculus.md` |
| `theories/Functional/ProductBanach.v` | matches | none | the same |
| `theories/Differential/FDeriv.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), section 2.1, the definition, Exercise 6 and 2.1.1, p. 4, rendered 2026-11-07 | the statements as Wang's, but for total maps on normed spaces where Wang's `f` is on an open `U` of a Banach space; nothing said so. Header, ledger and map row (a1) now do. Back-fill (2026-11-11): remainder is map row section 23's (a4) |
| `theories/Differential/FDerivChain.v` | overstated, reworded | Wang, *Banach Calculus* (2012-04-26), section 2.1, p. 4, and 2.1.4, p. 5, rendered 2026-11-07 | continuity and the chain rule as Wang's, for total maps where his `f : U → V`, `g : V → G` are on open sets; header and ledger now say so. `fderiv_local` cites nothing. Back-fill (2026-11-11): remainder is map row section 23's (a4) |
| `theories/Differential/FDerivBilinear.v` | differs, says so | Wang, *Banach Calculus* (2012-04-26), 2.1.2, p. 5, rendered 2026-11-07 | the header named Wang's Banach spaces and open set; the ledger row now does too. `fderiv_bilinear` is Exercise 7's case `k = 2`, uncited. Back-fill (2026-11-11): remainder is map row section 23's (a4) |
| `theories/Differential/FDerivEuclid.v` | matches | the same, section 2.1, p. 4 | cites only the definition `fderiv_iff_deriv` agrees with; the theorem is original |
| `theories/Algebra/ProductModule.v` | matches | none | cites no work |
| `theories/Functional/ProductNorm.v` | matches | none | cites Mathlib's `Prod.norm_def` for the choice of the max norm, no numbered result |
| `theories/Differential/Gateaux.v` | matches | Liberzon, *Calculus of Variations and Optimal Control Theory*, author's preliminary copy (dated August 9, 2011), 1.3.2, (1.33)–(1.37), pp. 16–17, 2026-11-07 | the first variation (1.34) as a derivative along lines, zero at a minimum along a line (1.37); fixed `A = V` in `fderiv_local_min`. Until now read only through the hint |
| `theories/Differential/FundamentalLemma.v` | matches | the same, Lemma 2.1, p. 30, Lemma 2.2, p. 33 | both lemmas, over variations differentiable on `R`, fewer than Liberzon's, so a weaker hypothesis; the header now says so. Until now read only through the hint |
| `theories/Differential/Lagrangian.v` | matches | none | cites no work |
| `theories/Differential/EulerLagrange.v` | differs, says so | the same, 2.3.1, (2.14), p. 29, and 2.3.3, (2.23), p. 33 | the header named `y` `C¹` on `R` and `L` differentiable in its last two slots; it now names Liberzon's `L ∈ C¹`. Until now read only through the hint |
| `theories/Differential/C1Interval.v` | wrong result or page | the same, 1.3.1, (1.31), p. 15 | cited p. 14 for the 1-norm, which is (1.31) on p. 15; the space is `C¹ ([a, b], Rⁿ)` and the file takes `n = 1`, unnamed. Header, ledger and hint corrected |
| `theories/Differential/C1Complete.v` | wrong result or page | the same, 1.3.1, pp. 14–15 | the same page; Liberzon does not state completeness, which the header now says |
| `theories/Differential/ActionDerivative.v` | wrong result or page | the same, (1.38), p. 17, and Exercise 2.3, p. 29 | `action_fderiv` is the first part of Exercise 2.3, (2.14) in the sense of (1.38) for the 1-norm, which nothing named; p. 14 was p. 15. Header, ledger and map row (a3c) now name the exercise |
| `theories/Differential/Gradient.v` | matches | none | cites only a step of `docs/hints/23-calculus.md` |
| `theories/Differential/SecondVariation.v` | wrong result or page | the same, 2.6, pp. 46–48, (2.57)–(2.61), pp. 47–48 rendered | `second_variation_nonneg` cited (2.61), the `P`, `Q` form after integrating by parts; it proves `δ²J ≥ 0` of p. 47 in (2.57)'s form, twice Liberzon's `δ²J`. Header, ledger and map row (b2) now say so |
| `theories/Differential/Plateau.v` | matches | the same, Figure 2.12, p. 49 | cites a figure, and says the formula is its own |
| `theories/Differential/Legendre.v` | differs, says so | the same, 2.6.1, (2.62), p. 49 | (2.62) with `y` only `C¹` and the cross term bounded directly, both named; Liberzon assumes `L ∈ C³` |
| `theories/Differential/MultiplierPlane.v` | differs, says so | the same, 1.2.2, (1.25), pp. 9–11 | the rule in two variables with one constraint, under weaker hypotheses, named. Back-fill (2026-11-11): remainder is map row section 23's Calculus of variations (b3b) |
| `theories/Differential/LagrangeMultiplier.v` | overstated, reworded | the same, 2.5.1, (2.50), pp. 42–44 | said `y` is an extremal of `J + λ C` (2.50), Liberzon's Euler–Lagrange equation for `L + λ M`; it proves the first variation of `J + λ C` zero, assuming some `η₀` with `δC (η₀) ≠ 0` for his `y` not an extremal of `C`, for a minimum. Header, ledger and map row (b3) now say so. Back-fill (2026-11-11): remainder is map row section 23's Calculus of variations (b3a) |
| `theories/Differential/WeakLimit.v` | matches | T. Schmidt, *Calculus of Variations*, lecture notes, Hamburg, version of 2020-03-09, section 2.3, p. 30, author's PDF, rendered 2026-11-07 | cites the page for weak convergence in a reflexive space, and names its own inner product space and functionals `⟨z, -⟩`; no numbered result |
| `theories/Differential/WeakCompact.v` | differs, says so | the same, "sequential weak compactness", p. 30, rendered | the header named the Hilbert space and the dense sequence; it now adds that the dense sequence is a hypothesis Schmidt's weak version lacks, as his footnote 11 says. The ledger note now does too. Back-fill (2026-11-11): remainder is map row section 23's (e1a) |
| `theories/Differential/DirectMethod.v` | overstated, reworded | the same, 2.1, (II), pp. 15–16, p. 15 rendered, the coercivity remark, p. 29; Garguichevich, Gariboldi, Marangunic and Pallara, MAT Serie A 13 (2006), section 1, Definitions 1.3, 1.5 and Theorem 1.6, p. 6, text, 2026-11-07 | Schmidt's `F` takes values in the extended reals, Garguichevich's in `]-∞, +∞]`; `J` here is real-valued, unnamed. Header, ledger and map row (e2) now say so, and name Schmidt's p. 29 remark for bounded sublevel sets. Back-fill (2026-11-11): remainder is map row section 23's (e2a) |
| `theories/Differential/ConvexWeakLSC.v` | overstated, reworded | Garguichevich et al. (2006), Theorem 1.7 (i), p. 7, rendered 2026-11-07 | one direction, in a Hilbert space, with continuity for lower semicontinuity, all named; `F : X → ]-∞, +∞]` there, `J` real-valued here, unnamed. Header, ledger and map row (e2) now say so. Back-fill (2026-11-11): remainder is map row section 23's (e2a) and (e2b) |
| `theories/Analysis/OpenSubsets.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 8.3.7, p. 38, rendered, and Proposition 8.4.6, p. 48, text, 2026-11-07 | `rpartial_compose_on` cited 8.3.7 "read through partials": Lebl asks only that `f` and `g` be differentiable at `p` and `f(p)` and concludes `g ∘ f` differentiable; here both have continuous partials on open sets and the conclusion is the partials. Header, ledger note 112 and map row (a) now say so. 8.4.6's one direction was named. Back-fill (2026-11-11): remainder is map row section 24's (a1); 8.3.7 at a point is section 5's `Analysis/VecChainRule` |
| `theories/Differential/CkOn.v` | differs, says so | the same, Definition 8.6.1, p. 60, text | names maps total on `Rⁿ`, the truncated existential and the empty predicate at `K = 0` |
| `theories/Analysis/ContinuityVec.v` | matches | none | cites no work |
| `theories/Hierarchy/ListSnoc.v` | matches | none | cites no work |
| `theories/Differential/CkOnCompose.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem B.2, p. 148, and `Cʳ` on p. 147, author's PDF, rendered 2026-11-07 | B.2's `Cʳ` part, `r ≥ 1`; ledger note 114 named the total maps and `MapsInto`, and the header now does too, with B.2's formula used in partials form |
| `theories/Differential/SmoothOn.v` | differs, says so | the same | Sjamaar's smooth is `Cʳ` for every `r ≥ 1` (p. 147), as `issmoothon_iff_isckon` has it; B.2 at `r = ∞`. The header now also names the total maps, as note 114 did |
| `theories/Differential/C1Diffeo.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem B.9, p. 151, author's PDF, rendered 2026-11-07; Lebl, *Basic Analysis II*, version 6.3, Theorem 10.7.2, p. 134, text | `IsC1DiffeoOn` is B.9's hypothesis, with `g`, `h` total and read on `U`, `V`, as the header says; Lebl's is named as for the Riemann integral. Note 116 read B.9 only through the hint until now and now quotes it |
| `theories/Differential/DiffeoMeasurable.v` | matches | Lebl, the same, p. 134 | cites 10.7.2 only as the theorem the file serves |
| `theories/Differential/DiffeoCube.v` | overstated, reworded | Lebl, the same, proof of 10.7.2, pp. 135–136, rendered 2026-11-07 | called its bound Lebl's cube estimate; Lebl bounds `‖g'(x)⁻¹ g'(y) - I‖ < ε` and gets `(1 + 4√n ε)ⁿ` on a rectangle, `cube_image_le` bounds the entries of `B · Dg y - I` by `η` and gets `(1 + η n)ⁿ` on a cube about the point. Header, docstring, ledger notes 116 and 118 and map row (b1) now say so |
| `theories/Differential/DiffeoGrid.v` | differs, says so | the same | follows the proof, and names the grid levels for Lebl's cover and Lebesgue measure for the Riemann integral |
| `theories/Differential/DiffeoGood.v` | differs, says so | the same | names continuity at each point for Lebl's uniform continuity on a compact set |
| `theories/Differential/DiffeoCells.v` | wrong result or page | the same, and p. 137, rendered 2026-11-07 | cited pp. 135–136 for the proof's summing of the bounds on small rectangles, which is on p. 137; batch 7 marked it matches before p. 137 was read. Header, map row (b2b) and hint now cite pp. 135–137 |
| `theories/Differential/DiffeoOpen.v` | wrong result or page | the same, and p. 137, rendered 2026-11-07 | an inequality for open `W ⊆ U` and Lebesgue measure; Lebl's inequality, for a compact rectangle, is on p. 137, outside the cited pp. 135–136, and two docstrings called the bound Lebl's. Header, docstrings and map row (b2b) corrected; batch 7 had marked it differs, says so |
| `theories/Measure/HalfOpenBox.v` | matches | none | cites no work |
| `theories/Analysis/ContinuityDet.v` | matches | none | cites no work |
| `theories/Differential/DiffeoLsc.v` | wrong result or page | Lebl, the same, proof of 10.7.2, pp. 135–137, rendered 2026-11-07 | said Lebl's proof is for a continuous function; Lebl's `f` is Riemann integrable, reduced to `f ≥ 0` on pp. 136–137 and bounded by an upper sum on p. 137, outside the cited pp. 135–136. Header and map row (b2c) corrected |
| `theories/Differential/DetMeasurable.v` | matches | none | cites no work |
| `theories/Measure/DyadicSteps.v` | matches | none | cites no work |
| `theories/Differential/DiffeoOpenEq.v` | matches | Sjamaar, the same, B.9, p. 151; Lebl, the same, 10.7.2, p. 134, and its last step, p. 137 | cites both as the theorem it follows, states its own case, open `W`, and names that the inverse is Sjamaar's hypothesis and Lebl's conclusion |
| `theories/Differential/DiffeoMeasurableEq.v` | differs, says so | Sjamaar, the same, B.9, p. 151 | measurable `E ⊆ U` for B.9's integrable functions, named |
| `theories/Differential/DiffeoIntegral.v` | differs, says so | the same | quotes B.9 and names `f` read on `V` through `1_V` and the integrability shown equivalent; `integral_diffeo` asks no integrability, by the library's `integral` |
| `theories/Measure/VecOpenSigma.v` | overstated, reworded | Tao, *An Introduction to Measure Theory* (2011), Exercise 1.7.19 (iv), p. 195 of the author's preliminary version (<https://terrytao.files.wordpress.com/2012/12/gsm-126-tao5-measure-book.pdf>, PDF page = printed page + 16), rendered 2026-11-07 | cited the exercise for the statement, unnamed that Tao's is two Borel factors `Rᵈ`, `Rᵈ'` and this `n` factors `R` through cylinders, with no page. Header and ledger row now say so. `VecGrid` and `VecBoxUnique` cite the same exercise and are unswept. Back-fill (2026-11-11): remainder is map row section 13's Integration on `R`ⁿ (a2a) |
| `theories/Differential/Forms.v` | overstated, reworded | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Definition 7.16, p. 99, and Proposition 2.1, p. 19, rendered 2026-11-07 (<https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf>, PDF page = printed page + 6) | quoted 7.16 without its "depends smoothly on `x`", which `IsFormOn` does not ask; header and ledger row now name it, and that 2.1 is for chapter 2's product `Σ f_I dx_I`, here the pointwise wedge |
| `theories/Tensor/Wedge.v` | matches | the same, Exercise 7.7, p. 100, and the product of covectors as a determinant, p. 96, rendered 2026-11-07 | cites 7.7 for `Alt` and (iv), with which the normalisation `1 / (k! l!)` agrees; claims no result of Sjamaar's. The hint had called the normalisation Spivak's, unread; it now cites 7.7 (iv) |
| `theories/Tensor/BlockSign.v` | matches | none | cites no work |
| `theories/Tensor/WedgeComm.v` | matches | the same, Proposition 2.1, p. 19 | `b ∧ a = (-1)^(k l) a ∧ b`, for any `a`, `b`, with `v` read through `transport Fin (nat_add_comm k l)` |
| `theories/Tensor/PermExtend.v` | matches | none | cites no work |
| `theories/Tensor/WedgeAssoc.v` | source unread | none | attributes the absorption argument to Spivak, *Calculus on Manifolds*, chapter 4, not read and says so; a backlog line of 2026-11-07 asks for it |
| `theories/Differential/ExtDeriv.v` | overstated, reworded | the same, section 2.2, p. 20, Propositions 2.5 and 2.6, pp. 21–22, rendered 2026-11-07 | cited 2.5(i), linearity, which the file does not prove (`rpartial_ext_deriv` carries partials to partials; additivity is `FormSums`' `ext_deriv_plus`). Header, ledger row and map row (b) now cite only 2.6, which Sjamaar proves for `C²`, as `ext_deriv_ext_deriv` asks |
| `theories/Differential/FormPartials.v` | matches | none | cites no work |
| `theories/Tensor/WedgeLinear.v` | matches | none | cites no work |
| `theories/Differential/Pullback.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), section 3.2, p. 39, and Proposition 3.10, p. 40, rendered 2026-11-07 | the pullback along any matrix field `J`, Sjamaar's along a smooth `φ` by substitution; named, with naturality for the product of the matrices, "as the chain rule gives for Jacobians", and `φ*(dyᵢ) = dφᵢ` when `J`'s rows are `φ`'s partials |
| `theories/Differential/PullbackExtDeriv.v` | differs, says so | the same, Theorem 3.11, p. 41, rendered 2026-11-07 | Sjamaar's `φ` smooth; here `φ` of class `C²` and `w` of class `C¹`, named, and that the proof is not Sjamaar's |
| `theories/Differential/FormSums.v` | matches | none | cites no work |
| `theories/Tensor/WedgeOneLast.v` | matches | none | cites no work |
| `theories/Tensor/WedgeOne.v` | overstated, reworded | the same, proof of Theorem 5.11, p. 70, rendered 2026-11-07 | the ledger row cited the proof "for the statement", the wedge expansion `(a ∧ b)(v) = Σᵢ (-1)ⁱ a(vᵢ) b(v without i)`, which Sjamaar does not state; his step `d (gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_k) = (-1)^(i+1) ∂gᵢ/∂tᵢ dt₁ ⋯ dt_k` follows from it on the standard basis. Header and ledger row now say so |
| `theories/Differential/ExtDerivExpand.v` | differs, says so | the same | `ext_deriv_basis` gives Sjamaar's step for every `w`, places counted from `0`, named |
| `theories/Differential/VecInsert.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), section 5.2, p. 66, rendered 2026-11-07 | cites the faces `c_{i,ρ}`, "insert `ρ` in the `i`-th slot", for the shape; claims no result |
| `theories/Differential/StokesBox.v` | differs, says so | the same, Theorem 5.11 and its proof, pp. 70–71, and Exercise 5.6 (ii) and (iii), p. 72, rendered 2026-11-07 | 5.11 for the identity cube and `w` with continuous partials on all of `R^(k+1)`, places from `0`, named; Green's and Gauss's formulas on the unit square and cube, for any 2-chain and `n`-chain in Sjamaar, named. Back-fill (2026-11-11): remainder is map row section 24's Stokes's theorem for chains (b1) |
| `theories/Topology/SupContinuous.v` | matches | none | cites no work |
| `theories/Differential/StokesCube.v` | differs, says so | the same, section 5.1, pp. 63 and 65, section 5.2, p. 66, Theorem 5.11, pp. 70–71 | `C²` cube on all of `R^(k+1)` and `C¹` form on all of `Rⁿ`, named; the header now also names Sjamaar's smooth cube on `[0,1]^(k+1)` and form on an open `U` |
| `theories/Differential/StokesChain.v` | wrong result or page | the same, pp. 65–67 and 70–71 | cited section 5.2, pp. 66–67, for chains, which Sjamaar defines in section 5.1, p. 65; and glossed his `∂c = Σᵢ Σ_ρ (-1)^(i+ρ) c_{i,ρ}` "with places counted from 0", which read so gives the opposite sign; his places count from `1`. Header, ledger row and hint corrected, and the header names chains as lists, not formal combinations |
| `theories/Differential/PullbackPartials.v` | matches | the same, Theorem 5.11, p. 70 | cites 5.11 for the use, names that Sjamaar assumes the cube and form smooth; claims no result of his |
| `theories/Differential/StokesBoxOn.v` | differs, says so | the same | 5.11 for the identity cube and `w` of class `C¹` on an open set containing it, named |
| `theories/Differential/StokesCubeOn.v` | differs, says so | the same | `C²` cubes on an open `W` containing `[0,1]^(k+1)` and mapping it into `U`, `w` of class `C¹` on `U`, named |
| `theories/Analysis/IntegralRel.v` | matches | none | cites no work |
| `theories/Analysis/JointContinuityVec.v` | matches | none | cites no work |
| `theories/Analysis/RadialIntegral.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), the cylinder operator `κ` and Lemma 10.7, p. 128, rendered 2026-11-07 | cites `κ` for the use; claims no result of Sjamaar's |
| `theories/Differential/VecPrepend.v` | matches | none | cites no work |
| `theories/Differential/HomotopyOp.v` | matches | the same, p. 128, Theorem 10.17, p. 131, and Exercise 10.3, p. 136, rendered 2026-11-07 | `K` is `κ φ*` for the contraction `φ (x, t) = x₀ + t (x - x₀)`, with Sjamaar's `dt` in front: `(φ* w)(∂ₜ, v) = tᵏ w (φ (x, t)) (x - x₀, v)`; the radial form is said to be worked out here |
| `theories/Differential/PrependAlternating.v` | matches | none | cites no work |
| `theories/Differential/HomotopyOpForm.v` | matches | none | cites no work |
| `theories/Differential/Poincare.v` | overstated, reworded | the same, Lemma 10.7, p. 128, and its proof, p. 129, Theorem 10.8, p. 129, Theorem 10.17, p. 131, and its proof, pp. 131–132, and Exercise 10.3, p. 136, rendered 2026-11-07 | called `poincare_lemma` "a closed form is exact", but its `η = K w` is stated only to have partials, not to be a form or of class `C¹`, so it is not `IsExactOn` (`DeRhamStar`'s `star_exact` is); Sjamaar's primitive is a smooth form. Header, docstring, ledger row and map row (b) now say so, and name `C¹` for Sjamaar's smooth `w` |
| `theories/Differential/Chart.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.1, p. 1, rendered 2026-11-07 | charts as Michor's homeomorphisms onto open sets of `Rⁿ`, as unbundled data; claims no result |
| `theories/Differential/Atlas.v` | differs, says so | the same, 1.1–1.4, pp. 1–4, pp. 1, 3 and 4 rendered 2026-11-07 | Michor's manifolds separable and metrizable; here Hausdorff with a countable base, named, with the metrization step. Back-fill (2026-11-11): remainder is map row section 24's Smooth manifolds (a3) |
| `theories/Differential/SmoothLocal.v` | matches | the same, 1.3, p. 3 | cites 1.3 for the use; claims no result of Michor's |
| `theories/Differential/SmoothMap.v` | differs, says so | the same, 1.3, p. 3, rendered 2026-11-07 | continuity and every pair of charts read on its open domain, for Michor's chart at each `x` with `f(U) ⊆ V`, named as the equivalent form |
| `theories/Analysis/RealPoly.v` | matches | none | cites no work |
| `theories/Analysis/SmoothStep.v` | matches | the same, proof of 1.5, p. 4, rendered 2026-11-07 | Michor's `h`, smooth on `R` |
| `theories/Differential/SmoothOne.v` | matches | the same | `h` smooth as a map on `R¹` |
| `theories/Differential/SmoothBump.v` | matches | the same | `h(r² - \|x - c\|²)` on `Rⁿ`, Michor's `f_{α,x}` before the chart |
| `theories/Differential/ClosedBall.v` | matches | the same | claims no result; the header had called Michor's `εDⁿ` "this ball read through a chart", where it is this ball in `Rⁿ` with `c = 0` and `r = ε`, now said |
| `theories/Differential/ChartBump.v` | differs, says so | the same | any closed ball inside the chart's `Vcᵢ`, for Michor's `εDⁿ` about the chart's centre inside `u(U ∩ U_α)`; `chart_bump_zero`'s docstring now says `Ucᵢ` stands for `U ∩ U_α` |
| `theories/Topology/Lindelof.v` | differs, says so | the same | any space with a countable base, where Michor's base is the metric balls about a countable dense set, named |
| `theories/Differential/BumpCover.v` | differs, says so | the same, proof of 1.5, pp. 4–5, rendered 2026-11-07 | covers by the bumps' positive sets, where Michor covers by the interiors of their supports; header and ledger row now name it, and give pp. 4–5 for p. 4 |
| `theories/Differential/SmoothInv.v` | matches | the same, proof of 1.5, p. 5 | the ingredients of Michor's `gₙ` and `gₙ / g`; claims no result |
| `theories/Differential/LocalSum.v` | matches | the same | Michor's "locally only a finite sum"; `IsLocallyFinite`, terms `0` on a neighbourhood past a bound, is his locally finite supports for a sequence |
| `theories/Differential/BumpSum.v` | differs, says so | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), proof of 1.5, p. 5, rendered 2026-11-07 | Michor's `gₙ` counted from `0`, with `1/(k+1)` for his `1/n`, named; local finiteness on `{fₖ > 1/(N+1)}` where Michor uses `V = {fₙ > fₙ(x)/2}`, now named |
| `theories/Differential/Partition.v` | differs, says so | the same, Theorem 1.5 and its proof, pp. 4–5 | indexed by `nat`, for a Hausdorff `M` with a countable base, named |
| `theories/Differential/LabelSum.v` | matches | the same, p. 5 | cites the re-indexing for the use; claims no result |
| `theories/Differential/PartitionCover.v` | differs, says so | the same | Theorem 1.5 indexed by the cover, for a Hausdorff `M` with a countable base where Michor's is separable and metrizable; named in the docstring, and now in the ledger row. Back-fill (2026-11-11): remainder is map row section 24's Smooth manifolds (a3) |
| `theories/Differential/Tangent.v` | matches | the same, 1.7–1.8, p. 6, rendered 2026-11-07 | Michor's own "so `TₓM` consists of all linear mappings `Xₓ : C^∞(M) → R`" with Leibniz's rule at `x` |
| `theories/Differential/ChartDerivation.v` | matches | the same, 1.8, p. 7, rendered 2026-11-07 | `∂/∂uⁱ\|ₓ(f) = ∂(f ∘ u⁻¹)/∂xⁱ (u(x))` |
| `theories/Differential/TangentLocal.v` | matches | the same, 1.8, p. 6 | Michor's factoring through germs, by one chart bump where he cites 1.5, named |
| `theories/Analysis/RadialContinuity.v` | matches | the same, 1.7, p. 6 | cites Michor's `hᵢ` for the use; claims no result |
| `theories/Differential/Hadamard.v` | differs, says so | the same | Michor's `f(x) = f(a) + Σ hᵢ(x)(xⁱ - aⁱ)` on `Rⁿ`, here on an open set star-shaped about `c`, named |
| `theories/Differential/ChartExtend.v` | matches | the same, 1.7–1.8, p. 6 | claims no result |
| `theories/Differential/TangentChart.v` | differs, says so | the same | Michor's expansion of 1.7 read in a chart, as `β(p) X f = Σⱼ ∂ⱼ(f ∘ ψᵢ)(c) X(Yⱼ)` with cut-off coordinates, the bump `β²` named as taking the place of one equal to `1` near `p` |
| `theories/Differential/TangentBasis.v` | differs, says so | the same, 1.7, p. 6, and 1.8, pp. 6–7, rendered 2026-11-07 | `TₓM ≃ Rⁿ` with the chart derivations primitive where Michor goes through `Tₓu`, named; `X = Σⱼ X(uʲ) ∂/∂uʲ\|ₚ` with `X`'s coordinates as coefficients, named |
| `theories/Differential/Cotangent.v` | wrong result or page | the same, 3.3, p. 22, and 9.1, p. 115, rendered 2026-11-07 | cited only 3.3, for the differential, and called `df = Σⱼ ∂ⱼf duʲ` Michor's; his cotangent bundle, the dual, and its frame `(duʲ)` are in 9.1, p. 115, and he does not write the expansion. Header, docstring, ledger row and map row (d4) now cite 9.1 and say so |
| `theories/Differential/VectorField.v` | differs, says so | the same, 3.1, p. 21, and 3.3, p. 22, rendered 2026-11-07 | 3.3 with a section's smoothness taken as smoothness on every function, named; `vector_field_chart`, the lemma of 3.1, has `X(x)`'s chart coordinates for Michor's `X(x)(uʲ)`, now named |
| `theories/Differential/TangentMap.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.11, p. 8, rendered 2026-11-07 | `tangent_map` is Michor's `(T_x f X)(h) = X(h ∘ f)`; linearity is his, functoriality claims no source |
| `theories/Differential/ManifoldForm.v` | differs, says so | the same, 9.4, p. 117, rendered 2026-11-07; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Definition 7.16, p. 99, rendered 2026-11-07 | fields of alternating multilinear maps without the smooth dependence on the point both authors ask, which the header defers to a later file; the ledger row now names `SmoothForm`'s `IsSmoothForm`. The wedge's `1 / (k! l!)` is Michor's |
| `theories/Differential/ManifoldFormPullback.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.5, p. 117 | Michor's 9.5 (1), with `f*(φ ∧ ψ) = f*φ ∧ f*ψ`, `(g ∘ f)* = f* ∘ g*` and `Id* = Id`; that `f*φ` is smooth is `SmoothForm`'s |
| `theories/Differential/ChartJacobian.v` | matches | the same, 1.11, p. 8 | the quoted "the matrix of `T_x f` ... is just the Jacobi matrix" is Michor's |
| `theories/Differential/FormChart.v` | wrong result or page | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, p. 99 and Definition 7.1, p. 92, rendered 2026-11-07; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.11, p. 8, and 9.1, p. 115 | `chart_form_differential`'s docstring called `df = Σⱼ ∂ⱼf duʲ` Michor's, which he does not write (as `Cotangent` found); docstring and ledger row now say so. The transformation law is Sjamaar's (7.1) with `i` and `j` swapped, for charts of an abstract atlas where his manifolds lie in `Rᴺ` |
| `theories/Differential/SmoothSum.v` | matches | none | cites no work |
| `theories/Differential/SmoothForm.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, p. 99; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.4–9.5, p. 117 | `IsSmoothForm` is Sjamaar's requirement that the `f_I` be smooth, read through charts (`issmoothform_iff_basis`); `issmoothform_pullback` is Michor's `f*φ ∈ Ωᵏ(N)` |
| `theories/Differential/ChartExtDeriv.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, section 7.1, p. 92; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.8, pp. 120–121, rendered 2026-11-07 | Sjamaar's `(dα)ᵢ = dαᵢ` and his check of (7.1) for `dα`, by Theorem 3.11 as he does; Michor's 9.8 (3) in a chart |
| `theories/Differential/ManifoldExtDeriv.v` | matches | the same, and Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 9.9 (3), (4), p. 121, rendered 2026-11-07 | `d` defined through charts, Sjamaar's way, which Michor's 9.8 (3) shows agrees with his (2); `d ∘ d = 0` and `f* ∘ d = d ∘ f*` as 9.9 (3), (4) |
| `theories/Differential/TransitionJacobian.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.6, p. 127, rendered 2026-11-07 | `transition_jacobian i j` is Michor's `d(u_β ∘ u_α⁻¹)` for `α = i`, `β = j`; the cocycle laws claim no source |
| `theories/Differential/Orientation.v` | matches | the same, 10.6–10.7, p. 127; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, section 8.2, pp. 105–106, rendered 2026-11-07 | `IsOrientedAtlas` is Michor's condition; `IsOrientation`, a sign on each chart changing by the sign of the determinant, is his normed section of `Or(M)`, as the header says; Sjamaar's continuous orientation of the tangent spaces is not the definition used |
| `theories/Differential/ReflectCoord.v` | matches | none | cites 10.7 only through `OrientationAtlas`; claims no result |
| `theories/Differential/ReflectedChart.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.7, p. 127 | Michor calls the equivalence "obvious", as the header says; the construction is the file's |
| `theories/Differential/OrientationAtlas.v` | matches | the same | the quoted condition `det d(u_α ∘ u_β⁻¹)(u_β(x)) > 0` and "for the smooth structure of `M`" are Michor's; the converse direction is `Orientation`'s `isorientation_one_iff` |
| `theories/Differential/TransitionDiffeo.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.3, p. 125, rendered 2026-11-07 | the quoted "the diffeomorphisms `u_α ∘ v_β⁻¹ : v_β(U_α ∩ V_β) → u_α(U_α ∩ V_β)`" is Michor's; the file proves them C¹ diffeomorphisms, the hypothesis of the change of variables |
| `theories/Differential/ChartIntegral.v` | matches | the same, and 10.7, p. 128, rendered 2026-11-07 | the integral through one chart is Michor's oriented `∫ ω^α dy¹ ∧ … ∧ dyᵐ`; `chart_integral_transition` is his step through `\|det d(u_α ∘ v_β⁻¹)\|` for a top form on an oriented atlas, as the header says |
| `theories/Differential/CompactIntegrable.v` | matches | the same, 10.3, p. 125 | the integrability Michor uses without comment, as the header says |
| `theories/Differential/ChartSum.v` | matches | the same | Michor's exchange of `∫` and `Σ_β` |
| `theories/Differential/PartitionIntegral.v` | differs, says so | the same, and 10.7, p. 128 | the lemma's double sum for one atlas, named; finite lists of bumps summing to `1` where `w` is not `0`, for Michor's partition of unity `f_α` indexed by the atlas, now named in the header and ledger row |
| `theories/Differential/PartitionExists.v` | wrong result or page | the same, Theorem 1.5, p. 4, and its proof, p. 5, rendered 2026-11-07 (batch 13) | cited "Theorem 1.5 (p. 5)"; the theorem is on p. 4, and the file uses the sequence `gₙ` of its proof, on p. 5. Header and ledger row now say so |
| `theories/Differential/ManifoldIntegral.v` | differs, says so | the same, 10.3, p. 125, and 10.7, p. 128 | Michor's `∫_M ω` on an oriented atlas, for a compactly supported smooth top form, through every finite partition of `PartitionIntegral`, named |
| `theories/Differential/CrossChart.v` | matches | the same, 10.3, p. 125 | one step of the lemma's proof, for a diffeomorphism, which for the identity is Michor's step between two atlases, as the header says |
| `theories/Differential/DiffeoManifoldIntegral.v` | differs, says so | the same | the lemma of 10.3, for a density and two atlases, here for top forms on oriented atlases and an orientation-preserving diffeomorphism, the generalisation named. Back-fill (2026-11-11): remainder is map row section 24's Forms on manifolds (c3) |
| `theories/Differential/HalfSpace.v` | differs, says so | the same, 10.8, p. 128, rendered 2026-11-07 | Michor's half-space `x₁ ≤ 0`, indexed from `0`; smoothness by an extension near each point, for his one extension on a neighbourhood of the domain, named |
| `theories/Differential/HalfJacobian.v` | matches | the same, 10.10, p. 129, rendered 2026-11-07 | makes Michor's `du_αβ(x)` at a boundary point precise; claims no result |
| `theories/Differential/HalfAtlas.v` | differs, says so | the same, 10.8, p. 128 | one atlas, for Michor's equivalence class, on any `M`, for his second countable metrizable one; the header and ledger row now name both, as `Atlas` does. Back-fill (2026-11-11): remainder is map row section 24's Smooth manifolds (a3) |
| `theories/Differential/HalfBoundary.v` | matches | the same | Michor's `u_αβ` preserving the boundary, and the boundary through one, equivalently any, chart; the proof by a local maximum where he cites the inverse function theorem, named |
| `theories/Differential/BoundaryChart.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.8, p. 128, rendered 2026-11-07 | the chart of the boundary behind Michor's "obviously `∂M` is itself a smooth manifold of dimension `m − 1`"; the construction is the file's, as the header says |
| `theories/Differential/BoundaryAtlas.v` | differs, says so | the same | Michor's "obviously" sentence, for one atlas, Hausdorff with a countable base, for his equivalence class on a second countable metrizable space; the header and ledger row now name it, as `HalfAtlas` does. Back-fill (2026-11-11): remainder is map row section 24's Smooth manifolds (a3) |
| `theories/Differential/DetFirstRow.v` | matches | the same, Lemma 10.10, p. 129, rendered 2026-11-07 | the header cites no work; `det_first_row`'s quoted `det du = λ det(du \| 0 × R^{m-1})` is Michor's |
| `theories/Differential/HalfJacobianTop.v` | differs, says so | the same | the top row `(λ, 0, …, 0)` of the proof of Lemma 10.10; `λ ≥ 0` off `- e₀` and `λ > 0` from `det J > 0`, where Michor reads `λ > 0` off `- e₁`; the header and ledger row now say so |
| `theories/Differential/HalfOrientation.v` | matches | the same, and 10.7, p. 127 | `IsOrientedHalfAtlas` is the oriented atlas the proof of Lemma 10.10 starts from, 10.7's condition at boundary points too; `half_transition_factors_pos` is the proof's `λ > 0` and `det(du \| 0 × R^{m-1}) > 0`; the empty dimension `1` case is named |
| `theories/Differential/BoundaryOrientation.v` | differs, says so | the same, Lemma 10.10, p. 129 | `isorientedatlas_boundary` is the proof's conclusion, that the restricted atlas is oriented; the lemma's "canonical", independence of the oriented atlas, is not proved, now named in the docstring, header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's Manifolds with boundary (c1) |
| `theories/Differential/StokesBoxGeneral.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 5.11, p. 70, rendered 2026-11-07 | the step of 5.11's proof for one cube, here the identity on any box with continuous partials and no chains; the header said "for the unit cube" and now names each difference, as does the ledger row |
| `theories/Differential/CompactSupportForm.v` | matches | the same, Theorem 9.9, step 1, p. 119, rendered 2026-11-07 | the quoted box "(9.2)" and the coefficients and partials vanishing along its walls are Sjamaar's |
| `theories/Differential/StokesHalf.v` | wrong result or page | the same, and Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.11, pp. 129–130, rendered 2026-11-07 | cited Michor 10.11 "(p. 129)"; the computation in one chart that the file follows, `∫_U d(fω) = ∫ ω₁(0, x², …, xᵐ)`, is on p. 130. The header and ledger row now say so, and name the `C¹` form on all of `R^(n+1)` for Sjamaar's smooth form on the half-space |
| `theories/Differential/SmoothPlateau.v` | matches | none | cites no work |
| `theories/Differential/HalfExtDeriv.v` | matches | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 9.9, step 1, p. 119 | Sjamaar's "smooth functions `gᵢ` defined on `Hⁿ`"; the file says what that means on an open subset, `C¹`, as the header says |
| `theories/Differential/FormCutoff.v` | matches | none | cites no work |
| `theories/Differential/StokesHalfChart.v` | differs, says so | the same, step 2, p. 120, rendered 2026-11-07 | the third equality, for a form supported where one extension serves, named; the quotation "which uses step 1" was not Sjamaar's words, now "the third equality uses step 1" |
| `theories/Differential/HalfHull.v` | differs, says so | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.8, p. 128 | smoothness by an extension near each point, for Michor's one extension on a neighbourhood of the domain; the header said "as in Michor" and now names it, as does the ledger row |
| `theories/Differential/HalfForm.v` | wrong result or page | the same; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 9.9, p. 119 | the header's citations match; the docstring called `ω_α = (u_β ∘ u_α⁻¹)^* ω_β` Michor's, which is not in 10.3–10.8 (pp. 125–128), and a search of the text of pp. 110–128 did not find it; the attribution is dropped |
| `theories/Differential/HalfBump.v` | differs, says so | the same, proof of 1.5, p. 4, rendered 2026-11-07, and 10.8, p. 128 | Michor's bump `f_{α,x}` of p. 4, here a plateau, as the header says, in a chart with boundary |
| `theories/Differential/HalfPartition.v` | wrong result or page | the same, proof of 1.5, p. 5, rendered 2026-11-07; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, pp. 118 and 120, rendered 2026-11-07 | cited "proof of 1.5 (p. 4)" for "the same sum": Michor's `gₙ = h(fₙ) h(1/n - f₁) ⋯` are on p. 5 and are divided by their sum, unlike the sweep; and said a finite family on a compact set is "what Sjamaar uses", where his partition is locally finite and subordinate to the atlas (p. 118). Header and ledger row now say so |
| `theories/Differential/HalfInterior.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.8, p. 128, rendered 2026-11-07 (batch 19) | follows 10.8's interior points mapped to interior points; the bounds and integrability are the file's own, as the header says |
| `theories/Differential/HalfChartIntegral.v` | differs, says so | the same, 10.3, p. 125, 10.7, pp. 127–128, and 10.11, pp. 129–130, rendered 2026-11-07 | `half_top` is Michor's `ω^α`, indexed from `0`; 10.3 and 10.7 are stated without boundary and 10.11 uses them through charts with boundary, which the header now names, with the integral taken over the interior |
| `theories/Differential/HalfPartitionIntegral.v` | differs, says so | the same | the lemma's double sum for one atlas, through finite lists of bumps for Michor's partition of unity indexed by the atlas, now named in the header and ledger row, as in `PartitionIntegral` |
| `theories/Differential/HalfIntegral.v` | differs, says so | the same | Michor's `∫_M ω` through every finite partition, on a manifold with boundary, where 10.3 and 10.7 are stated without one; now named in the header and ledger row |
| `theories/Differential/HalfFormDeriv.v` | wrong result or page | the same, 10.11, pp. 129–130 | the header's citations match ("Clearly `dω` again has compact support", p. 129); the docstring of `half_d_transition` called `ω_α = u_αβ^* ω_β` Michor's, the claim dropped from `HalfForm` in batch 18; attribution dropped |
| `theories/Differential/BoundaryForm.v` | matches | the same, Lemma 10.10 and 10.11, pp. 129–130 | `boundary_form` is Michor's `i^*ω`; the reading at `(0, t)` on `(0, v)` is his `fω\|∂U = i^*(fω) = ω₁ du² ∧ … ∧ duᵐ` of p. 130 |
| `theories/Differential/StokesManifold.v` | differs, says so | the same, 10.11, pp. 129–130; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 9.9, pp. 119–120, rendered 2026-11-07 | 10.11 on one oriented atlas with boundary on a Hausdorff space, for Michor's class of atlases on a second countable metrizable space, with the restricted atlas's boundary orientation; the header named the dimension-`1` restriction and now names these, as does the ledger row; cited p. 129 for a proof that runs to p. 130. Back-fill (2026-11-11): remainder is map row section 24's Stokes on manifolds with boundary (c5) |
| `theories/Differential/StokesHalfReading.v` | differs, says so | the same | the one-chart step of both proofs, for a reading with extensions only near each point, named; Michor's "it suffices to show that for each α" is on p. 130, and the citation now says pp. 129–130 |
| `theories/Differential/HalfNull.v` | overstated, reworded | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 10.7, p. 128, and 10.11, p. 130 | said Michor "takes this as read"; he integrates over the half-open `u(U)` where 10.7 speaks of an open subset, and says nothing of the two agreeing; the header and ledger row now say that |
| `theories/Differential/ClosedForms.v` | matches | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 11.1, p. 131, rendered 2026-11-07 (batch 20); Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, section 10.3, pp. 131 and 135, rendered 2026-11-07 | Michor's `Z` and `B` in one degree on an open set of `Rⁿ`, as the header says; "forms of degree `-1` are by definition `0`" is Sjamaar's, p. 131 |
| `theories/Differential/DeRham.v` | differs, says so | the same, 11.1–11.2, p. 131, and p. 135 | `Hᵏ` as Michor's `Z/B` and Sjamaar's `E/F`; the header cited 11.2 for `H⁰`, Michor's locally constant functions, of which the file proves only that different constants differ (`derham_const_inj`), now named in the header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's De Rham on open subsets (a1) |
| `theories/Differential/DeRhamPullback.v` | differs, says so | the same, 11.1, p. 131 | Michor's `f* : H*(N) → H*(M)`, an algebra homomorphism, here a map of sets in each degree; now named in the header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's De Rham on open subsets (a1) |
| `theories/Differential/DeRhamHomotopy.v` | differs, says so | the same, 11.4, p. 132; Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Theorem 10.8 and Corollary 10.9, p. 129, rendered 2026-11-07 | Michor's lemma, with his `h ∈ C^∞(R × M, N)`, and Sjamaar's 10.9, for open sets of `Rⁿ`, named in the header's first line and now in the ledger row |
| `theories/Differential/CylinderExact.v` | differs, says so | Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, Lemma 10.7, p. 128, and its proof, p. 129 | for closed forms only, named; on `U × R` for Sjamaar's `M × [0, 1]`, now named in the header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's De Rham on open subsets (b1) |
| `theories/Differential/CylinderOp.v` | differs, says so | the same, p. 128 | Sjamaar's `κ`, with `dt` in the first slot as his `g_J(x, t) dt dx_J`; on `U × R` for his `M × [0, 1]`, now named |
| `theories/Differential/CylinderSmooth.v` | matches | the same | claims no result of Sjamaar's; makes his `κ` a map between smooth forms, as the header says |
| `theories/Analysis/CylinderPartial.v` | matches | the same | claims no result of Sjamaar's; differentiation under his integral `∫₀¹ g_J(x, t) dt` |
| `theories/Analysis/CylinderIntegral.v` | matches | the same | claims no result of Sjamaar's; his `∫₀¹ g_J(x, t) dt` exists and is continuous |
| `theories/Differential/StarContraction.v` | matches | the same, Theorem 10.17 and its proof, p. 131, rendered 2026-11-07 | the proof's contraction `φ` with `φ(x, 0) = x₀` and `φ(x, 1) = x`, for a star-shaped open set, here on `U × R`, as the header's first line says |
| `theories/Differential/DeRhamStar.v` | differs, says so | the same, Theorems 10.17, p. 131, and 10.25, p. 135; Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 11.12, p. 138, rendered 2026-11-07 | Sjamaar's theorems and Michor's example, for a contractible manifold, here for a star-shaped open set of `Rⁿ`, named. Back-fill (2026-11-11): remainder is map row section 24's De Rham on manifolds (b2) |
| `theories/Differential/ManifoldClosedForms.v` | differs, says so | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 11.1, p. 131, rendered 2026-11-07 (batch 21); Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), author's PDF, section 10.3, p. 135, rendered 2026-11-07 | Michor's `Z(M)` and `B(M)` in one degree, without his subalgebra and ideal; his `M` second countable and metrizable, possibly with boundary, here Hausdorff with one smooth atlas, without boundary; both now named in the header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's De Rham on manifolds (a1) |
| `theories/Differential/ManifoldDeRham.v` | differs, says so | the same | Michor's `Hᵏ(M) = Z/B` and Sjamaar's `E/F` as a set quotient; the header named the missing vector space and now also Michor's algebra and the manifold, as `ManifoldClosedForms` does; it cites no 11.2. Back-fill (2026-11-11): remainder is map row section 24's De Rham on manifolds (a1) |
| `theories/Differential/ManifoldDeRhamPullback.v` | differs, says so | the same, 11.1, p. 131 | Michor's `f* : H*(N) → H*(M)`, an algebra homomorphism, here a map of sets in each degree, and the manifolds as in `ManifoldClosedForms`; now named in the header and ledger row, as in `DeRhamPullback`. Back-fill (2026-11-11): remainder is map row section 24's De Rham on manifolds (a1) |
| `theories/Differential/CylinderAtlas.v` | differs, says so | Michor, *Topics in Differential Geometry* (2008), author's PDF (preface April 2008), 1.14, p. 11, and proof of 11.4, p. 133, rendered 2026-11-07 | 1.14's product atlas `(U_α × V_β, u_α × v_β)` and smooth projections, with the factor `R` and its one chart; Hausdorff, but not second countable, where Michor's product is again a manifold; the map row named that, and now the header and ledger row do; the swapped `ins_t` was named. Back-fill (2026-11-11): remainder is map row section 24's Smooth manifolds (e1) |
| `theories/Differential/CylinderField.v` | differs, says so | the same, proof of 11.4, p. 133 | Michor's unit vector field `T = ∂/∂t` on `R × M`, here a tangent vector at each point of `M × R`, not shown to form a smooth vector field; now named in the header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's De Rham on manifolds (b1) |
| `theories/Differential/ManifoldCylinderOp.v` | differs, says so | the same | `κ θ = ∫₀¹ θ(∂ₜ, T insₜ X₁, …)` is Michor's `I₀¹(i_T θ) = ∫₀¹ insₜ* i_T θ dt`, and "looking at this locally on `M`" is the file's chart reading; on `M × R` for his `R × M`, now named |
| `theories/Differential/ManifoldDeRhamHomotopy.v` | differs, says so | the same, Lemma 11.4, p. 132, and its proof, p. 133 | Michor's `f* = g*` with `H` on `M × R` for his `h` on `R × M`, named; `mcylinder_exact` is his `(ins₁* − ins₀*)φ = d I₀¹ i_T φ` for closed `φ`; the manifolds, Hausdorff with one smooth atlas each and without boundary, now named in the header and ledger row. Back-fill (2026-11-11): remainder is map row section 24's De Rham on manifolds (b1) |
| `theories/Statistics/CharacteristicFunction.v` | matches | Avigad, Hölzl and Serafin, "A formally verified proof of the central limit theorem", arXiv 1405.7012v3, section 4.2, pp. 26–27, and section 4.4, p. 30, rendered 2026-11-07 (batch 22) | `char_fn_0`, `char_fn_bound` and `char_fn_add` are their `char_zero`, `cmod_char_le_1` and `char_distr_sum`, with the complex integral as two real ones, as ledger note 142 says; `char_fn_weak`, uncited, is their `levy_continuity1` (p. 30), now cited |
| `theories/Statistics/CharFnContinuity.v` | matches | the same, p. 26 | `continuous_char`, through the real and imaginary parts, as note 142 says |
| `theories/Statistics/CharFnNormal.v` | matches | the same, p. 28 | `φ(t) = e^{-t²/2}` for the standard normal |
| `theories/Probability/NormalTrig.v` | matches | the same | the statement of p. 28; their route through the moments and this one through Stein's identity both named |
| `theories/Statistics/CharFnPolynomial.v` | matches | the same, section 4.3, pp. 29–30 | a first step of a route to `Levy_uniqueness` that is the library's, as the header says |
| `theories/Statistics/CharFnCompact.v` | matches | the same | the second step of that route, named as the library's |
| `theories/Statistics/CharFnInterval.v` | matches | none | cites no work |
| `theories/Analysis/CosPi.v` | matches | none | cites no work |
| `theories/Statistics/LevyUniqueness.v` | differs, says so | the same, p. 30 | their `Levy_uniqueness` concludes `M1 = M2`; here the distribution functions agree; note 145 named it, and the header, which said "for the statement", now does; the remainder is map row (b4) |
| `theories/Statistics/HellySelection.v` | differs, says so | the same, section 4.4, p. 31 | `Helly_selection` without the right-continuity of each `f n`, named in the header and note 146; `G` bounded by `M`, as theirs; no remainder |
| `theories/Analysis/DiagonalSubsequence.v` | matches | the same | the diagonal argument p. 31 describes in words |
| `theories/Statistics/QuantileLaw.v` | matches | none | cites no work; "textbook statements" |
| `theories/Probability/UnitUniform.v` | matches | none | cites no work |
| `theories/Statistics/TruncationBound.v` | differs, says so | Mathlib, commit 56a00585, `Mathlib/MeasureTheory/Measure/IntegralCharFun.lean`, `measureReal_abs_gt_le_integral_charFun`, read 2026-11-07 | Mathlib's bound at `r = 2/u` is `(1/u) ‖∫_{-u}^{u} (1 - φ)‖`; here the Riemann integral of `1 - Re φ`, equal since `Im φ` is odd; now named in the header and ledger row; no remainder |
| `theories/Statistics/CharFnRiemann.v` | matches | the same, `integral_charFun_Icc` | the computation behind it, for the statement only, as the header says |
| `theories/Analysis/RiemannSum.v` | matches | none | cites no work |
| `theories/Statistics/CharFnTight.v` | overstated, reworded | Avigad, Hölzl and Serafin, "A formally verified proof of the central limit theorem", arXiv 1405.7012v3, section 4.4, pp. 30–31; Mathlib, commit 56a00585, `LevyConvergence.lean`, `isTightMeasureSet_of_tendsto_charFun` | said AHS "use this step"; pp. 30–31 define tightness and use it through Helly's theorem, and never state that convergent characteristic functions give tightness; the header, ledger row and map row (c3b) now say so, and name Mathlib's setting, whose remainder is map row (c3c) |
| `theories/Measure/RiemannBoundedConvergence.v` | source unread | none | cites Folland, *Real Analysis*, Theorems 2.24 and 2.28 a, with no edition or page; closed and not in the library; a backlog line of 2026-11-07 asks for it |
| `theories/Statistics/LevyContinuity.v` | matches | Avigad, Hölzl and Serafin, "A formally verified proof of the central limit theorem", arXiv 1405.7012v3, section 4.4, pp. 30–31; Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorem 1.37, printed p. 88, rendered 2026-11-07 | `levy_continuity` is their `levy_continuity` and Gentle's `⇐`, now with its page in map row (c4); `tight_subseq` their `tight_imp_convergent_subsubsequence` for the whole sequence, named in note 147; the row's Billingsley citation is from memory, and a backlog line asks for it |
| `theories/Analysis/SubsequenceLimit.v` | matches | Avigad, Hölzl and Serafin, "A formally verified proof of the central limit theorem", arXiv 1405.7012v3, section 4.4, p. 30 | the principle of steps 2 and 6 of their outline, in words there |
| `theories/Probability/SmoothRamp.v` | matches | none | cites no numbered result; "the textbook C¹ interpolant" (batch 23) |
| `theories/Probability/CentralLimitWeak.v` | matches | Avigad, Hölzl and Serafin, "A formally verified proof of the central limit theorem", arXiv 1405.7012v3, section 4.1, pp. 24–25, rendered 2026-11-07 | the Portmanteau theorem's items 1 and 3, cited for that statement only; smooth tests sufficing is the library's, as the header says |
| `theories/Probability/DeltaMethod.v` | differs, says so | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorem 1.46, printed p. 94, rendered 2026-11-07 | the header named the k-vectors, `bₙ → b` and `g` continuously differentiable at each `bₙ`; Gentle's alternative `aₙ → a > 0` is now named too, in the header, note 156 and map row (b); the remainder is map row (c) |
| `theories/Statistics/RaoBlackwell.v` | differs, says so | the same, Theorem 3.8, printed p. 264, rendered 2026-11-07 | squared-error loss for Gentle's convex loss, named; `G` any sub-σ-algebra sufficient for `T₀` alone, a weaker hypothesis, now said; the remainder is map row (b1b) |
| `theories/Statistics/DensityVersion.v` | matches | none | cites no work |
| `theories/Statistics/DominatedSufficiency.v` | differs, says so | the same, Theorem 3.1, printed p. 222, rendered 2026-11-07 | `G` for `σ(T)` and `h` integrable, named; Gentle's densities `g_P(T(x)) h(x)` with `g_P` Borel and any `h ≥ 0`, reached for `G = σ(T)` only through the Doob–Dynkin lemma, now named in the header and note 160, whose "the general converse … not done" now points to `DominatedFactor`; the remainder is map row (b4) |
| `theories/Statistics/HalmosSavage.v` | matches | Cassese, "The theorem of Halmos and Savage under finite additivity", arXiv 1401.7895v1, p. 1, rendered 2026-11-07 | the quoted Lemma 7, a dominated set of probability measures has an equivalent countable subset, here for finite measures; the 1949 paper unread, as the header says (Project Euclid refused the download) |
| `theories/Measure/MeasureSum.v` | matches | none | cites no work |
| `theories/Statistics/DominatedFactor.v` | differs, says so | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorem 3.1, printed p. 222, rendered 2026-11-07 | the converse with `G` for `σ(T)`, named; `f_θ` `G`-measurable for Gentle's `g_P ∘ T` and the nonempty family now named in the header and note 162; the remainder is map row (b4) |
| `theories/Measure/DerivableIntegral.v` | overstated, reworded | Mathlib, commit 56a00585, `Mathlib/Analysis/Calculus/ParametricIntegral.lean`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, read 2026-11-07 | the header, ledger row and map row said the statement is Mathlib's; here real values, every `f s` integrable, and the bound and derivability at every point, where Mathlib's are almost everywhere near `x₀` with measurability near it; now a special case, each difference named; the remainder is map row Fisher information (a2) |
| `theories/Statistics/NeymanPearson.v` | matches | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorem 7.1, printed p. 518, rendered 2026-11-07 (batch 24) | part (ii), for any measure `μ` where Gentle's is σ-finite, and for any `c ≥ 0` and `γ`; the proof, blank in the PDF, the file's own, as the header says |
| `theories/Statistics/NeymanPearsonSize.v` | matches | the same | a step towards part (i), cited as such |
| `theories/Statistics/NeymanPearsonLevel.v` | matches | the same | part (i): `c ≥ 0`, `γ ∈ [0, 1]` and level exactly `α ∈ ]0, 1[` |
| `theories/Probability/DensityHalfLine.v` | source unread | none | cites Folland, *Real Analysis*, Theorem 2.28, with no edition or page, for the statement on a bounded interval; closed; added to the backlog line of 2026-11-07 that asks for Folland |
| `theories/Statistics/GammaLaw.v` | matches | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Table A.3, printed p. 841, rendered 2026-11-07 | the shape–rate gamma density, "as in" the table's χ² case; claims nothing more |
| `theories/Statistics/ChiSquared.v` | differs, says so | the same | the table's density and mean, for natural `k` where its `ν` is any positive real; that, and the variance `2ν` not proved, now named in the header, ledger row and note 184 and map row (a1); the remainder is map row (a1b) |
| `theories/Probability/HalfLineCdf.v` | matches | none | cites no work |
| `theories/Statistics/ChiSquaredNormal.v` | matches | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Example 1.13, (1.126), printed p. 57, rendered 2026-11-07 | the density `y^{-1/2} e^{-y/2} / √(2π)` of `X²`, by differentiating the distribution function in place of Gentle's change of variables, as the header says |
| `theories/LinearAlgebra/SymmetricIdempotent.v` | matches | none | cites no work |
| `theories/Statistics/Cochran.v` | matches | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorems 5.10 and 5.11, printed pp. 430–432, rendered 2026-11-07 | all three directions of 5.11 for symmetric `Aᵢ`, and 5.10 as its case `M = I`; the proof without diagonalising named |
| `theories/Probability/NormalAffine.v` | matches | none | cites no work; "the textbook fact" |
| `theories/Statistics/NormalSum.v` | overstated, reworded | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Table 1.1, printed p. 59, rendered 2026-11-07 | cited the table "for the statement", "there by characteristic functions or convolution"; the table lists `k` independent normals with a normal sum, without proof, and the file proves two summands with equal distribution functions; header, ledger row and note 189, and map row (c) reworded; the remainder is map row (c2) |
| `theories/Statistics/CharFnAffine.v` | differs, says so | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), (1.132)–(1.133), printed p. 60, rendered 2026-11-07 (batch 25) | (1.133) in one dimension, named in the header; the ledger row said "Gentle's (1.133)" and now says the one-dimensional case; the case of `R^d` is map row (d1b) |
| `theories/Statistics/GaussianLinear.v` | overstated, reworded | the same, and Table 1.1, p. 59 | map row (d1) and the ledger row said the forms "are" `N(m, Σ aₖ²)`; `linear_form_normal` gives the distribution function, for `s > 0`; header, ledger row, note 191 and map row reworded; the law and `s = 0` are map row (d1b) |
| `theories/Statistics/ProductDensity.v` | matches | the same, Theorem 1.12, (1.31), printed p. 24, rendered | product densities and their box integrals, a step towards (1.31), cited as such |
| `theories/Statistics/JointDensity.v` | differs, says so | the same | the direction from independence, for `n` variables where Gentle has two, named; the ledger row now says so; the converse is map row (d2a2) |
| `theories/Statistics/GaussianVector.v` | matches | the same, section 2.9.1, printed p. 186, rendered | the density of `A Z + μ`, which MultivariateNormal puts in Gentle's form, as the header says |
| `theories/Statistics/MultivariateNormal.v` | differs, says so | the same | Gentle's density for `Σ = A Aᵀ`, named; that every `Σ ≻ 0` has that form, now pointed to in the header and note 195, is map row (d2b3) |
| `theories/Statistics/NoncentralChiSquared.v` | differs, says so | the same, Table A.3, printed p. 841, and Theorem 5.13, p. 432, rendered | the table gives `χ²_ν(λ)` by its density; the file defines it as the law of `\|Y\|²` for natural `r`; that, and the density and variance not proved, now named in the header, ledger row and note 196; the remainder is map row (d3a2) |
| `theories/LinearAlgebra/RankSum.v` | matches | the same, the remark after Theorem 5.12, printed p. 432, rendered | a step of the partial converse, its proof the file's own, as the header says |
| `theories/Statistics/CochranRank.v` | differs, says so | the same | the partial converse with `A = I`, named; the ledger row now says so; an idempotent `A` is map row (d3b2) |
| `theories/LinearAlgebra/RankConj.v` | matches | none | cites no work |
| `theories/Statistics/CochranBasis.v` | matches | the same, Theorem 5.13, printed p. 432 | a common eigenbasis for the hint's route, cited as such |
| `theories/Probability/IndependentLaw.v` | matches | none | cites no work |
| `theories/Statistics/GaussianOrthogonal.v` | matches | the same | a step of the hint's route to Theorem 5.13, cited as such |
| `theories/Probability/IndependentGenerated.v` | differs, says so | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), Lemma 2.1.5 and Theorem 2.1.7, printed pp. 45–46, rendered 2026-11-07 | Theorem 2.1.7 for a sequence of π-systems; each holding `⊤` is assumed where Durrett's proof adds it by Lemma 2.1.5, which the header called "added as there"; now named in the header and note 201; map row (d3d2b) |
| `theories/Probability/FibreSelection.v` | matches | none | cites no work |
| `theories/Probability/IndependentGroup.v` | differs, says so | the same, Theorems 2.1.9 and 2.1.10, printed p. 47, rendered | 2.1.9 only for blocks of one independent sequence of real variables, and 2.1.10's `fᵢ` as functions of masked vectors in `R^n`; now named in the header, the ledger row and note 203; any independent σ-algebras is map row (d3d2b) |
| `theories/Statistics/CochranIndependent.v` | differs, says so | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorem 5.13, printed p. 432, rendered 2026-11-07 | the independence half of the forward direction, cited as a step, for `Y = μ + Z` where Gentle's `Y` is any `N_d(μ, I_d)` vector; that now named in the header, ledger row and note 204; map row (d3e4) |
| `theories/Probability/IndependentReindex.v` | matches | none | cites no work |
| `theories/Statistics/CochranLaw.v` | differs, says so | the same | the laws, cited as a step, for `Y = μ + Z`; now named in the header, ledger row and note 206; map row (d3e4) |
| `theories/Statistics/NoncentralMean.v` | matches | the same, Table A.3, printed p. 841 | the mean `r + λ` for the file's `χ²_r(λ)`, natural `r`, the difference recorded on NoncentralChiSquared |
| `theories/Statistics/CochranConverse.v` | differs, says so | the same, Theorem 5.13 | the converse without independence or symmetry, for `Y = μ + Z`; that now named in the header, ledger row and note 208; map row (d3e4) |
| `theories/Measure/IntegralDilate.v` | differs, says so | Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020; author's PDF dated 12 June 2026), Exercise 3A.15, printed p. 86, rendered 2026-11-07 (batch 26) | 3A.15(b) for real measurable `g` and for `[0, ∞]`-valued `g`, where Axler's `f` is `[-∞, ∞]`-valued with an integral, named; no row, as the library has no integral of `[-∞, ∞]`-valued functions |
| `theories/Probability/QuotientDensity.v` | differs, says so | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), (1.130), printed p. 60, rendered 2026-11-07 | (1.130) for `f_Y` vanishing on `(-∞, 0]`, stated; that Gentle's `Y` may take either sign now named in the header; map row (d4a2) |
| `theories/Statistics/FDensity.v` | differs, says so | the same, Example 1.15 and (1.131), p. 60, and Table A.3, p. 841, rendered | the F density for natural degrees of freedom where the table's are positive reals, and the mean and variance unproved; now named in the header and ledger row; map row (d4d). The table's `Γ(ν₁ + ν₂)` misprint was already named |
| `theories/Probability/QuotientMap.v` | matches | the same, (1.130) | (1.130) through a map `g`, following QuotientDensity, cited as such |
| `theories/Statistics/TDensity.v` | differs, says so | the same, Table A.3, p. 841 | the t density for natural `ν` where the table's is a positive real, and the mean and variance unproved; now named in the header and ledger row; map row (d4d) |
| `theories/Statistics/CramerUpper.v` | differs, says so | Poisat, *Introduction to Large Deviations* (lecture notes, Paris-Dauphine, dated December 19, 2025), Theorem 1.1 and its proof, pp. 3–4, rendered 2026-11-07 | the upper bound, for `E X ≤ a`, with `I(a)` a real least upper bound where Poisat's lies in `[0, ∞]`; now named in the header, ledger row and note 221; the header had cited the notes "as the hint records them"; map row Large deviations (b3) |
| `theories/Statistics/CramerTilt.v` | matches | the same | a step of the lower bound, cited as such; the hint-only citation now says the notes were read |
| `theories/Statistics/CramerLower.v` | matches | the same | the lower bound at one tilt, with Chebyshev on a window for the notes' central limit theorem, as the header says |
| `theories/Statistics/TiltedMean.v` | matches | the same, (1.6) | the tilted law's mean, cited as a step |
| `theories/Statistics/CramerRate.v` | differs, says so | the same | the lower bound at the rate for `a` strictly below the top of the support and `I(a)` real, where Poisat assumes only `a > E X`; the header's "this is Cramér's theorem" now says "for such `a`", and the difference is named in the header, ledger row and note 223; map row Large deviations (b3) |
| `theories/Probability/UnitIntervalCuts.v` | matches | none | cites no work |
| `theories/Probability/DensityUnitInterval.v` | matches | none | cites no work |
| `theories/Statistics/BetaLaw.v` | matches | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), (4.25), printed p. 338, rendered 2026-11-07 | the beta density, with `1/B(a, b)` for Gentle's Gamma quotient, as the header says |
| `theories/Statistics/Posterior.v` | matches | the same, section 4.2, p. 337, rendered | the definitions, with densities against a measure where Gentle has conditional densities, as the header says |
| `theories/Statistics/BetaBinomial.v` | matches | the same, Example 4.2, (4.24)–(4.28), and Table 4.1, pp. 337–338 | (4.26)–(4.28) with the observation as the pair `(x, n - x)`, as the header says |
| `theories/Statistics/GammaPoisson.v` | matches | the same, Table 4.1, p. 338 | the Poisson row, in rate where Gentle's `gamma(α, β)` has scale `β`: `β/(nβ + 1)` is `1/(b + n)` |
| `theories/Statistics/LikelihoodRatio.v` | matches | none | cites no work |
| `theories/Statistics/PosteriorFinite.v` | overstated, reworded | none | cites Doob's consistency, unnumbered; map row Bayesian inference (b) left out the identifiability hypothesis of `posterior_consistent`, now added; the header now says positive densities are more than Doob's theorem needs (map row (c)) |
| `theories/Statistics/Affinity.v` | matches | Wellner, Statistics 581 handout "Revision of Section 4.4: Consistency of Maximum Likelihood Estimates" (2001-11-30), Theorem 3, p. 5, rendered 2026-11-07 (batch 27) | the strict Gibbs inequality that Theorem 3's proof cites without proof, by the file's own affinity route, as the header says |
| `theories/Statistics/WaldLocal.v` | differs, says so | the same, proof of Theorem 2 and Lemma 1, pp. 2–4, and Theorem 3, p. 5, rendered | the local step for positive densities, where Wellner's may vanish, and (d) as measurable suprema of `llr` at every radius `1/(n+1)`; the second was named, the first now is, in the header and note 167; map row (a3) |
| `theories/Statistics/WaldSample.v` | differs, says so | the same, Theorem 3, p. 5 | pairwise independent observations, more general than i.i.d., with laws equal on every subset, more than identical laws; the header now says the second is more than Wellner's |
| `theories/Statistics/WaldConsistency.v` | overstated, reworded | the same, Theorems 2–3, pp. 2–5, rendered | the header said Theorem 3's (a)–(e) are the hypotheses and map row (a2) said "under Wald's conditions"; the file adds positive densities, WaldLocal's (d) and WaldSample's laws, now named in the header, note 169 and row (a2); map row (a3) |
| `theories/Probability/LindebergIid.v` | matches | Ross, *Fundamentals of Stein's method*, arXiv 1109.1880v1, (3.34), p. 30, rendered | Lindeberg's condition (3.34) for `Xᵢ,ₙ = f i / √n`, with the i.i.d. argument the header says is unsourced |
| `theories/Probability/LindebergLevy.v` | matches | none | cites no work |
| `theories/Statistics/ScoreNormal.v` | matches | Balakrishnan, CMU 36-705 Lecture 19 (Fall 2019), proof of Theorem 19.1, pp. 19-3–19-4, rendered | the numerator's central limit theorem in the proof, in standardised form; the header and note 172 had said the notes were not re-read, and now cite the pages |
| `theories/Probability/SlutskyLaw.v` | matches | none | cites no work |
| `theories/Analysis/TaylorLocal.v` | matches | none | cites no work |
| `theories/Measure/MeasurableInverse.v` | matches | none | cites no work |
| `theories/Probability/ProbabilityAlgebra.v` | matches | none | cites no work |
| `theories/Statistics/MLELocal.v` | matches | none | cites no work |
| `theories/Statistics/MLENormal.v` | differs, says so | Balakrishnan, CMU 36-705 Lecture 19 (Fall 2019), Theorem 19.1 and its proof, pp. 19-3–19-4, rendered | Theorem 19.1 with the estimator's consistency, its root property, `E ℓ'' = - I` and the bound on `ℓ'''` as hypotheses, in standardised form; the header and note 176 named only `E ℓ'' = - I` and measurability, and now name the rest; map row (b2b3) |
| `theories/Probability/DistributionQuantile.v` | matches | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), proof of Theorem 1.71, printed pp. 136–137, rendered 2026-11-07 | `φ(u)` and `F(φ(u)-) ≤ u ≤ F(φ(u))` for `0 < u < 1`, where Gentle's `u` reaches `1`, as GlivenkoCantelli says |
| `theories/Statistics/EmpiricalCDF.v` | matches | the same, p. 136 | the strong law at each `x` for `Fₙ(x)` and `Fₙ(x-)`, the proof's first step |
| `theories/Statistics/GlivenkoCantelli.v` | matches | the same, Theorem 1.71 and its proof, pp. 136–138 | the theorem for pairwise independent identically distributed variables, more general than iid, with levels stopping below `1` where `φ(1)` may be undefined, as the header says |
| `theories/Probability/DensityIntegrable.v` | source unread | none | cites Folland, *Real Analysis*, Theorem 2.28, with no edition or page, for the statement on a bounded interval; closed; added to the backlog line of 2026-11-07 that asks for Folland (batch 28) |
| `theories/Probability/Ramp.v` | matches | none | cites no work |
| `theories/Statistics/Sufficiency.v` | overstated, reworded | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Definition 3.3 and Theorem 3.1, printed p. 222, and Definition 2.2, (2.7), p. 170, rendered 2026-11-07 | Theorem 3.1 on a finite outcome type, as the header says; map row (a) said "finite and discrete models", now "finite models", countable ones being (b4)'s |
| `theories/Statistics/FisherInformation.v` | differs, says so | the same, (1.83), p. 43, and Theorem 3.7, (3.39), p. 234, rendered | (3.39) for one parameter, with positive densities and dominating bounds for the regularity conditions and differentiation under the integral, and as a product so `I(θ) = 0` is allowed, as the header says; map row (b2) |
| `theories/Statistics/NeymanPearsonUnique.v` | differs, says so | the same, Theorem 7.1 (iii), p. 518, rendered | (iii) off the tie set `{p₁ = c p₀}`, where the printed (iii) claims `δ̃ = δ` a.e. everywhere, which fails on the tie set; the header says so |
| `theories/Complex/CLimit.v` | overstated, reworded | Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), authors' PDF, Propositions 2.1.6 and 2.1.11, pp. 24–25, rendered, 2026-11-07 | said "the statements are theirs"; 2.1.11 is, but of 2.1.6 the file has (a) for `c = 1` and opposites. Header, ledger and map row (a) now say so; the rest is row (a2) |
| `theories/Complex/CLimitAlgebra.v` | overstated, reworded | the same, Proposition 2.1.6, p. 24, rendered | said "the statements are theirs"; (b) is, (c) only for reciprocals. Header and ledger now say so |
| `theories/Complex/CDerivative.v` | matches | the same, Definition 2.2.1 and Proposition 2.2.5 (a), (b), (e), (f), pp. 26–27, rendered | on maps defined on all of `C`; the derivative at a point depends only on a ball, `C_derivable_pt_lim_ball` |
| `theories/Complex/CDerivativeRational.v` | overstated, reworded | the same, Proposition 2.2.5 (c), (d), p. 27, rendered | (d) holds for every nonzero integer `n`; the file has positive `n`. Header and ledger now say so; the rest is row (a2) |
| `theories/Complex/CauchyRiemann.v` | differs, says so | the same, Theorem 2.3.1, p. 29, rendered | the header names the square for the disc and `ExcludedMiddle` for (b) |
| `theories/Complex/CSeriesAlgebra.v` | matches | none | cites no work |
| `theories/Complex/CPowerRemainder.v` | matches | the same, Theorem 8.1.2, p. 121, rendered | cites the theorem whose proof the bound serves; the bound is the file's own |
| `theories/Complex/CPowerDerivative.v` | overstated, reworded | the same, Theorem 8.1.2, p. 121, rendered | named the radius difference but not that the derived series' sum is a hypothesis, nor that its radius is only bounded below. Header, ledger and map row (b) now do; the rest is row (b2) |
| `theories/Complex/CIntegral.v` | differs, says so | the same, (4.1), p. 60, and Proposition 4.1.8 (a), (d), p. 63, rendered | the header names (d) on an interval, along a path in `CPathPrimitive` |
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
| `theories/LinearAlgebra/Orthonormal.v` | differs, says so | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 8.57, p. 241, rendered, 2026-11-07 | Bessel's inequality for the partial sums of a sequence, over an ordered field, where Axler sums over any orthonormal family, as the header says; the rest is row (a1b) |
| `theories/Fourier/TrigIntegrals.v` | matches | the same, 11.1 and the paragraph after it, p. 340, rendered | the computations Axler leaves to the product formulas, cited as such |
| `theories/Fourier/CircleMeasure.v` | differs, says so | the same, 11.1, p. 340, rendered | the header names `[-π, π)` for Axler's `(-π, π]` |
| `theories/Fourier/TrigFunctions.v` | matches | the same, 11.1, p. 340, rendered | Axler's family `e_k`, enumerated |
| `theories/Fourier/TrigSystem.v` | matches | the same, 11.1 and the paragraph after it, p. 340, rendered | the family orthonormal, which Axler leaves to the product formulas |
| `theories/Fourier/RiemannLebesgue.v` | differs, says so | the same, 8.57, p. 241, and 11.10 and its proof, p. 344, rendered; Lebl, *Basic Analysis II*, version 6.3, Theorem 11.8.9, p. 199, rendered | the real system's coefficients where Axler's 11.10 is on the unit circle, as the header says, and truncations for his 3.44; Lebl's 11.8.9 is for Riemann integrable functions, as it says; the complex form is row (b4) |
| `theories/Fourier/FejerKernel.v` | matches | C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021), complete notes from OCW, Proposition 173, p. 83, rendered | the kernels and their closed forms, with a different proof, as the header says |
| `theories/Fourier/KernelProperties.v` | matches | the same, Proposition 173, (1) and (2), p. 83, rendered | non-negative, even and of period `2π`, and continuous |
| `theories/Fourier/FejerIntegral.v` | differs, says so | the same, Proposition 173, (3) and (4), p. 83, and its proof, p. 85, rendered | the header names the integral over a period where the notes write it over `R`; the tail bound matches |
| `theories/Fourier/Periodic.v` | differs, says so | the same, the proof of Theorem 174, p. 85, rendered | the first steps of the proof, cited as such |
| `theories/Fourier/KernelProduct.v` | differs, says so | the same, Proposition 173, p. 83, rendered | a step toward the means, cited as such |
| `theories/Fourier/PartialSums.v` | differs, says so | the same, Proposition 173, p. 83, rendered | the header names the Fejér mean as a convolution for a continuous `f`, where the notes take any `f` in `L²`; the rest is row (b4) |
| `theories/Fourier/MeanPolynomial.v` | matches | none | cites no work |
| `theories/Fourier/Fejer.v` | matches | the notes, Theorem 174 and its proof, p. 85, rendered | the theorem for a continuous `f` of period `2π`, uniformly on any interval, as the header says |
| `theories/Fourier/PeriodicExtend.v` | matches | the notes, p. 85, rendered | the extension the notes assert, for a `g` with zero ends; no numbered result |
| `theories/Fourier/CircleDense.v` | matches | the notes, p. 85, rendered | the density the notes use; no numbered result |
| `theories/Fourier/Parseval.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 11.8.13, p. 204; Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 11.30, p. 355; the notes, Theorem 177 and its proof, p. 87; all rendered | named Lebl's complex Riemann integrable functions but not that Axler's 11.30 is for the complex system `zⁿ` in `L² (∂D)`; header and ledger now say so; the rest is row (b4) |
| `theories/Fourier/DirichletQuotient.v` | differs, says so | Lebl, *Basic Analysis II*, version 6.3, the proof of Theorem 11.8.10, p. 202, rendered | the argument of the proof, with its two changes, as the header says |
| `theories/Fourier/Pointwise.v` | overstated, reworded | the same, Theorem 11.8.10 and Corollary 11.8.11, p. 202, rendered | named Lebl's Riemann integrable `f` but not that it is complex; Corollary 11.8.11's piecewise smooth `f` was unnamed. Header, docstring and ledger now say so; the complex case is row (c3) |
| `theories/Measure/RealSign.v` | matches | none | cites no work |
| `theories/Fourier/CircleWindow.v` | matches | none | cites no work |
| `theories/Fourier/CircleReflect.v` | differs, says so | Lebl, *Basic Analysis II*, version 6.3, the proof of Theorem 11.8.10, p. 202, rendered | the substitution of the proof, done there for Riemann integrals, as the header says |
| `theories/Fourier/SquareWave.v` | matches | none | cites no work |
| `theories/Fourier/QuotientBound.v` | matches | none | cites no work |
| `theories/Measure/ComplexIntegral.v` | matches | none | cites no work |
| `theories/Measure/MeasurableSqrt.v` | matches | none | cites no work |
| `theories/Measure/L1Subsequence.v` | differs, says so | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 7.23 and its proof, p. 205, rendered, 2026-11-07 | 7.23 at `p = 1`, as the header says; the rest is row (a1b) |
| `theories/Fourier/Transform.v` | matches | the same, 11.47, 11.49 and 11.55, pp. 363–364 and 367, rendered | the definition, the bound and the three formulas as Axler's |
| `theories/Fourier/TransformDecay.v` | matches | the same, 11.49 and its proof, p. 364, rendered | uniform continuity and the limit `0` as Axler's; the proof is not his, as the header says |
| `theories/Measure/ComplexFubini.v` | matches | none | cites no work |
| `theories/Fourier/Multiplication.v` | matches | Axler, 11.59, p. 367, rendered | Axler's statement |
| `theories/Fourier/TransformDerivative.v` | differs, says so | the same, 11.50, p. 365, rendered | the derivative by real and imaginary parts, and its continuity in `Fourier/TransformDecay`, as the header says; the ledger row now says so too |
| `theories/Fourier/Gaussian.v` | matches | the same, 11.51, p. 365, rendered | `e^{−πx²}` its own transform; the proof is not his, as the header says |
| `theories/Measure/MeasurableTrig.v` | matches | none | cites no work |
| `theories/Fourier/GaussKernel.v` | differs, says so | Axler, 11.76 and its proof, p. 374, rendered; Mathlib's `Analysis.Fourier.Inversion` | the identity in place of Axler's 11.77, with the Gaussian for his Poisson kernel, as the header says |
| `theories/Fourier/GaussApprox.v` | matches | the same, 11.74, p. 373, rendered; Mathlib's `Analysis.Fourier.Inversion`, `tendsto_integral_gaussian_smul'` | the shape of Mathlib's, at a continuity point; 11.74 is named as another form |
| `theories/Fourier/Inversion.v` | matches | the same, 11.76, p. 374, rendered; Mathlib's `Analysis.Fourier.Inversion`, `Integrable.fourierInv_fourier_eq` | Mathlib's statement at a continuity point; Axler's almost-everywhere form is named as `Fourier/InversionAE`'s |
| `theories/Fourier/GaussL1.v` | differs, says so | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 11.74 and its proof, p. 373, rendered | the argument of 11.74 at `p = 1`, the Gaussian for the Poisson kernel, as the header says; the rest is row (a4c) |
| `theories/Fourier/InversionAE.v` | matches | the same, 11.76 and 11.80, pp. 374–375, rendered | both statements as Axler's; the Gaussian in his proof's place, as the header says |
| `theories/Fourier/TranslatePairing.v` | differs, says so | the same, 11.74, p. 373, and the proof of 11.82, pp. 375–376, rendered | a step, the role of 11.74 at `p = 2`, as the header says |
| `theories/Fourier/GaussPlane.v` | matches | none | cites no work |
| `theories/Fourier/GaussL2.v` | differs, says so | Axler, 11.74, p. 373, and the proof of 11.82, pp. 375–376, rendered | a step, with the Gaussian and the pairing in place of the norm of the smoothing, as the header says |
| `theories/Fourier/PlancherelDamped.v` | matches | none | cites no work |
| `theories/Fourier/PlancherelLimit.v` | matches | none | cites no work |
| `theories/Fourier/Plancherel.v` | matches | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 11.82 and its proof, pp. 375–376, rendered | Axler's statement, with `f ∈ L²` as its two real parts; the proof is not his, as the header says |
| `theories/Topology/IsometricExtension.v` | differs, says so | the same, Exercise 14 of section 6C, p. 171, text, and p. 376, rendered | an isometry of metric spaces where Axler's exercise extends a bounded linear map, as the header says; the rest is row (b3) |
| `theories/Measure/L2Complex.v` | matches | none | cites no numbered result |
| `theories/Measure/L2Truncate.v` | matches | Axler, after 11.86, p. 376, rendered | the truncations and the density Axler states there |
| `theories/Fourier/PlancherelL2.v` | differs, says so | the same, 11.86, p. 376, rendered | the isometry and the agreement with `f̂`, not linearity, as the header says; the rest is row (b3) |
| `theories/Functional/Normed.v` | matches | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 6.33, 6.36 and 6.37, pp. 163–165, rendered, 2026-11-07 | the definitions and the metric as Axler's, over any ring with an absolute value where his are over `R` or `C`, as the header says |
| `theories/Functional/NormedInstances.v` | matches | the same, 6.33 and 6.37, pp. 163 and 165, rendered | instances of the definitions: `R`, the real inner product spaces and `C` |
| `theories/Functional/BoundedLinear.v` | differs, says so | the same, 6.42, 6.43 and 6.48, pp. 167 and 169, rendered | 6.48 over `R` and `C`, the converse under `IsAbsSurjective`, as the header said; boundedness is a bound `c`, where 6.43 asks a finite unit-ball supremum. The header, a docstring, the ledger and map row (a2) now name both |
| `theories/Functional/OperatorNorm.v` | differs, says so | the same, 6.43, p. 167, rendered; Mathlib's `opNorm` at `56a0058` | the supremum of ratios, Axler's unit-ball supremum under `IsAbsSurjective`, as the header says; `op_norm_lub`'s docstring and the ledger row now name the hypothesis |
| `theories/Functional/BoundedLinearSpace.v` | matches | the same, 6.46, p. 168, rendered | Axler's statement, over a commutative ring with an absolute value |
| `theories/Functional/BoundedLinearComplete.v` | matches | the same, 6.47 and its proof, pp. 168–169, rendered | Axler's statement and route; the bound on the limit differs, as the header says |
| `theories/SyntheticHomotopy/LoopsFunctor.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Pointed/Loops`, 2026-11-07 | cited `is1functor_iterated_loops` whole; its action on homotopies is here for one level only. Header and ledger now say so; the rest is row (a1b) |
| `theories/SyntheticHomotopy/Pi1.v` | overstated, reworded | the same, `Homotopy/HomotopyGroup` | cited `is1functor_pi1` whole; the identity and composite laws only. Header and ledger now say so |
| `theories/SyntheticHomotopy/HomotopyGroup.v` | overstated, reworded | the same | the same for `is1functor_pi`; header and ledger now say so |
| `theories/SyntheticHomotopy/HomotopyLES.v` | differs, says so | the same, section `PiLES` | the connecting map named in the header; ledger note 265 and map row (a2) still named the kernel's exactness lemmas, and now name Quince's |
| `theories/SyntheticHomotopy/HomotopyLESGroups.v` | matches | the same | original; map row (a2) listed it as re-proved and now says original |
| `theories/SyntheticHomotopy/ClassifyingSpace.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Core` | the header gave upstream's `bloop_pp` reversed; upstream's is `bloop (x * y) = bloop x @ bloop y`. Header and ledger note 266 now give it and name the reversal here |
| `theories/SyntheticHomotopy/ClassifyingSpaceLoops.v` | matches | the same, section `EncodeDecode` | upstream's statements |
| `theories/SyntheticHomotopy/ClassifyingSpaceFunctor.v` | differs, says so | the same | the laws as pointed homotopies, as the header says |
| `theories/SyntheticHomotopy/ClassifyingSpaceHom.v` | matches | the same | upstream's statements; ledger note 270 sent the adjunction to (b3), now (b4) |
| `theories/SyntheticHomotopy/ClassifyingSpaceRec2.v` | differs, says so | the same, and `ClassifyingSpace/Maps` | the orientation, as the header says |
| `theories/SyntheticHomotopy/ClassifyingSpaceMaps.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Maps` | listed `issurj_pointed_fun_conn`, which is inlined and not stated, and `isemb_…`, stated as injectivity. Header and ledger now say so |
| `theories/SyntheticHomotopy/ClassifyingSpaceMapsPi1.v` | differs, says so | the same | the carrier and route, as the header says |
| `theories/SyntheticHomotopy/Bouquet.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/Bouquet` | pointwise naturality and freeness as an isomorphism, as the header says |
| `theories/SyntheticHomotopy/ClassifyingSpaceHSpace.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/ClassifyingSpace/Core`, section `HSpace_bg` | said upstream's right unit law is definitional; upstream's comment says it is not, only `bg_mul b bbase ≡ fmap B grp_homo_id`. Header and ledger note 314 now say so |
| `theories/SyntheticHomotopy/EMSpace.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/EMSpace` | lines 1–110 for 1–113 (`iscohhspace_em` ends at 113); header, ledger (98 lines) and map row (d2) corrected |
| `theories/SyntheticHomotopy/EMSpaceFunctor.v` | wrong result or page | the same | lines 111–155 and 224–233 for 115–157 and 227–235; header, ledger (50) and map row (d2) corrected |
| `theories/SyntheticHomotopy/EMSpaceUnique.v` | wrong result or page | the same | lines 324–350 for 329–353; header, ledger (25) and map row (d2) corrected |
| `theories/SyntheticHomotopy/EMSpaceNatural.v` | wrong result or page | the same | lines 156–222 for 159–225; header, ledger (63) and map row (d2b) corrected |
| `theories/SyntheticHomotopy/EMSpaceMaps.v` | wrong result or page | the same | lines 270–323 and 351–380 for 273–327 and 355–380; header, ledger (79) and map row (d2b) corrected. `EMSpaceDeloop`'s 246–269, outside this batch, is now 248–271 (100) |
| `theories/SyntheticHomotopy/Hopf.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Hopf`; the HoTT Book, first edition, Definition 8.5.6 and Lemma 8.5.7, pp. 282–283, rendered; arXiv 2301.02636v1, Proposition 2.15, p. 7, rendered; Licata and Finster, LICS 2014, authors' PDF, p. 6, rendered | cited Proposition 2.19 of Buchholtz, Christensen, Rijke and Scoccola, as upstream does; it is Proposition 2.15 of Buchholtz, Christensen, Taxerås Flaten and Rijke. The header now names the Book's connected `A`, Licata and Finster's lemma exactly, and the pages; map row (d3a) said 181 of 198 lines (160 of 181 non-blank) and the ledger 123 lines (102) |
| `theories/SyntheticHomotopy/HopfCounit.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Hopf`, lines 138–198 | upstream's statements; ledger note 313 now says `ptr_fmap` |
| `theories/SyntheticHomotopy/EckmannHilton.v` | wrong result or page | agda-unimath at `75518656`, `eckmann-hilton-argument`, `loop-spaces`, `double-loop-spaces` | the kernel's `eckmann_hilton` has the shape of upstream's `inv-eckmann-hilton-Ω²`, not `eckmann-hilton-Ω²`, and the braid labels were reversed. Header, a docstring and the ledger now pair them right |
| `theories/SyntheticHomotopy/PushoutDescent.v` | overstated, reworded | agda-unimath at `75518656`, `descent-pushouts`, `equivalences-descent-data-pushouts`, `flattening-lemma-pushouts` | flattening an equivalence of types, where upstream's says the cocone of total spaces is a pushout. Header and ledger now say so; the rest is row (a2) |
| `theories/SyntheticHomotopy/PushoutSections.v` | overstated, reworded | agda-unimath at `75518656`, `dependent-universal-property-pushouts`, `sections-descent-data-pushouts` | the sections theorem for the family of the descent data only, the inverse map. Header and ledger now say so; the rest is row (a2) |
| `theories/SyntheticHomotopy/CoeqDescent.v` | overstated, reworded | agda-unimath at `75518656`, `flattening-lemma-coequalizers` | as `PushoutDescent`, for the cofork; header and ledger now say so |
| `theories/SyntheticHomotopy/Acyclic.v` | matches | agda-unimath at `75518656`, `acyclic-types` | the retract difference named in the header |
| `theories/SyntheticHomotopy/Codiagonal.v` | matches | agda-unimath at `75518656`, `codiagonals-of-maps` | upstream's statement |
| `theories/SyntheticHomotopy/Epimorphism.v` | matches | agda-unimath at `75518656`, `epimorphisms` | upstream's statements, over `Type` for every universe level |
| `theories/SyntheticHomotopy/AcyclicMap.v` | matches | agda-unimath at `75518656`, `acyclic-maps`, lines 1–195 | upstream's statements |
| `theories/SyntheticHomotopy/Diagram.v` | wrong result or page | Coq-HoTT at `fd312335`, `Diagrams/Diagram`, 2026-11-07 | said upstream writes `edge G i j`; upstream writes `G i j` (lines 17, 32, 48). Header corrected |
| `theories/SyntheticHomotopy/DiagramEquiv.v` | matches | the same | upstream lines 140–213 |
| `theories/SyntheticHomotopy/DDiagram.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/Cocone.v` | matches | the same | lines 1–90 |
| `theories/SyntheticHomotopy/CoconeFunctor.v` | matches | the same | lines 93–258 |
| `theories/SyntheticHomotopy/DiagramShapes.v` | matches | the same | `Span`, `ParallelPair`, `Sequence`; the graphs are Quince's, as the ledger says |
| `theories/SyntheticHomotopy/EquivGroupoid.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/RelEquiv.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/Functorish.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/Retract.v` | matches | Coq-HoTT at `fd312335`, `EquivGroupoids`, `Equiv/Relational`, `Functorish`, `Idempotents` | upstream's statements |
| `theories/SyntheticHomotopy/PreIdempotent.v` | matches | Coq-HoTT at `fd312335`, `Idempotents`, lines 134–249 | upstream's statements; ledger note 278 said `Truncations/Constant` was still imported, and now names Quince's `ConditionallyConstant` and the kernel's `Basics/Decidable` |
| `theories/SyntheticHomotopy/QuasiIdempotent.v` | source unread | Coq-HoTT at `fd312335`, `Idempotents`, lines 251–349; Lurie, *Higher Algebra*, author's version of September 18, 2017, section 7.3.5 | upstream's statements; the cited Lemma 7.3.5.14 of *Higher Algebra* is not in the 2017 version (7.3.5 ends at 7.3.5.13) and the lemma meant was not found; header and the backlog line of 2026-10-23 say so |
| `theories/SyntheticHomotopy/SplitIdempotent.v` | matches | Coq-HoTT at `fd312335`, `Idempotents`, lines 351–514 | upstream's statements |
| `theories/SyntheticHomotopy/SplitRetract.v` | matches | the same, lines 516–666 | upstream's statements |
| `theories/SyntheticHomotopy/CoherentIdempotent.v` | matches | Coq-HoTT at `fd312335`, `Idempotents`, lines 668–845; Lurie, *Higher Topos Theory*, author's version of April 9, 2017, Corollaries 4.4.5.7 and 4.4.5.14, pp. 305 and 307, rendered | upstream's statements and citation; the header now gives the version and page, and names the idempotent split (`splitting_retractof_isqidem f`) where it said "the first" |
| `theories/SyntheticHomotopy/Colimit.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 1–200 |
| `theories/SyntheticHomotopy/ColimitConcreteFunctor.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 201–280 |
| `theories/SyntheticHomotopy/ColimitFunctor.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 282–425 |
| `theories/SyntheticHomotopy/ColimitCoequalizer.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | upstream's statements |
| `theories/SyntheticHomotopy/ColimitPushout.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 1–151 |
| `theories/SyntheticHomotopy/ColimitPushoutEquiv.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | lines 152–234 |
| `theories/SyntheticHomotopy/ColimitSigma.v` | matches | Coq-HoTT at `fd312335`, `Colimits/` | `Colimit_Sigma`, `Colimit_Prod` |
| `theories/SyntheticHomotopy/ColimitFlatteningFamily.v` | wrong result or page | Coq-HoTT at `fd312335`, `Colimits/Colimit_Flattening`; the HoTT Book, first edition, section 6.12, p. 213 | lines 1–83 for 1–79: lines 81 and 83 are ported in `ColimitFlattening`. Header and ledger corrected; the HoTT Book's 6.12 is the flattening lemma |
| `theories/SyntheticHomotopy/ColimitFlattening.v` | wrong result or page | the same | lines 84–233 for 81–233; header and ledger corrected |
| `theories/SyntheticHomotopy/ColimitPushoutFlattening.v` | matches | Coq-HoTT at `fd312335`, `Colimits/Colimit_Pushout_Flattening` | upstream's `PO_flattening` |
| `theories/SyntheticHomotopy/TypeFamKanExt.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/InjectiveTypes/TypeFamKanExt`, lines 1–141; Escardó, arXiv 1903.01211v4, section 4 | upstream's statements, upstream's section 4 of Escardó; the header sent the units and counits, which are here, to `TypeFamKanExtUniv`, and now does not |
| `theories/SyntheticHomotopy/TypeFamKanExtUniv.v` | matches | the same | lines 143–239 |
| `theories/SyntheticHomotopy/TypeFamKanExtEmbed.v` | matches | the same | lines 241–326 |
| `theories/SyntheticHomotopy/InjectiveTypes.v` | matches | the same | `InjectiveTypes`, lines 1–133 |
| `theories/SyntheticHomotopy/AlgebraicFlabby.v` | matches | the same | lines 134–296; ledger note 284 named upstream modules as imported, and now names Quince's |
| `theories/SyntheticHomotopy/InjectiveMerely.v` | matches | the same | lines 297–437 |
| `theories/SyntheticHomotopy/JoinCore.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Join/Core` | lines 1–172 for 1–173 (`Join_rec_beta_zigzag` ends at 173); header and ledger (147) corrected |
| `theories/SyntheticHomotopy/JoinRecData.v` | wrong result or page | the same | lines 173–296 for 175–294; header and ledger (96) corrected |
| `theories/SyntheticHomotopy/JoinRecGpd.v` | wrong result or page | the same | lines 297–450 for 296–448 (450 is the next part's heading); header, ledger and map row Join core (a) corrected |
| `theories/SyntheticHomotopy/TriJoinInd.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Join/TriJoin` | upstream's statements; map row Joins (a) gave the module's 889 total lines, now its 789 non-blank |
| `theories/SyntheticHomotopy/TriJoinRec.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinRecPath.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinPrism.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinRecGpd.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinRecNat.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinFunctor.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/TriJoinFunctorJoin.v` | matches | the same | upstream's statements |
| `theories/SyntheticHomotopy/Smash.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Smash` | lines 1–221 for 1–218 (220 heads the next part); header and ledger (184) corrected |
| `theories/SyntheticHomotopy/SmashFunctor.v` | overstated, reworded | the same, lines 220–372 | said "functoriality and symmetry"; the symmetry is `SmashSym`. Header reworded; range and ledger (143) corrected |
| `theories/SyntheticHomotopy/SmashSym.v` | matches | the same, lines 373–439 | upstream's statements |
| `theories/SyntheticHomotopy/Wedge.v` | wrong result or page | Coq-HoTT at `fd312335`, `Homotopy/Wedge` | lines 1–204 for 1–201; header and ledger (173) corrected; ledger note 301 named `Homotopy/Suspension` as imported, now Quince's |
| `theories/SyntheticHomotopy/FamilyWedge.v` | wrong result or page | the same | lines 205–274 for 203–275 (`fwedge_incl` ends at 275); header and ledger (67) corrected |
| `theories/SyntheticHomotopy/WedgePinch.v` | wrong result or page | the same | lines 275–389 for 277–387; header and ledger (104) corrected |
| `theories/SyntheticHomotopy/WedgeConnected.v` | overstated, reworded | the same, lines 389–454 | the header said a section on the axes extends to the product; `extension_wedge_incl`, as upstream, takes the section `f` on the product and its agreement on the axes. Header reworded; range and ledger (63) corrected |
| `theories/SyntheticHomotopy/HSpace.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Core`, lines 1–116 | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceHomotopy.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Core`, lines 117–193; Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv 2301.02636v1, Lemma 2.6, p. 5, rendered: an H-space satisfies its (3) | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceCoherent.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Coherent` | upstream's statements |
| `theories/SyntheticHomotopy/HSpacePointwise.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Pointwise` | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceS1.v` | matches | Coq-HoTT at `fd312335`, `HSpaceS1` | upstream's statements |
| `theories/SyntheticHomotopy/PointedSection.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pSect` | upstream's statements |
| `theories/SyntheticHomotopy/EvaluationFibration.v` | matches | Coq-HoTT at `fd312335`, `HSpace/EvaluationFibration` | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceModuli.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Moduli`, lines 1–137; arXiv 2301.02636v1, Definition 2.1 and Theorem 2.27, p. 9, rendered: its H-spaces are coherent, and the smash–hom step is not stated here, as the header says | upstream's statements |
| `theories/SyntheticHomotopy/HSpaceUpgrade.v` | matches | Coq-HoTT at `fd312335`, `HSpace/Moduli`, lines 138–226 | upstream's statements |
| `theories/SyntheticHomotopy/FunextVarieties.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/Core`, `FunextVarieties` | upstream's statements |
| `theories/SyntheticHomotopy/ImpredicativeTruncation.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/ImpredicativeTruncation` | upstream's statements |
| `theories/SyntheticHomotopy/UnivalenceVarieties.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/UnivalenceVarieties` | upstream's statements |
| `theories/SyntheticHomotopy/UnivalenceImpliesFunext.v` | differs, says so | Coq-HoTT at `fd312335`, `Metatheory/UnivalenceImpliesFunext` | univalence an explicit argument, as ledger note 287 said; the header now says so too |
| `theories/SyntheticHomotopy/FunextFromInterval.v` | matches | Coq-HoTT at `fd312335`, `Metatheory/IntervalImpliesFunext`, `TruncImpliesFunext` | upstream's statements; a comma made `Trunc (-1) Bool` read as the suspension of the unit type, now "or" |
| `theories/Numbers/Pos.v` | wrong result or page | Coq-HoTT at `fd312335`, `Spaces/Pos/Core`, 2026-11-07 | the header said lines 1–120, cutting `decpaths_pos` (ends at 121) and leaving out `ishset_pos` (124), both ported; the ledger's 1–125 was right. Header corrected |
| `theories/Numbers/PosOps.v` | differs, says so | the same | `pos_pow`, as header, docstring and ledger say |
| `theories/Numbers/PosNumerals.v` | matches | the same | upstream lines 299–427 |
| `theories/Numbers/PosLaws.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Pos/Spec` | upstream's statements |
| `theories/Numbers/PosMult.v` | differs, says so | the same | the renaming the header names |
| `theories/Numbers/BinInt.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/BinInt/Core` | constructors renamed, as the header says |
| `theories/Numbers/BinIntOps.v` | differs, says so | the same | constructors and `ibnint_` renamed, as the header says |
| `theories/Numbers/BinIntLaws.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/BinInt/Spec`, lines 1–162 | claimed negation an involution, which is `BinIntOps`' `binint_negation_negation`; this file proves it injective. Header reworded |
| `theories/Numbers/BinIntPosSub.v` | matches | the same, lines 163–275 | upstream's statements |
| `theories/Numbers/BinIntAssoc.v` | matches | the same, lines 276–458 | upstream's statements |
| `theories/Numbers/BinIntRing.v` | matches | none | original, as the header says; cites no numbered result |
| `theories/Combinatorics/CantorSpace.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Cantor` | upstream's statements |
| `theories/Numbers/SurrealNegation.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/No/Negation`; the HoTT Book, first edition, section 11.6, p. 409, text | `Goal` as an Example, as the header says |
| `theories/Numbers/SurrealPlusInner.v` | matches | Coq-HoTT at `fd312335`, `Spaces/No/Addition`, lines 1–152; the HoTT Book, section 11.6, text | upstream's statements; the header said upstream's `Addition` follows section 11.6, which `No/Core` says of itself; reworded |
| `theories/Numbers/SurrealAddition.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/No/Addition` | renaming and the split section, as the header says |
| `theories/Numbers/SurrealAdditionLaws.v` | differs, says so | the same | the renaming and moved notation, as the header says |
| `theories/SyntheticHomotopy/Nullification.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Nullification` | upstream's statements |
| `theories/SyntheticHomotopy/NotNotModality.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Notnot`; the HoTT Book, first edition, Exercise 7.12, text | the exercise's modality |
| `theories/SyntheticHomotopy/SeparatedTypes.v` | matches | Coq-HoTT at `fd312335`, `Modalities/Separated`, lines 1–149; Christensen, Opie, Rijke and Scoccola, arXiv 1807.04155v4, Lemma 2.15 and Remark 2.16, pp. 8–9, p. 9 rendered | each docstring's part of Remark 2.16; (2)'s subtypes are the embeddings |
| `theories/SyntheticHomotopy/SeparatedReflection.v` | matches | the same, lines 150–213; Lemmas 2.17, 2.19, 2.21 and Propositions 2.18, 2.22, pp. 9–10 | the numbers as the paper's; Lemma 2.19 not ported, as the header says. Upstream's "using Lemma 2.18" (line 231, not ported) means Proposition 2.18 |
| `theories/Hierarchy/UniverseLevel.v` | matches | Coq-HoTT at `fd312335`, `Universes/UniverseLevel` | upstream's statements |
| `theories/Hierarchy/Smallness.v` | wrong result or page | Coq-HoTT at `fd312335`, `Universes/Smallness`; Christensen, arXiv 2109.06670v3, Lemma 2.3, p. 4, and Remark 2.9, p. 5, text | the header said every `(n+1)`-truncated type is `n`-locally small; `islocallysmall_trunc`'s index `trunc_index_to_nat n` is `n+2`, as upstream and Lemma 2.3 say. Header corrected |
| `theories/Hierarchy/DProp.v` | matches | Coq-HoTT at `fd312335`, `Universes/DProp`, lines 1–143 | upstream's statements |
| `theories/Hierarchy/DPropOps.v` | matches | the same, lines 144–318 | upstream's statements |
| `theories/Hierarchy/ConditionallyConstant.v` | matches | Coq-HoTT at `fd312335`, `Truncations/Constant`, lines 1–138; Kraus, Escardó, Coquand and Altenkirch, arXiv 1610.03346v2, Lemma 4.1, p. 12, Corollary 4.4 and Theorem 4.5, p. 14, text | the numbers and pages as cited |
| `theories/Hierarchy/MerelyRecHSet.v` | matches | Coq-HoTT at `fd312335`, `Truncations/Constant`, lines 139–end | upstream's statements |
| `theories/SyntheticHomotopy/Spectrum.v` | matches | Coq-HoTT at `fd312335`, `Spectra/Spectrum` | upstream's statements; ledger note 309 said `pTrunc` was still imported, and now names Quince's |
| `theories/Hierarchy/PointedFiber.v` | differs, says so | Coq-HoTT at `fd312335`, `Pointed/pFiber`, lines 1–19, 59–121 | `<~>*` for `$<~>`, as header and ledger say |
| `theories/Hierarchy/PointedModality.v` | matches | Coq-HoTT at `fd312335`, `Pointed/pModality` | upstream's statements |
| `theories/SyntheticHomotopy/PointedFiberLoops.v` | differs, says so | Coq-HoTT at `fd312335`, `Pointed/pFiber`, lines 20–58, 122–end | the `fmap` renamings; the ledger row placed `pequiv_ploops_fun` in LoopsFunctor and now here |
| `theories/Hierarchy/Suspension.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/Suspension`, lines 1–191 | upstream's statements |
| `theories/SyntheticHomotopy/SuspensionFunctor.v` | wrong result or page | the same, lines 192–270, 540–588 | lines 192–271 for 192–270 (271 opens the universal property, (b2)'s), and 272–539 for 271–539; the count 110 for 106, the WildCat instances being five lines, not two. Header, ledger and note 320 corrected |
| `theories/SyntheticHomotopy/SuspensionNeg.v` | matches | the same, lines 589–end | upstream's statements |
| `theories/SyntheticHomotopy/SuccessorStructure.v` | matches | Coq-HoTT at `fd312335`, `Homotopy/SuccessorStructure`, lines 1–110 | upstream's statements |
| `theories/SyntheticHomotopy/SuccessorWild.v` | differs, says so | the same, lines 111–end | upstream's WildCat instances as Quince's `Hom`, `CatId`, `CatComp`; the header now names each |
| `theories/SyntheticHomotopy/IdentityModality.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Modalities/Identity` | sent purely exact sequences to `ExactSequence`; they are `FiberSequence`'s, and the connected-map remark is stated nowhere. Header reworded |
| `theories/SyntheticHomotopy/ExactComplex.v` | differs, says so | Coq-HoTT at `fd312335`, `Homotopy/ExactSequence`, lines 1–134 | the `fmap` renamings, as the header says |
| `theories/SyntheticHomotopy/ExactSequence.v` | matches | the same, lines 135–320 | upstream's statements |
| `theories/SyntheticHomotopy/FiberSequence.v` | wrong result or page | the same, lines 321–443 | named `ExactComplex` for `ploops_fun_htpy` and `ploops_fun_compose_htpy`, which are `LoopsFunctor`'s. Header corrected |
| `theories/SyntheticHomotopy/ConnectingMap.v` | wrong result or page | the same, lines 444–617 | lines 444–613 cut `pfiber2_loops_pfib2` (594–617); the kernel lemmas of `square_pequiv_inverse` were swapped (`moveR_pequiv_Vf`, `moveL_pequiv_fV`). Header and ledger (161) corrected |
| `theories/SyntheticHomotopy/LongExactSequence.v` | wrong result or page | the same, lines 619–689 | header 615–689, ledger 614–689; both corrected to 619–689 (61) |
| `theories/Numbers/NatArithmetic.v` | differs, says so | Coq-HoTT at `fd312335`, `Spaces/Nat/Arithmetic`, lines 1–172, 224–252 | four lemmas covered by the kernel, as the map row says |
| `theories/Numbers/NatClimb.v` | matches | the same, lines 173–223, 253–287 | upstream's statements |
| `theories/Numbers/NatPaths.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Paths` | upstream's statements |
| `theories/Combinatorics/Factorial.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Factorial` | upstream's statements; ledger note 328 named the kernel's `Spaces/Nat/Division`, now Quince's `NatDivision` |
| `theories/Combinatorics/BinomialCoefficient.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Binomial` | upstream's statements |
| `theories/Combinatorics/NatDivides.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Division`, lines 10–165 | upstream's statements |
| `theories/Combinatorics/NatDivMod.v` | matches | the same, lines 166–342 | upstream's statements |
| `theories/Combinatorics/NatDivModLaws.v` | matches | the same, lines 343–505 | upstream's statements; ledger note 329 now says two cuts are at declarations, not section breaks |
| `theories/Combinatorics/NatDivModCancel.v` | matches | the same, lines 506–677 | upstream's statements |
| `theories/Combinatorics/NatGcd.v` | matches | the same, lines 678–856 | upstream's statements |
| `theories/Combinatorics/NatBezoutLcm.v` | matches | the same, lines 857–1043 | upstream's statements |
| `theories/Combinatorics/NatPrime.v` | matches | the same, lines 1044–1205 | upstream's statements |
| `theories/Combinatorics/NatComposite.v` | matches | the same, lines 1206–1341 | upstream's statements; the header said "above 1" where `prime_factorization` takes any positive number; reworded |
| `theories/Combinatorics/NatDivision.v` | matches | none | a facade |
| `theories/Hierarchy/Fin.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/Finite/Fin`, lines 1–126 | said `fin_to_nat` maps onto the numbers below `n`; its bound and bijection are `FinNat`'s. Header reworded |
| `theories/Hierarchy/FinTranspose.v` | matches | the same, lines 127–243 | upstream's statements |
| `theories/Hierarchy/FinEquiv.v` | matches | the same, lines 244–368 | upstream's statements |
| `theories/Hierarchy/FinSegments.v` | matches | the same, lines 369–439 | upstream's statements; two docstrings copied from upstream named `fsucc` for `fin_nat` and "hProps" for decidable types; corrected |
| `theories/Hierarchy/FinNat.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/FinNat` | upstream's statements |
| `theories/Hierarchy/FinInduction.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/FinInduction` | upstream's statements |
| `theories/Hierarchy/FinSeq.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Finite/FinSeq` | upstream's statements; a docstring copied from upstream put `fscons`' element at the end, where it is at the front; corrected |
| `theories/Hierarchy/List.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Core` | upstream's statements |
| `theories/Hierarchy/ListPaths.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Paths` | upstream's statements |
| `theories/Hierarchy/ListLength.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Theory`, lines 1–241 | upstream's statements |
| `theories/Hierarchy/ListReverse.v` | matches | Coq-HoTT at `fd312335`, the same, lines 242–328 | upstream's statements |
| `theories/Hierarchy/ListNth.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/List/Theory`, lines 329–557 | claimed `head` and `tail`, which have no lemmas here; header reworded |
| `theories/Hierarchy/ListRemove.v` | overstated, reworded | the same, lines 558–826 | claimed the interaction with `nth`, absent here; header reworded |
| `theories/Hierarchy/ListSeq.v` | matches | the same, lines 827–1022 | upstream's statements |
| `theories/Hierarchy/ListForall.v` | overstated, reworded | the same, lines 1023–1294 | claimed `for_all` on concatenations, absent here; header reworded |
| `theories/Hierarchy/NatSeq.v` | matches | Coq-HoTT at `fd312335`, `Spaces/NatSeq/Core` | upstream's statements; "equivalent" now "logically equivalent", as upstream's iff |
| `theories/Analysis/TrigSeries.v` | matches | none | cites no numbered result; the series, `cos_0`, `sin_0` as the header says |
| `theories/Analysis/TrigDerivative.v` | matches | none | cites no numbered result; the derivatives under `ExcludedMiddle`, continuity without, as the header says |
| `theories/Analysis/TrigIdentities.v` | matches | none | cites no numbered result; `sin2_cos2`, parity and the addition formulas, as map row (a) says |
| `theories/Analysis/TrigBounds.v` | matches | none | cites no numbered result; the bounds by `1` and 1-Lipschitz |
| `theories/Analysis/CosineSum.v` | matches | none | cites no numbered result; closure under sums and products |
| `theories/Analysis/Reciprocal.v` | matches | none | cites Stdlib `Ranalysis1` for names only |
| `theories/Analysis/CosZero.v` | matches | none | cites no numbered result; the first zero of `cos` in `(0, 2)` |
| `theories/Analysis/Tan.v` | matches | none | cites no numbered result; `π / 2` the least positive zero, as map row (b) says |
| `theories/Analysis/Arctan.v` | matches | none | cites no numbered result; `arctan` as the integral of `1 / (1 + x²)` |
| `theories/Analysis/LnBounds.v` | matches | none | cites no numbered result; ledger note 60's p. 4 is StirlingSequence's |
| `theories/Analysis/StirlingSequence.v` | differs, says so | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), p. 4, rendered 2026-11-07 | p. 4 states `n! ∼ nⁿ e⁻ⁿ √(2πn)`; the header names the step proved, that the limit exists, with its value in `Stirling`. Map row (e1) and ledger note 60 now say so too |
| `theories/Analysis/GammaNat.v` | overstated, reworded | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), appendix B.3, p. 744, (10), (11) and the remark after them, rendered 2026-11-07 | said "the statements are (10) and (11)"; it proves the remark `Γ (n + 1) = n!`, (11) only at `s = n + 1`. Header and ledger note 52 reworded |
| `theories/Analysis/ImproperShift.v` | matches | none | cites no numbered result |
| `theories/Analysis/GammaReal.v` | overstated, reworded | the same, (10), rendered 2026-11-07; Artin, *The Gamma Function* (transl. Butler, 1964), (2.1), pp. 11–12 | their `s` is complex with positive real part, here real; nothing said so. Header, ledger note 54 and map row (b1) now do; Artin's real statement is the file's |
| `theories/Analysis/GammaRecurrence.v` | overstated, reworded | the same, (11), rendered 2026-11-07; Artin, *The Gamma Function* (transl. Butler, 1964), (2.2), p. 12 | complex `s` there, real `s > 0` here, unnamed; header, ledger note 55 and map row (b2) now name it |
| `theories/Analysis/GammaHalf.v` | matches | Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), (12), p. 744, rendered 2026-11-07 | `Γ (1/2) = √π` by `t = x²`, as stated |
| `theories/Analysis/GammaConvex.v` | matches | Artin, *The Gamma Function* (transl. Butler, 1964), pp. 7, 10, 13, rendered 2026-11-07 | log-convexity of `Γ` (p. 13) by Theorem 1.9 (p. 10); Artin's "log convex" includes positivity (p. 7). Map row (c1) said "from memory"; it now cites the pages |
| `theories/Analysis/LogConvexUnique.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), Theorem 2.1 and its proof, pp. 14–15, rendered 2026-11-07; Gubner (2021), section 2, text | the upper bound is Artin's; the lower uses the chord on `[N + x, N + x + 1]`, not his at `n - 1`, and Gauss's formula (2.7) is not proved. Named in the header and ledger note 58 by this sweep |
| `theories/Analysis/BohrMollerup.v` | overstated, reworded | Artin, *The Gamma Function* (transl. Butler, 1964), Theorem 2.1, p. 14, preface p. vi, rendered 2026-11-07; Gubner (2021), sections 1.2 and 2, text | Artin's `f` is `Γ` on its whole domain, negative non-integers included; here on `(0, ∞)` only, Gubner's form. Header, ledger note 59 and map row (c2) now say so; (c2)'s "from memory" removed |
| `theories/Analysis/BetaReal.v` | differs, says so | Artin, *The Gamma Function* (transl. Butler, 1964), (2.12), p. 18, rendered 2026-11-07 | Artin splits at `1/2` and sketches existence; the header names the two heads. Map row (d1) now cites pp. 18–19 |
| `theories/Analysis/BetaRecurrence.v` | wrong result or page | Artin, *The Gamma Function* (transl. Butler, 1964), pp. 18–19, rendered 2026-11-07 | cited p. 18 for both; `B (1, y) = 1 / y` is on p. 19. Header and ledger note 75 corrected |
| `theories/Analysis/ImproperPower.v` | matches | none | cites no numbered result |
| `theories/Analysis/BetaGamma.v` | matches | Artin, *The Gamma Function* (transl. Butler, 1964), (2.13), pp. 18–19, rendered 2026-11-07; Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), Note B.10, p. 747, rendered 2026-11-07 | Artin's formula and proof; the header now says Flajolet and Sedgewick take complex `p, q` |
| `theories/Measure/MeasureAgree.v` | matches | none | cites no numbered result |
| `theories/Probability/Freezing.v` | matches | van Handel, APC 550 notes (version of 2016-12-21), section 3.2, Theorem 3.11 and its proof, p. 52, rendered 2026-11-07 | van Handel uses the step without stating it; the header, ledger note 56 and map row (b2a1) now say where |
| `theories/Probability/Ramp.v` | overstated, reworded | none | claimed the bounds on the expectation, which are `WeakDistribution`'s; header reworded |
| `theories/Probability/WeakConvergence.v` | overstated, reworded | Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, pp. 24–26, rendered 2026-11-07 | the definition is the Portmanteau theorem's condition 3, p. 25; ledger note 41 and map row (a) credited the section "for the statements", but the continuous mapping theorem and pointwise convergence are not there. Both reworded |
| `theories/Probability/WeakDistribution.v` | differs, says so | the same, pp. 25–26 | condition 3 giving condition 1, one direction; the header now says so and cites the sketch on p. 26 |
| `theories/Probability/SteinRow.v` | overstated, reworded | Ross, arXiv 1109.1880v1, Lemmas 3.3 and 3.4 and the remark after Theorem 3.2, pp. 10–11, rendered 2026-11-07 | Ross expands at `W` with fourth moments; here at `Wᵢ` with third, the variant he only mentions, and `D` dominates at every real `w`. Header and ledger note 52 now say so |
| `theories/Probability/SteinTransfer.v` | overstated, reworded | Ross, arXiv 1109.1880v1, Theorem 3.1, p. 10, rendered 2026-11-07 | his reduction is for the Wasserstein distance over his class of `f`; here one bounded `h` with bounded derivative and the Stein solution's bounds. Header and ledger note 53 now say so |
| `theories/Probability/TailSplit.v` | matches | none | cites no numbered result |
| `theories/Probability/LindebergBound.v` | matches | Ross, arXiv 1109.1880v1, (3.34), p. 30, rendered 2026-11-07 | `L (ε)` is the sum in (3.34); the header and ledger note 47 now say the bound is not Ross's |
| `theories/Probability/Lindeberg.v` | overstated, reworded | Ross, arXiv 1109.1880v1, (3.34), p. 30, Theorems 3.22 and 3.23, p. 31, 2026-11-07 | ledger note 48 cited (3.34) "for the statement"; Ross concludes in law, here for smooth `h` only, rows whole sequences. Header, ledger note 48 and map row (b) now say so |
| `theories/Categories/FullyFaithful.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory.Core.Functors`, lines 323, 603–680, 744, 895–905 | upstream's statements, the differences named; the ledger's count was 2000, `wc -l` gives 1399 |
| `theories/Categories/Equivalence.v` | differs, says so | UniMath at `5ed6c6b7`, `Equivalences.Core`, lines 41, 80, 523, `Equivalences.FullyFaithful`, lines 46–115 | upstream has only the mere form of essential surjectivity; the split form is an addition, now named |
| `theories/Categories/EquivalenceFromFF.v` | overstated, reworded | UniMath at `5ed6c6b7`, `Equivalences.Core`, lines 563–832 | cited `isaprop_split_essentially_surjective`, not stated here; only the pointwise lemma is. Header reworded; new absent row (a2) |
| `theories/Categories/Monoidal.v` | differs, says so | UniMath at `5ed6c6b7`, `Monoidal.Categories`, sections 1 and 7, `WhiskeredBifunctors`, lines 51–112 | the record over the skew-monoidal data named; the header now names the section 7 lemmas the map row cites |
| `theories/Categories/CartesianMonoidal.v` | wrong result or page | UniMath at `5ed6c6b7`, `Monoidal.Examples.CartesianMonoidal`, lines 395, 406, 493; `SetCartesianMonoidal` | `SET_cartesian_monoidal` is `CartesianMonoidal`'s section 4, not `SetCartesianMonoidal`, whose `SET_cart_monoidal` is not ported. Header, ledger row (count 635) and map row corrected |
| `theories/Categories/MonoidalFunctor.v` | matches | UniMath at `5ed6c6b7`, `Monoidal.Functors`, lines 94–280, 584–606, 988, 1105, 1226 | upstream's laws, records for sigma types |
| `theories/Categories/MonoidalNat.v` | matches | UniMath at `5ed6c6b7`, `Monoidal.Functors`, lines 1279–1335 | upstream's statements |
| `theories/Categories/MonoidalCoherence.v` | wrong result or page | UniMath at `5ed6c6b7`, `Monoidal.Categories`, lines 727, 769, 989–995, 1099–1163, 1258 | the inverse triangle and pentagon are section 1's, not sections 3, 4 and 6; header, ledger and map row corrected. The credit to Kelly is unread (backlog 2026-11-07) |
| `theories/Categories/ZeroObject.v` | matches | UniMath at `5ed6c6b7`, `Limits.Zero` | upstream's statements; the opposite and the example are additions |
| `theories/Categories/MonicEpi.v` | differs, says so | UniMath at `5ed6c6b7`, `Monics`, `Epis`, `Categories.HSET.MonoEpiIso`, lines 35–36 | upstream's injectivity is an equivalence of types, here an iff; now named, and the map row names the module |
| `theories/Categories/Kernel.v` | wrong result or page | UniMath at `5ed6c6b7`, `Limits.Kernels`, lines 107, 124, 141, 200 | cited `KernelInComp`, not proved here; the lemmas are `KernelEndo_is_identity`, `are_inverses_from_Kernel_to_Kernel`, `KernelOfIdentity`. Header and ledger note 49 corrected; new absent row (a2) |
| `theories/Categories/Cokernel.v` | wrong result or page | UniMath at `5ed6c6b7`, `Limits.Cokernels`, lines 113, 129, 146, 191 | the dual: `CokernelOutComp` cited, not proved; corrected |
| `theories/Categories/Preadditive.v` | matches | UniMath at `5ed6c6b7`, `PrecategoriesWithAbgrops`, `PreAdditive` | upstream's statements |
| `theories/Categories/PreadditiveKernel.v` | wrong result or page | UniMath at `5ed6c6b7`, `PreAdditive`, lines 311–331, `Additive`, lines 470–503 | `PreAdditive`'s section has only `to_inv_isMonic`, `to_inv_isEpi`; the vanishing test is `Additive`'s `to_isMonic`, `to_isEpi`, one direction. Header, ledger row (count 1716) and map row corrected |
| `theories/Categories/DirectSum.v` | matches | UniMath at `5ed6c6b7`, `Limits.BinDirectSums` | upstream's statements |
| `theories/Categories/Additive.v` | differs, says so | UniMath at `5ed6c6b7`, `Additive`, `Limits.BinDirectSums` | a chosen structure where upstream's is mere existence, as the header says; the map row now names `BinDirectSums` |
| `theories/Categories/Abelian.v` | differs, says so | UniMath at `5ed6c6b7`, `Abelian`, lines 63–98, 1040–1355 | over Quince's additive base, as the header says; the image factorisation (1040–1355) is not ported, as map row (d) says |
| `theories/Categories/AbelianKernel.v` | differs, says so | UniMath at `5ed6c6b7`, `Abelian`, lines 834–1030 | upstream's statements, the proof route named |
| `theories/Categories/AbelianPullback.v` | differs, says so | UniMath at `5ed6c6b7`, `AbelianPushoutPullback`, line 227, `PseudoElements`, line 388, `Abelian`, line 806 | as the header says; the ledger's count omitted `PseudoElements` (995, not 373) |
| `theories/Categories/Exact.v` | differs, says so | UniMath at `5ed6c6b7`, `ShortExactSequences`, lines 94, 216, 235, `PseudoElements`, line 415 | `isExactisMonic`, `isExactisEpi` give one direction, the iffs here are additions, now named; ledger note 53 and count (1678) corrected |
| `theories/Categories/ShortExact.v` | wrong result or page | UniMath at `5ed6c6b7`, `ShortExactSequences`, lines 274, 436, 909 | cited `ShortExact_from_isShortExact`, which does not exist; it is `make_ShortShortExact_isKernel`, the monic and epi cases. Corrected |
| `theories/Categories/AbelianEpiStable.v` | wrong result or page | Coq-HoTT at `fd312335`, `WildCat.EpiStable`, line 93 | cited `WildCat.AbEpiStable`, which does not exist; `IsAbEpiStable` is in `WildCat.EpiStable`. Corrected |
| `theories/Categories/FourLemma.v` | overstated, reworded | UniMath at `5ed6c6b7`, `FiveLemma`, lines 387, 442; Coq-HoTT at `fd312335`, `WildCat.HomologicalAlgebra`, lines 39, 82 | said "exact at the inner objects" and named UniMath's five-object lemmas with four isomorphisms as its statements; the file takes four-object rows, three exact pairs and the epis and monics its proof uses, as Coq-HoTT's `weak_four_mono`, `weak_four_epi`. Header and ledger reworded |
| `theories/Categories/FiveLemma.v` | differs, says so | UniMath at `5ed6c6b7`, `FiveLemma`, lines 456, 625 | `f1` epi and `f5` monic where upstream asks isomorphisms, a weaker hypothesis now named |
| `theories/Categories/WildEquivGpd.v` | overstated, reworded | Coq-HoTT at `fd312335`, `WildCat.EquivGpd`, lines 1–252 | said both notions hold fibrewise on Σ-types; only essential surjectivity is an iff, equivalences only fibrewise to total, as upstream. Reworded |
| `theories/Categories/WildZeroGpd.v` | matches | Coq-HoTT at `fd312335`, `WildCat.ZeroGroupoid`, lines 1–141 | upstream's statements |
| `theories/Categories/WildZeroGpdLimits.v` | matches | Coq-HoTT at `fd312335`, the same, lines 143–333 | upstream's statements |
| `theories/Categories/WildMonoidal.v` | matches | Coq-HoTT at `fd312335`, `WildCat.Monoidal`, lines 1–250 | upstream's statements |
| `theories/Categories/WildBraiding.v` | matches | Coq-HoTT at `fd312335`, the same, lines 252–450 | upstream's statements; ledger note 147 now names the cancellations |
| `theories/Categories/WildSymmetricMonoidal.v` | matches | Coq-HoTT at `fd312335`, the same, lines 452–533 | upstream's statements; ledger note 148 said the `_op'` converses wait, they are in `WildMonoidalOp` |
| `theories/Categories/WildMonoidalCoherence.v` | matches | Coq-HoTT at `fd312335`, the same, lines 535–692 | upstream's statements; the credit to Mac Lane and Kelly is upstream's comment (line 537), unread, now said (backlog 2026-11-07) |
| `theories/Categories/WildTwist.v` | matches | Coq-HoTT at `fd312335`, `WildCat.MonoidalTwistConstruction`, lines 1–265 | upstream's statements |
| `theories/Categories/WildTwistMonoidal.v` | matches | Coq-HoTT at `fd312335`, the same, lines 267–438 | upstream's statements |
| `theories/Categories/WildTwistHexagon.v` | overstated, reworded | Coq-HoTT at `fd312335`, the same, lines 440–523 | the statement reverses the first three of four factors, not "moving the first past the next two"; reworded |
| `theories/Categories/WildPType.v` | wrong result or page | Coq-HoTT at `fd312335`, `Pointed/Core`, lines 535–625, 705–718 | cited 535–622, ending inside `is1gpd_pforall`, and 706–719; count 91 non-blank, not 87. Header and ledger corrected; `WildPTypeTwoOne`'s 627–705 is 627–703 (76), corrected with map row (h2) |
| `theories/Categories/WildPTypeEquiv.v` | wrong result or page | Coq-HoTT at `fd312335`, `Pointed/Core`, lines 720–768, 989–1033 | cited 720–767, before its `Defined.`, and 989–1034; count 90, not 89. Corrected; map row (h)'s 176 is 181 |
| `theories/Categories/AdjunctionPath.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Categories.Adjoint.Paths`, lines 1–80 | listed `path_adjunction'`, not stated here; header now names the renamed lemmas |
| `theories/Categories/AdjunctionCompose.v` | matches | Coq-HoTT at `fd312335`, `Categories.Adjoint.Composition.Core`, `Dual` | upstream's statements |
| `theories/Categories/AdjunctionComposeLaws.v` | differs, says so | Coq-HoTT at `fd312335`, `Composition.IdentityLaws`, `AssociativityLaw`, `LawsTactic` | upstream's `left_identity` is `adjunction_compose_id_right` here and the reverse, and associativity is reversed; now named |
| `theories/Categories/AdjunctionHom.v` | wrong result or page | Coq-HoTT at `fd312335`, `Categories.Adjoint.Hom`, lines 58–78, `HomCoercions`, line 154 | ledger note 219 equated `equiv_adjunction_hom` with `equiv_hom_set_adjunction`, which is the bijection for one `c` and `d` from a unit; the equivalence of forms is added. Header and note corrected; new absent row Adjunctions (b3) |
| `theories/Algebra/AlgebraPrecategory.v` | differs, says so | Coq-HoTT at `fd312335`, `AbGroups.AbelianGroup` lines 66–74, `Groups.Group` 396–437; HoTT Book, first edition, current online build, 9.8, Theorem 9.8.2, p. 329, 2026-11-07 | one step of `equiv_path_abgroup`, the precategory univalent by Theorem 9.8.2 over `hset_precategory`, as stated; ledger count 333 → 1644 (two modules); note 235 said Coq-HoTT proves `equiv_path_abgroup` by hand, it derives it from `equiv_path_group'` |
| `theories/Algebra/AbGroupPath.v` | differs, says so | Coq-HoTT at `fd312335`, the same, 2026-11-07 | `equiv_path_abgroup` as upstream; `equiv_path_group'` only in its abelian case, which the header says; ledger count 333 → 1644; new absent row Groups (d) |
| `theories/Algebra/AbSES.v` | wrong result or page | Coq-HoTT at `fd312335`, `AbSES.Core` lines 22–76, 148–184, 2026-11-07 | ledger range ended at `iscomplex_abses` (line 56) but the file ports `ispointed_abses` (61); corrected. Statements match, the differences named |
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
| `theories/LinearAlgebra/Dimension.v` | differs, says so | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, 2.22 p. 35, 2.34–2.35 p. 44, 3.26 p. 65; Treil, *Linear Algebra Done Wrong* (2017-09-04), ch. 2, Props. 3.1–3.4, pp. 48–49, 2026-11-07 | 2.22 and 2.34 for subspaces of `Fⁿ`, which the header's first sentence said; the citation, ledger and map row now say so; new absent row Dimension and rank–nullity (c) |
| `theories/LinearAlgebra/Dual.v` | overstated, reworded | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, 3.108–3.118 pp. 105–107 (p. 105 rendered), 3.132 p. 113, 2026-11-07 | the range 3.110–3.118 took in 3.111, not proved, and the dual map's linearity; 3.132 for the standard basis only; header, docstrings, ledger and map row reworded; new absent row Dual spaces (c) |
| `theories/LinearAlgebra/DoubleDual.v` | overstated, reworded | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, exercise 3F.32, p. 118, rendered, 2026-11-07 | proves part (c) only, for `V = Rⁿ`, as a bijection; (a) and (b) not proved; reworded; new absent row Dual spaces (c) |
| `theories/LinearAlgebra/TraceBounds.v` | matches | no text cited, 2026-11-07 | the header, ledger and map row say no text |
| `theories/LinearAlgebra/Rayleigh.v` | overstated, reworded | Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, 10.96–10.99, p. 326; Treil (2017-09-04), ch. 7, Thm. 4.3, p. 211, rendered, 2026-11-07 | "the shape follows 10.96 and 10.99": neither is proved, only 10.96's almost-kernel argument is used; the case `k = 1` of Treil 4.3, real symmetric for Hermitian; reworded; new absent row the spectral theorem (c) |
| `theories/LinearAlgebra/SVD.v` | overstated, reworded | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, 7.65 p. 271, 7.70 p. 273, 7.80 p. 277, rendered, 2026-11-07 | `svd_matrix`, cited as 7.80, held for every matrix (`G = A`, `s = 1`, `E = I`): it did not state `G`'s columns orthonormal; the statement now has them orthonormal where `s` is positive, from `is_svd`; 7.70 matches with the differences named; new absent row the singular value decomposition (c) |
| `theories/Measure/SimpleDense.v` | overstated, reworded | Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, 3.44 p. 96 and Exercise 7A.17 p. 200, rendered, 2026-11-07 | 7A.17 allows complex `f` (chapter 7 works over `F`) and `p = ∞`; only `p = ∞` was named; header, docstring, ledger note 76 and map row now say real `f`; new absent row Density in `Lᵖ` (e) |
| `theories/Measure/IntervalApprox.v` | differs, says so | the same, proof of 3.47, pp. 97–98, rendered | one step of the proof, for Borel `A`, the cover replacing Axler's open superset, all named |
| `theories/Measure/StepFunction.v` | differs, says so | the same, Definition 3.46, p. 97, rendered | open intervals only, named |
| `theories/Measure/LpIndicatorBound.v` | matches | no text cited, 2026-11-07 | says original, no numbered result |
| `theories/Measure/SimpleStep.v` | differs, says so | the same, proof of 3.47, pp. 97–98, rendered | one step of the proof, a pointwise bound where Axler bounds the `L¹` norm, named |
| `theories/Measure/StepDense.v` | differs, says so | the same, 3.47 p. 97 and Exercise 7A.18 p. 201, rendered | open intervals and the `2ᵖ` bound named; Axler's step functions are real |
| `theories/Measure/IndicatorReal.v` | source unread | Folland, *Real Analysis*, sections 2.1–2.2, closed, 2026-11-07 | cites the sections for elementary facts about indicators, no numbered result; joins the backlog line asking for Folland |
| `theories/Measure/Tent.v` | differs, says so | the same, proof of 3.48 and its figure, p. 98, rendered | one step of the proof, a tent inside `(a, b)` for Axler's trapezoid, named in ledger note 81 |
| `theories/Measure/ContinuousDense.v` | overstated, reworded | the same, 3.48 p. 98 and Exercise 7A.19 p. 201, rendered | 7A.19's `g : R → F` may be complex, unnamed, and the interval form read as Axler's; header, docstring, ledger note 82 and map row reworded; new absent row Density in `Lᵖ` (e) |
| `theories/Measure/LpTranslate.v` | differs, says so | the same, Exercise 7A.23(a), p. 201, rendered | the bound half of (a), as the header lists |
| `theories/Measure/TranslateContinuous.v` | matches | the same, Exercise 7A.23(a), p. 201, rendered | bounded by `2‖f‖ₚ` and uniformly continuous, `1 ≤ p < ∞` |
| `theories/Measure/IntegralTranslate.v` | overstated, reworded | the same, 2.7 p. 16, Exercises 2A.2 p. 23 and 2B.7 p. 38 (text), 3A.15(a) p. 86, rendered | 3A.15(a) is for `[-∞, ∞]`-valued `f` with an integral, possibly infinite; here `g` real; header, ledger note 74 and map row Lebesgue measure on `R` (c1) now say so |
| `theories/Measure/MeasurePlus.v` | matches | Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, proof of 9.36, p. 272, rendered, 2026-11-07 | `ν + μ` and the splitting of its integrals, as cited |
| `theories/Measure/VonNeumann.v` | matches | the same, 9.37–9.39, p. 272, rendered | 9.39 by Riesz; Cauchy–Schwarz for Hölder, named |
| `theories/Measure/VonNeumannNull.v` | overstated, reworded | the same, proof of 9.36, pp. 272–273, rendered | Axler's second null set is `μ{g < 0} = 0`; the file proves `ν{g < 0} = 0`, unnamed; header and ledger note 108 now say so |
| `theories/Measure/VonNeumannDensity.v` | differs, says so | the same, proof of 9.36 and 9.40, p. 273, rendered | 9.40 on subsets of `{0 ≤ g < 1}`, without modifying `g`, named |
| `theories/Measure/LebesgueDecompositionFinite.v` | overstated, reworded | the same, 9.35 p. 271 and proof of 9.36 pp. 272–273, rendered; Rudin unread | cited 9.35 for the statements; existence only, uniqueness elsewhere; header reworded. Rudin's Theorem 6.10, cited from memory, gets a backlog line |
| `theories/Measure/SigmaFiniteWeight.v` | matches | the same, the σ-finite step of the proof of 9.36, p. 273, rendered | cited for the gluing it replaces; the bound `∫ w dμ ≤ 1` is proved inside `sf_weight_finite` but exported only as finite, which ledger note 109 and map row (b1) now say |
| `theories/Measure/RadonNikodym.v` | overstated, reworded | the same, 9.28 p. 268, 9.32 p. 270, 9.35 p. 271, 9.36 pp. 272–273, rendered | `lebesgue_decomposition`, cited as 9.35, adds σ-finite `μ` and lacks uniqueness, and the absolutely continuous part is proved in `RadonNikodymUnique`; map row (b1)'s range 9.28–9.36 took in 9.29–9.31 and 9.33–9.34; header and map row reworded; new absent row (b3) |
| `theories/Measure/RadonNikodymUnique.v` | overstated, reworded | the same, 9.34 p. 270, 9.35 p. 271, the remark after 9.36 p. 274, rendered | cited 9.34, not proved; 9.35's uniqueness only among parts with a density; Axler does state the density's uniqueness, on p. 274, which the header denied; header, ledger note 111 and map row reworded; new absent row (b3) |
| `theories/Measure/SetAlgebra.v` | matches | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Definition 1.7.7 and Exercise 1.7.4 (i), p. 185, text, 2026-11-07 | `μ₀ ⊥ = 0` for finite additivity and meets under `ExcludedMiddle`, named |
| `theories/Measure/HahnKolmogorov.v` | matches | the same, Theorem 1.7.8 and its proof, pp. 185–187, text | Tao's statement and proof |
| `theories/Measure/HahnKolmogorovUnique.v` | overstated, reworded | the same, Exercise 1.7.7, p. 187, rendered | σ-finiteness asked as an increasing exhaustion where Tao asks a cover; header, ledger note 87 and map row now say so; new absent row Carathéodory (c3) |
| `theories/Measure/SetSemiring.v` | overstated, reworded | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), section 1.1 p. 3 and Theorem 1.1.9 p. 5, rendered; Mathlib at `56a00585`, `MeasureTheory/SetSemiring.lean`, `Measure/AddContent.lean` | cited Durrett's semialgebra without naming that it asks complements, not differences, to split; header and ledger note 88 reworded; new absent row (c3) |
| `theories/Measure/SemiringExtension.v` | overstated, reworded | the same, Theorem 1.1.9 p. 5 and appendix A.1 p. 456, rendered; Mathlib `OuterMeasure/OfAddContent.lean` | Durrett's is for a semialgebra and a finitely additive `μ`, with uniqueness; Mathlib's for a content; here a countably additive `μ₀`, existence only; header, ledger note 89 and map row reworded; new absent row (c3) |
| `theories/Measure/SemiringSubadditive.v` | overstated, reworded | the same, Lemma 1.1.10 p. 5, appendix A.1 pp. 455–456, rendered | cited Lemma 1.1.10, whose (b) is finite and under finite additivity; here countable, under countable additivity; header, ledger note 90 and map row reworded |
| `theories/Hierarchy/DiagonalSum.v` | matches | Mathlib at `56a00585`, `Algebra/BigOperators/Group/Finset/Basic.lean`, `prod_range_add`, 2026-11-07 | no numbered result cited |
| `theories/Measure/VecSigma.v` | wrong result or page | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercise 1.2.22 p. 41, Example 1.7.13 p. 199, section 1.7.4 and Exercise 1.7.18 pp. 194–195, rendered, 2026-11-07 | cited 1.2.22 and 1.7.13, about Lebesgue sets and product measure; the setting is section 1.7.4 and Exercise 1.7.18 (i), (ii); header, ledger note 91 and map row corrected |
| `theories/Measure/LebesgueVec.v` | overstated, reworded | the same, Exercise 1.2.22 (ii) p. 41, Example 1.7.13 p. 199, rendered | cited for the statement that Lebesgue measure is the product; here the product at `d' = 1` on Borel sets is the definition, and the box formula is proved; header and ledger note 92 reworded |
| `theories/Measure/IteratedVec.v` | wrong result or page | the same, Example 1.7.13 p. 199, Theorems 1.7.15 p. 200 and 1.7.21 p. 204, rendered | cited Example 1.7.13; the theorems are Tonelli 1.7.15 (ii) and Fubini 1.7.21, at Borel factors, real `f`, one order; header, ledger note 93 and map row corrected; new absent row Integration on `R`ⁿ (a5) |
| `theories/Measure/VecGrid.v` | overstated, reworded | the same, Exercise 1.7.19 (iv), p. 195, rendered | cited for the statement, an equality for two factors; proves one inclusion for `n` factors; header, ledger note 94 and map row reworded |
| `theories/Measure/BoxContinuous.v` | wrong result or page | Lebl, *Basic Analysis II*, version 6.3, Theorems 10.2.2 p. 104 and 10.2.3 with its corollary p. 106, rendered | cited 10.2.3 (version B, first factor inside); the file integrates the last side inside, 10.2.2 at `m = 1`; `f` continuous on all of `R`ⁿ⁺¹, unnamed; header, docstring, ledger note 95 and map row corrected |
| `theories/Measure/SigmaFiniteUnique.v` | wrong result or page | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), Theorem A.1.5, p. 457, rendered; Tao, Example 1.7.13, p. 199 | cited Example 1.7.13, which states no uniqueness; `measure_unique_sf` is Durrett's Theorem A.1.5; header, ledger note 96 and map row corrected |
| `theories/Measure/VecBoxUnique.v` | wrong result or page | the same, p. 38 and Theorem A.1.5 p. 457, rendered; Tao, Proposition 1.7.11 p. 197, Exercise 1.2.22 p. 41, Example 1.7.13 p. 199 | cited 1.7.13 and 1.2.22, neither a uniqueness; Durrett's paragraph after Theorem 1.7.1, from closed boxes here; it does not cite Exercise 1.7.19 (iv), as the `VecOpenSigma` row supposed; header, ledger note 97 and map row corrected |
| `theories/Measure/LebesgueVecInvariant.v` | wrong result or page | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercises 1.2.20, 1.2.21 p. 41 and 1.3.15, 1.3.16 p. 66, rendered | translations are Exercises 1.2.20 and 1.3.15, not linear; Borel sets and preimages unnamed; header, ledger note 98 and map row corrected |
| `theories/LinearAlgebra/ElementaryFactor.v` | matches | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercise 1.1.11 (3), p. 12, rendered, 2026-11-07 | cited for the route, Tao's elimination hint |
| `theories/LinearAlgebra/ElementaryDet.v` | matches | no text cited, 2026-11-07 | no numbered result; map row (a4a) now says a switch of two distinct rows |
| `theories/Measure/LinearChange.v` | differs, says so | Tao, *An Introduction to Measure Theory* (2011), author's preliminary version, Exercises 1.2.21 p. 41 and 1.3.16 p. 66, rendered | cited for the statements its lemmas build toward; the header now gives pages and names `HasTrChoice 0 nat` |
| `theories/Measure/MeasureScale.v` | matches | no text cited, 2026-11-07 | a general lemma, no numbered result |
| `theories/Measure/LinearUpper.v` | overstated, reworded | the same, Exercise 1.2.21 p. 41 and Exercise 1.1.11 p. 12, rendered | cited 1.2.21 for the statement: proves upper triangular `U`, Borel `E`, preimage form; its route is not 1.1.11's; header, ledger note 101 and map row reworded; new absent row Integration on `R`ⁿ (a4d) |
| `theories/Measure/LinearElementary.v` | overstated, reworded | the same, Exercise 1.2.21, p. 41, rendered | invertible `A` and Borel `E` only, where Tao's `T` is any linear map and `E` Lebesgue measurable; header, ledger note 102 and map row reworded; new absent row (a4d) |
| `theories/Measure/LinearIntegral.v` | overstated, reworded | the same, Exercise 1.3.16, p. 66, rendered | `f` Borel where Tao's is Lebesgue measurable, unnamed; header, ledger note 104 and map row reworded; new absent row (a4d) |
| `theories/TypeTheory/SimpleTypes.v` | matches | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Proposition 7, p. 27, text, 2026-11-07 | the simple types over `B` as a set, by Hedberg |
| `theories/TypeTheory/SimpleLambda.v` | matches | the same, Construction 2, p. 28, text | var, λ and ap, as there |
| `theories/TypeTheory/SimpleLambdaSubst.v` | matches | the same, Construction 2, p. 28, text | substitution extended to λ and ap |
| `theories/TypeTheory/CwFArrow.v` | differs, says so | the same, Definition 22 and Remark 8, pp. 26–27, rendered | closed types in any cwf, in Remark 8's form, named; Remark 8's converse not proved, new absent row (e3b2b3) |
| `theories/TypeTheory/SimpleConversion.v` | differs, says so | the same, Construction 2, p. 28, text | βη closed under the term formers, named |
| `theories/TypeTheory/SimpleLambdaQuot.v` | matches | the same, Construction 2, p. 28, text | HoTT's set quotient, no choice |
| `theories/TypeTheory/LambdaCwF.v` | differs, says so | the same, Proposition 7 and Construction 2, pp. 27–28, and Proposition 4, p. 18, text | substitutions as functions on variables, named |
| `theories/TypeTheory/CwFArrowLaws.v` | matches | the same, Definition 22, pp. 26–27, rendered | the second and fourth equations, from Remark 8's form, as the header says |
| `theories/TypeTheory/LambdaInterp.v` | matches | the same, Proposition 7, pp. 27–28, text | proof steps of the initiality, as cited |
| `theories/TypeTheory/LambdaCwFMor.v` | differs, says so | the same, Definition 22's preservation clause and Proposition 7, p. 27, rendered | any cwf with a ⇒-structure on closed types as target, named; uniqueness in `LambdaCwFInitial` |
| `theories/TypeTheory/PresheafTypes.v` | differs, says so | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | `Ty(Γ)` the presheaves over the elements of `Γ` and substitution by composition, as there; valued in a universe of codes, named; source unread in batch 44 |
| `theories/TypeTheory/PresheafTerms.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | terms as compatible families, substituted by composition; source unread in batch 44 |
| `theories/TypeTheory/PresheafCwF.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | `Γ.σ`, `p`, `v` and `⟨f, M⟩`; the verifications Hofmann leaves, carried out, as the header says; source unread in batch 44 |
| `theories/TypeTheory/Binding.v` | differs, says so | Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 (LMCS 11, 2015), Example 2.4, p. 5, rendered, and p. 4, 2026-11-07 | any signature and renaming proved directly, named; the example's quotients by β- and βη-equality, unnamed, now named in the header; new absent row Syntax with binding (c3) |
| `theories/TypeTheory/Substitution.v` | differs, says so | the same, Definition 2.1, p. 4, and Example 2.4, p. 5, rendered | the three laws as Definition 2.1; the β and βη quotients now named as not taken; (c3) |
| `theories/TypeTheory/SyntaxMonad.v` | differs, says so | the same, Example 2.4, p. 5, rendered, section 2.3, p. 8, Example 2.14, p. 9 | the Kleisli category as section 2.3; the quotients now named, Example 2.14 added as locator; (c3) |
| `theories/TypeTheory/SyntaxSkewMonoid.v` | matches | the same, Theorem 3.4, p. 16, rendered | Theorem 3.4 (1) at `J_f` and one direction of (3), as cited |
| `theories/Categories/RelativeMonad.v` | matches | the same, Definition 2.1, p. 4, Proposition 2.3 (1), p. 5, rendered; UniMath at `5ed6c6b7`, `Monads/RelativeMonads.v` | the laws are Definition 2.1's and UniMath's `RelMonad_axioms` |
| `theories/Categories/RelativeKleisli.v` | differs, says so | the same, section 2.3, p. 8; UniMath at `5ed6c6b7`, `Kleisli_precat` | the relative adjunction not ported, named; (c3) |
| `theories/Categories/SkewMonoidal.v` | matches | the same, Theorem 3.1 (a)–(e), p. 13, rendered; UniMath at `5ed6c6b7`, `SkewMonoidal/SkewMonoidalCategories.v` | the five laws, as UniMath's |
| `theories/Categories/SkewMonoid.v` | matches | UniMath at `5ed6c6b7`, `SkewMonoidal/CategoriesOfMonoids.v`; Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 (LMCS 11, 2015), Theorem 3.4 (1), p. 16, rendered | the laws and morphism laws are UniMath's |
| `theories/Categories/PointwiseLan.v` | differs, says so | Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 (LMCS 11, 2015), section 3.1, p. 12, rendered | the uniqueness of `[θ]` for the laws `[ι] = 1` and `f ∘ [θ] = [f ∘ θ]`, equivalent, named in ledger note 81 and now in the header |
| `theories/Categories/PointwiseLanSets.v` | differs, says so | the same, section 3.1, p. 12, rendered | the instance for sets over a quotient, named; small `J` and cocomplete `D` not proved, (c3) |
| `theories/Categories/LanSkewMonoidal.v` | differs, says so | the same, section 3.2 and Theorem 3.1, pp. 12–13, rendered | each functor's pointwise extension for `Lan_J` as a functor, named |
| `theories/Categories/RelativeSkewMonoid.v` | matches | the same, Theorem 3.4 (1), (2), p. 16, rendered | `μ` by `ι k · μ = k*`, the paper's; Theorem 3.5 not ported, named |
| `theories/Categories/RelativeSkewRoundTrip.v` | differs, says so | the same, Theorem 3.4 (3), p. 16, rendered | a path one way and an isomorphism of skew-monoids the other, for the paper's bijection, named; (c3) |
| `theories/TypeTheory/CwF.v` | differs, says so | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 1, pp. 6–7, rendered p. 6 | the Fam-valued presheaf as types and terms on elements, comprehension as an equivalence, named |
| `theories/TypeTheory/CwFFamilies.v` | wrong result or page | the same, section 2.2, pp. 6–7, rendered p. 6, and the text throughout | cited section 2.2 for the families model, which the paper does not give; now an instance of Definition 1; header, ledger note 89 and map row (a) corrected; the other families files go to the backlog |
| `theories/TypeTheory/CwFSimple.v` | wrong result or page | the same, Definition 9, p. 17, Definition 15 and the paragraph before it, p. 22, rendered | cited Definition 15, whose `L(C)` has contexts lists; the file builds the other option on p. 22, contexts `C`, with types a set `S`; header, ledger note 90 and map row corrected; new absent row Models (a2) |
| `theories/TypeTheory/CwFUnit.v` | differs, says so | the same, Definition 25, p. 36, and Definition 11, p. 20, text | the isomorphism with the terminal presheaf as contractibility, named |
| `theories/TypeTheory/CwFIdentity.v` | differs, says so | the same, Definition 24, p. 35, text | `a = a′` and `c = r` as contractibility of pairs, named |
| `theories/TypeTheory/CwFFamiliesUnitId.v` | wrong result or page | the same, Definitions 24–25, pp. 35–36, and section 2.2, text | the definitions right; "the families model of section 2.2" is not in the paper; header and ledger note 107 corrected |
| `theories/TypeTheory/CwFRenaming.v` | differs, says so | the same, Definition 5, pp. 10–11, Proposition 1 and Construction 2, p. 12, rendered | a ucwf as a cwf with contractible types, named; new absent row Models (e3a2) |
| `theories/TypeTheory/UnitypedTuples.v` | matches | the same, section 3.1, pp. 11–12, text | no numbered result cited; the tuples and projections as there |
| `theories/TypeTheory/CwFRenamingInitial.v` | differs, says so | the same, Proposition 1, p. 12, rendered | uniqueness along paths of contexts, not as equality of morphisms, named; (e3a2) |
| `theories/TypeTheory/SimplyTyped.v` | differs, says so | the same, section 4.1 and Definition 9, p. 17, text | constant types as an equivalence, named |
| `theories/TypeTheory/FreeSCwF.v` | differs, says so | the same, Proposition 4's second construction, p. 18, rendered | lists growing at the head, named |
| `theories/TypeTheory/SimplyTypedTuples.v` | matches | the same, sections 3.1 and 4.1, pp. 11–12, 17–18, text | no numbered result cited; the typed form, as the header says |
| `theories/TypeTheory/FreeSCwFInitial.v` | differs, says so | the same, Proposition 4, p. 18, rendered | uniqueness along context paths, any cwf with `I : B -> Ty(1)` as target, named; (e3a2) |
| `theories/TypeTheory/CwFTransport.v` | matches | no text cited, 2026-11-07 | says original, no statement from a source |
| `theories/TypeTheory/TypeCategory.v` | differs, says so | Ahrens, Lumsdaine and Voevodsky, arXiv 1705.04310v2, Definitions 3.2–3.4, 3.8, Construction 3.10, pp. 6–8, rendered p. 8, 2026-11-07 | the regrouped form only, Construction 3.10 not proved, named; new absent row Models (c4) |
| `theories/TypeTheory/TypeCategoryOfModel.v` | matches | the same, Definition 3.11, Construction 3.13, pp. 8–9 | `nm_qq` is Construction 3.13's map |
| `theories/TypeTheory/TypeCategoryLift.v` | matches | the same, Definitions 3.2, 3.8, pp. 6–8 | supporting lemmas, no numbered result |
| `theories/TypeTheory/SectionTerms.v` | matches | the same, Construction 3.15, p. 9 | terms as sections, as there |
| `theories/TypeTheory/ModelOfTypeCategory.v` | matches | the same, Construction 3.15 and the remark after it, pp. 9–10 | Hofmann's observation, as cited |
| `theories/TypeTheory/TermStructure.v` | wrong result or page | the same, Problems 3.6, 3.16, Construction 3.7, pp. 8–9, rendered p. 8, and p. 3 | `equiv_nm_objext_ts` is Problem 3.6 and Construction 3.7, cited as Problem 3.16; header, ledger note 100 and map row (c2b) corrected |
| `theories/TypeTheory/TermStructurePath.v` | differs, says so | the same, Construction 3.17, p. 9, and p. 10, rendered | the univalence step, as cited; that the paper's proof avoids this direct identity (p. 10) is now named |
| `theories/TypeTheory/TermStructureIso.v` | matches | the same, Construction 3.17, p. 9 | the converse half, Univalence named |
| `theories/TypeTheory/TypeCategoryEquiv.v` | differs, says so | the same, Problems 3.16, 3.18, Constructions 3.17, 3.19, p. 9, and p. 3, rendered | Problem 3.18 itself; the header named a difference that is not one, natural models being the paper's CwF structures; header, ledger note 103 and map row reworded |
| `theories/TypeTheory/ComprehensionCat.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (1999), Definition 10.4.2, p. 613, examples p. 614, rendered; UniMath at `5ed6c6b7`, `ComprehensionC.v` | over a functor, cloven, pullbacks for cartesian squares, named; the codomain example is p. 614, example (i), now in UniMath ledger note 73; (c4) |
| `theories/TypeTheory/ComprehensionTypeCat.v` | differs, says so | Ahrens and Lumsdaine, *Displayed Categories*, arXiv 1705.04296v4, Problem 6.3 and Construction 6.4, pp. 20:13–14, text; Jacobs, Exercise 10.4.6, p. 622, text | the map row cited only Jacobs's section 10.4; it now cites Problem 6.3 too; the file proves an equivalence where Definition 6.2 omits the split laws |
| `theories/Categories/ElementsFibration.v` | overstated, reworded | UniMath at `5ed6c6b7`, `DisplayedCats/Fibrations.v`, `is_discrete_fibration`, lines 495–503 | said discrete fibration; only every morphism cartesian and a cleaving are proved, no unique lifts; header and ledger row reworded; (c4) |
| `theories/TypeTheory/CwFCalculus.v` | differs, says so | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 5.1.2, pp. 31–34, text, and section 5.3.3, p. 43, text, 2026-11-07 | the raw syntax, per, preservation, congruence and conversion rules and the base type rule as pp. 32–34; the added rules and annotations named as this file's. Said Theorem 10 adds the unit and identity rules; section 5.3.3 adds the identity, unit, Σ and Π rules, now said. Hofmann's section 2.1.6, pp. 12–13, read in batch 46: U-Π-Ty now named beside U-Π, and the unit and Σ codes as analogues p. 13 leaves to the reader |
| `theories/TypeTheory/CwFCalculusBoundary.v` | matches | the same, pp. 32–34, text | the paper states no boundary lemma, as the header says |
| `theories/TypeTheory/CwFTermClasses.v` | matches | the same, Theorem 6, p. 34, text | no numbered result; serves Theorem 6, as cited |
| `theories/TypeTheory/CwFTermCategory.v` | overstated, reworded | the same, Theorem 6, p. 34, and section 5.3.3, p. 43, text | cited Theorem 6's `T`; the calculus has the identity, unit, Σ and Π rules p. 43 adds, so the classes are Theorem 10's `T^{Iext,N₁,Σ,Π,o}`, unnamed. Header, ledger note 172 and map row (e3c1b1) now say so |
| `theories/TypeTheory/CwFTermTypes.v` | overstated, reworded | the same | the same; note 173 |
| `theories/TypeTheory/CwFTermTerms.v` | overstated, reworded | the same | the same; note 174, map row (e3c1b2) |
| `theories/TypeTheory/CwFTermModel.v` | overstated, reworded | the same | the same, note 175; Theorem 6's freeness already named as not proved |
| `theories/TypeTheory/CwFTermLam.v` | matches | the same, Definition 28, p. 40, rendered as text, and p. 43 | `λ` a bijection with inverse `λ⁻¹` for Definition 28's `λ` and `ap`, named in note 178; the rules named as `CwFCalculus`'s |
| `theories/TypeTheory/CwFTermSigma.v` | matches | the same, Definition 26, p. 36, and p. 43, text | as `CwFTermLam`, for Σ |
| `theories/TypeTheory/CwFTermProj.v` | matches | the same | the projections and the Σ-structure, as cited |
| `theories/TypeTheory/CwFTermInterp.v` | matches | the same, Theorem 10, p. 43, text | the paper gives no proof (it refers to [10]); the file is a step of the repository's, cited as such. Hofmann's section 3.5 and Theorem 3.35, pp. 40–41, for the route, read in batch 46 |
| `theories/TypeTheory/CwFTermInterpSub.v` | matches | the same | as `CwFTermInterp` |
| `theories/TypeTheory/CwFTermInterpLaws.v` | matches | the same, and Definition 4, pp. 9–10, text | the equations of a strict morphism, as cited |
| `theories/TypeTheory/CwFTermMor.v` | matches | the same | the strict morphism of Definition 4, preserving `1` and comprehension along paths |
| `theories/TypeTheory/CwFMorUnitId.v` | matches | the same, section 5.2.1, p. 35, and p. 43 after Theorem 10, text | strict preservation on the nose, as there |
| `theories/TypeTheory/CwFTermMorUnitId.v` | matches | the same, Theorem 10, p. 43 | as cited |
| `theories/TypeTheory/CwFMorPi.v` | matches | the same, section 5.3.1, p. 40, text | `Π` and `λ` preserved, `λ⁻¹` derived, named |
| `theories/TypeTheory/CwFTermMorPi.v` | matches | the same, and Theorem 10, p. 43 | as cited |
| `theories/TypeTheory/CwFMorSigma.v` | matches | the same, p. 36 after Definition 26, text | `Σ` and pairing preserved, `fst` derived, named |
| `theories/TypeTheory/CwFTermMorSigma.v` | matches | the same, and Theorem 10, p. 43 | as cited |
| `theories/TypeTheory/CwFMorAgree.v` | differs, says so | the same, p. 10 and Theorem 10, p. 43, text | "small" read as the target's objects a set, named; a step toward uniqueness, cited as such |
| `theories/TypeTheory/CwFMorAgreeExt.v` | matches | the same, Theorem 10, p. 43 | a proof step, cited as such |
| `theories/TypeTheory/CwFMorAgreeUnitId.v` | matches | the same | the same |
| `theories/TypeTheory/CwFMorAgreePi.v` | matches | the same | the same |
| `theories/TypeTheory/CwFMorAgreeSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgree.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeSub.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeUnitId.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreePi.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeCtx.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermUnique.v` | differs, says so | the same | uniqueness as agreement on every class, not yet a path, named |
| `theories/TypeTheory/CwFTermInitial.v` | differs, says so | the same | unique up to agreement, named; `CwFTermContr` gives the path |
| `theories/TypeTheory/CwFMorPath.v` | matches | the same | agreement to equality of strict morphisms, a step, as cited |
| `theories/TypeTheory/CwFTermContr.v` | overstated, reworded | the same, Theorem 10, p. 43, Definition 23, p. 34, Definition 3, p. 9, text | initiality under strict morphisms, the first of Theorem 10's three statements; bi-initiality under pseudo morphisms and democracy unnamed. Header, note 199 and map row (e3c3c4) now say so; (e3c3c5) |
| `theories/TypeTheory/CwFUniverse.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 2.1.6, p. 12, and Definition 3.20, p. 36, text, 2026-11-07 | U-F and El-F; Prop with Prf over it as Definition 3.20 gives them |
| `theories/TypeTheory/CwFUniverseCodes.v` | matches | the same, section 2.1.6, p. 13, text | U-Π and U-Π-Ty, the term formers derived as p. 13 says U-Π-Ty replaces them |
| `theories/TypeTheory/CwFUniverseSigma.v` | matches | the same, p. 13 | the Σ analogue, named as this file's |
| `theories/TypeTheory/CwFUniverseStr.v` | matches | the same, pp. 12–13 | the rules together; U-Π-Ty, which the codes satisfy, now named beside U-Π |
| `theories/TypeTheory/CwFFamiliesUniverse.v` | overstated, reworded | the same, section 2.1.6, pp. 12–13, Definition 3.20 and the set-theoretic model, p. 36, text; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2, pp. 6–7 | cited Definition 3.20 "for the set-theoretic model there", whose universe is the impredicative `Prop = {ff, tt}`; the codes with levels and the hierarchy are the file's, and the families model is not CCD's. Header and note 115 now say so |
| `theories/TypeTheory/CwFFamiliesUniverseCodes.v` | wrong result or page | the same, p. 13; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2, pp. 6–7 | the Hofmann rules right; "the families model of section 2.2" is not in the paper, now an instance of Definition 1; note 167 |
| `theories/TypeTheory/CwFFamiliesSigma.v` | wrong result or page | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 26, p. 36, and section 2.2, pp. 6–7, text, 2026-11-07 | the same phrase; Definition 26 right; note 110 |
| `theories/TypeTheory/CwFFamiliesPi.v` | wrong result or page | the same, Definition 28, p. 40 | the same phrase; note 112 |
| `theories/TypeTheory/CwFFamiliesMorphism.v` | wrong result or page | the same, Definition 4, pp. 9–10 | the same phrase; note 120 |
| `theories/TypeTheory/CwFTelescope.v` | wrong result or page | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 3.5 and Theorem 3.35, pp. 40–41, text, 2026-11-07 | cited Theorem 3.35 for the partial interpretation, which section 3.5 defines before it; the theorem is its soundness. Header, note 185 and map row (e3c2b) corrected |
| `theories/TypeTheory/CwFInterp.v` | wrong result or page | the same | the same; Hofmann's for Π-types only, now named |
| `theories/TypeTheory/CwFSound.v` | differs, says so | the same, Theorem 3.35, p. 41 | soundness by induction on derivations, as there; explicit substitution with no substitution lemma named; the theorem's Π-only scope now named. Notes 186–188 and map rows (e3c2c)–(e3c2d2) now read |
| `theories/TypeTheory/CwFSoundSub.v` | matches | the same | as `CwFSound` |
| `theories/TypeTheory/CwFSoundUnitId.v` | matches | the same | the same |
| `theories/TypeTheory/CwFSoundPi.v` | matches | the same | the same |
| `theories/TypeTheory/CwFSoundSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFValueSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFValueUniv.v` | matches | the same, with section 2.1.6, pp. 12–13 | the same, with the universe |
| `theories/TypeTheory/CwFSoundUniv.v` | matches | the same | the same, rules U-F and El-F |
| `theories/TypeTheory/CwFSoundCodes.v` | matches | the same, p. 13 | the same, U-Π and its Σ analogue |
| `theories/TypeTheory/CwFSoundness.v` | matches | the same | the same; notes 205–207, map rows (e3c4d1)–(e3c4d3) now read |
| `theories/TypeTheory/CwFMorUniv.v` | matches | the same, pp. 12–13; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, pp. 35–36, text | preservation on the nose, which neither source states for universes, as the header says |
| `theories/TypeTheory/CwFMorAgreeUniv.v` | matches | the same; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43 | a step toward uniqueness beyond Theorem 10, named |
| `theories/TypeTheory/CwFMorUnivCodes.v` | matches | the same, p. 13 | as `CwFMorUniv`, for the codes |
| `theories/TypeTheory/CwFMorAgreeUnivCodes.v` | matches | the same | as `CwFMorAgreeUniv` |
| `theories/TypeTheory/CwFTermUniv.v` | overstated, reworded | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 2.1.6, pp. 12–13; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 6, p. 34, and section 5.3.3, p. 43, text, 2026-11-07 | attributed the unit code to section 2.1.6, which has only U-N; and cited Theorem 6's `T` for the term model at `true`, whose calculus has the rules of p. 43 and of the universe. Header now says both |
| `theories/TypeTheory/CwFTermUnivCodes.v` | overstated, reworded | the same, p. 13 | the same `T`; U-Π-Ty now named |
| `theories/TypeTheory/CwFTermMorUniv.v` | matches | the same; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43 | as `CwFTermMorUnitId`, beyond Theorem 10, named |
| `theories/TypeTheory/CwFTermMorUnivCodes.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeUniv.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermUniqueUniv.v` | matches | the same | neither source states initiality with a universe, as the header says |
| `theories/TypeTheory/CwFTermInitialUniv.v` | matches | the same | the same |
| `theories/Categories/Glue.v` | wrong result or page | Fiore, "Semantic analysis of normalisation by evaluation for typed lambda calculus", PPDP 2002, author's copy (12 pages), section II.2, p. 7, rendered 2026-11-07 | cited pp. 9–10, which give the normalisation function; the glueing category, as the comma category over presheaves, and its terminal object are on p. 7. Header, ledger note 213 and map row (a) now say so |
| `theories/Categories/GlueProducts.v` | wrong result or page | the same, p. 7 | the same pages; Fiore's products over presheaves and a functor preserving limits, here over sets for one preserving binary products, now said |
| `theories/Categories/GlueExponential.v` | wrong result or page | the same, p. 7, and Proposition 6, p. 8 | the same pages, and "written from memory" through the section 17 hint; Fiore's exponential is the pullback written here, the sets being the presheaves on one object. Header now cites p. 7 and Proposition 6 |
| `theories/Categories/PresheafExponential.v` | matches | Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.20, printed pp. 165–166, text, 2026-11-07 | the exponential `Â(H_A × Y, Z)` written as natural families; the direct proof named |
| `theories/TypeTheory/SimpleNormal.v` | matches | Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, Habilitationsschrift, Figure 2.3, printed p. 11, text, 2026-11-07 | without System T's naturals, as the header says |
| `theories/TypeTheory/SimpleNbEModel.v` | matches | the same, section 2.3, printed pp. 10–11; Fiore, "Semantic analysis of normalisation by evaluation for typed lambda calculus", PPDP 2002, author's copy (12 pages), p. 10, rendered | Fiore's part was cited through the section 17 hint; p. 10's presheaf category on contexts and renamings bears it out. Header and note 216 now give the locator |
| `theories/TypeTheory/SimpleNbE.v` | matches | the same; Fiore, p. 1, Corollary 10, p. 9, and (7), p. 10, rendered | properties (1) and (3), cited through the hint at pp. 9–10; they are stated on p. 1 and proved on pp. 9–10, now said |
| `theories/TypeTheory/SimpleNbESound.v` | matches | Abel, section 2.6, printed pp. 15–16, text; Fiore, pp. 1 and 10, rendered; Altenkirch, Hofmann and Streicher, CTCS 1995, author's copy, p. 1, rendered | the relation's two changes named; property (2), cited through the hint, now located, with Fiore's route by glueing named |
| `theories/TypeTheory/Reducibility.v` | wrong result or page | Coquand, arXiv 1810.09367v1, section 3, pp. 4–5, text; Kaposi, Huber and Sattler, FSCD 2019, LIPIcs 131, sections 4–6, pp. 25:8–25:13, text, 2026-11-07 | cited Kaposi, Huber and Sattler's section 4, through the hint, for contexts as a comma; section 4 defines pseudomorphisms, and section 5 glues in the family form, `Con^P Γ := Ty(F Γ)`. The comma form is Coquand's remark on p. 5, now cited; note 218 and map row (d1) too |
| `theories/TypeTheory/ReducibilityCwF.v` | matches | Coquand, the same, section 3, p. 4, Theorem 3.1 and section 4, p. 5, text | the remark of p. 5 checked |
| `theories/TypeTheory/ReducibilityPi.v` | matches | the same, section 3.1, p. 4 | codes for the sets, and the substitution law the source leaves to checking, named |
| `theories/TypeTheory/ReducibilityLam.v` | matches | the same, section 3.1, pp. 4–5 | application as the inverse, named |
| `theories/TypeTheory/CartesianCube.v` | matches | Buchholtz and Morehouse, arXiv 1701.08189v2, Definitions 1 and 2, pp. 5–6, text; Angiuli et al., MSCS 31(4) (2021), p. 427, text; Bezem, Coquand and Huber, TYPES 2013, p. 109, footnote 2, text, 2026-11-07 | the footnote's `I + 2` is the authors' earlier category, as cited |
| `theories/TypeTheory/CubicalSet.v` | wrong result or page | Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), pp. 109 and 114, rendered 2026-11-07; Buchholtz and Morehouse, Definition 2, p. 6 | the interval as `y{x}` is section 6.1, p. 114, not p. 109, and over their cube category without diagonals. Header, note 223 and map row (a) now say so |
| `theories/Categories/RelativeKleisliMor.v` | matches | Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, section 2.3, p. 8, text, 2026-11-07 | only the Kleisli category is cited |
| `theories/TypeTheory/MonotoneBool.v` | differs, says so | Buchholtz and Morehouse, arXiv 1701.08189v2, Proposition 2 and its proof, p. 6, text, 2026-11-07 | the case without reversal, named; the rest of Proposition 2 is a new absent row, Cube categories and cubical sets (b4) |
| `theories/TypeTheory/DedekindCube.v` | matches | the same, Definition 2 and Proposition 2, p. 6 | as `MonotoneBool` |
| `theories/TypeTheory/DeMorganBool.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 3, p. 3, text, 2026-11-07 | the free distributive lattice on `i` and `1 − i` |
| `theories/TypeTheory/DeMorganCube.v` | matches | the same, section 8.1, p. 17; Buchholtz and Morehouse, p. 7, text | `Hom(J, I)` the maps `I → dM(J)`, Kleisli composition |
| `theories/TypeTheory/LatticeTerm.v` | matches | Buchholtz and Morehouse, Definition 2 and Proposition 2, p. 6 | the normal form by Shannon's expansion is the file's, as note 228 says |
| `theories/Categories/ObjectPower.v` | matches | none | cites no work |
| `theories/TypeTheory/CubeUniversal.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 1.2, p. 427, and p. 462, text, 2026-11-07 | stated there without proof, as the header says |
| `theories/TypeTheory/CubeSieve.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 8.3, p. 28, text; Angiuli et al., MSCS 31(4) (2021), p. 462, text, 2026-11-07 | `Ω_dec`, the decidable sieves |
| `theories/TypeTheory/CubeCofibration.v` | differs, says so | Angiuli et al., MSCS 31(4) (2021), Proposition 2, p. 462, text, 2026-11-07 | the Cartesian cubes' case of a proposition about any finite product category with decidable homs into `I`, as the header's description says; the general case is a new absent row, Kan fibrations of cubical sets (a2) |
| `theories/TypeTheory/PresheafLift.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | `Γ.σ`, `p` and `v` |
| `theories/TypeTheory/PresheafSigma.v` | differs, says so | the same, section 4.2, p. 46 | Σ stage-wise; the universe's codes as hypotheses, named, as for `PresheafTypes` in batch 46. No absent row: the codes are a device for sizes, not a part of the result |
| `theories/TypeTheory/PresheafSigmaPair.v` | matches | the same | the term formers Hofmann omits |
| `theories/TypeTheory/PresheafPiData.v` | matches | the same | the fibre of `Π(σ, τ)` at `γ` as natural families over `w : J → I` |
| `theories/TypeTheory/PresheafPi.v` | differs, says so | the same | as `PresheafSigma`, for Π |
| `theories/TypeTheory/PresheafPiSubst.v` | matches | the same | the substitution law Hofmann calls routine |
| `theories/TypeTheory/PresheafPiLam.v` | matches | the same | `λ(M)` and application `f(id, x)` as there |
| `theories/TypeTheory/PresheafPiStr.v` | matches | the same | "dependent function spaces in the strict sense" |
| `theories/TypeTheory/KanFamily.v` | matches | Angiuli et al., MSCS 31(4) (2021), Definition 1, p. 431, rendered; Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 5.7, p. 10, text, 2026-11-07 | tube, cap and composite as in Definition 1 |
| `theories/TypeTheory/KanStructure.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 13, p. 19, text | uniformity as in Definition 13 |
| `theories/TypeTheory/KanSubst.v` | matches | Bezem, Coquand and Huber, TYPES 2013, Theorem 4, p. 118, text; Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 5.8, pp. 10–11 | `α[γ] e p = α e (γ ∘ p)` is on p. 11, inside Definition 5.8 |
| `theories/TypeTheory/CwFStructured.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 5.8 and (5.11)–(5.12), pp. 10–11, text | the same |
| `theories/TypeTheory/KanCwF.v` | matches | the same; Bezem, Coquand and Huber, Theorem 4, p. 118 | `A1 = A` and `(Aσ)τ = A(στ)` with Kan structures |
| `theories/TypeTheory/KanFill.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Lemma 5.10, (5.14)–(5.16), p. 11, text | the connections of their filler, and the diagonal composite used instead, named |
| `theories/TypeTheory/KanSigma.v` | matches | the same, Theorem 5.11, (5.19), p. 12; Bezem, Coquand and Huber, Theorem 6, p. 120, text | fill in `A`, compose in `B` over the filler |
| `theories/TypeTheory/KanCoe.v` | matches | the same, Theorem 5.12, (5.21), p. 13 | `f1 := fill e α1 p ⊥ elim∅ a1` |
| `theories/TypeTheory/KanPiApp.v` | matches | the same; Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.2, p. 46 | `f2 u i := f u i (f1 i)` |
| `theories/TypeTheory/KanPiValue.v` | matches | the same, (5.21)–(5.23), p. 13; Bezem, Coquand and Huber, Theorem 5 and its proof, pp. 118–119, text | the family over `f : I − x → K` with its naturality (1) |
| `theories/TypeTheory/KanPiTerm.v` | matches | the same | the same |
| `theories/TypeTheory/KanPi.v` | matches | the same | Theorem 5.12 over the Cartesian cubes, uniformity proved, as the map row says |
| `theories/TypeTheory/PresheafPath.v` | differs, says so | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 5.15, (5.26)–(5.27), p. 14, and (4.1), p. 6, text | the codes as hypotheses, named, as `PresheafSigma` |
| `theories/TypeTheory/KanJoin.v` | matches | the same, Definition 5.3, (5.4), p. 7, and (5.29), p. 15 | the join of compatible partial elements |
| `theories/TypeTheory/KanPathRead.v` | matches | the same, (4.1), p. 6, and (5.27), p. 14 | |
| `theories/TypeTheory/KanPathProblem.v` | matches | the same, (5.26), p. 14, and (5.29), p. 15 | |
| `theories/TypeTheory/KanPathPoint.v` | matches | the same, (5.29), p. 15 | |
| `theories/TypeTheory/KanPathComp.v` | matches | the same | `α e p' (φ ∨ i = 0 ∨ i = 1) (f' ∪ f0 ∪ f1) (q i)` as there |
| `theories/TypeTheory/KanPath.v` | matches | the same, Theorem 5.15, p. 14, and Definition 5.7, p. 10 | over the cubes, uniformity proved, as the header says |
| `theories/TypeTheory/CubeAxioms.v` | overstated, reworded | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Figure 1, p. 4, Theorems 8.2 and 8.4, pp. 27–28, text; Angiuli et al., MSCS 31(4) (2021), pp. 433–434, text, 2026-11-07 | the header and map row (f) cited ax1 to ax9; ax9, strictness, is not proved, as note 242 said. Both now say so, and ax9 with Theorem 8.2's general case is a new absent row, (f2) |
| `theories/TypeTheory/PresheafUniverse.v` | differs, says so | Hofmann and Streicher, "Lifting Grothendieck universes", unpublished note dated spring 1997, p. 2, text, 2026-11-07 | codes in a set `U0` in place of small sets, whose type is a groupoid, as the header says. No absent row: the codes are a device for sizes, as for `PresheafTypes` in batch 46 |
| `theories/TypeTheory/PresheafUniverseClassify.v` | matches | the same | `sf(F) ≅ Ĉ(F, U)` naturally in `F`, with `χ` and `G` as there, over the codes of `PresheafUniverse` |
| `theories/TypeTheory/PresheafUniverseStr.v` | differs, says so | the same | the codes `uu` and `l0` as hypotheses, named; the note gives no universe structure in a cwf, as the header says |
| `theories/TypeTheory/PresheafCofType.v` | differs, says so | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, "Composition structure", p. 19, text, 2026-11-07 | the codes `cofc` as hypotheses, named; `Γ, φ` a comprehension rather than a subpresheaf, named |
| `theories/TypeTheory/PresheafPartialMap.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 15, p. 20, text | `w` a natural map and `a` an element at `ρ`, in place of terms, as the header says; the same data in the presheaf model |
| `theories/TypeTheory/PresheafGlueFibre.v` | differs, says so | the same, Definition 15 and equations (3), p. 20 | the codes `sigc` and `idc` as hypotheses, named, as `PresheafSigma` |
| `theories/TypeTheory/PresheafPartialMapNat.v` | matches | the same, Definition 15, p. 20 | the two equations that make `glue(φρf, tf, af)` well defined |
| `theories/TypeTheory/PresheafGlueAction.v` | matches | the same | the restriction by cases, as there |
| `theories/TypeTheory/PresheafGlueTop.v` | matches | the same, equations (3), p. 20 | the first equation; the header says the second is elsewhere |
| `theories/TypeTheory/PresheafPartialSubst.v` | matches | the same | parts of the second equation |
| `theories/TypeTheory/PresheafPartialMapSubst.v` | matches | the same | `wσ` in the second equation |
| `theories/TypeTheory/PresheafGlueSubst.v` | matches | the same | the second equation, stated there without proof |
| `theories/TypeTheory/GlueEquivStr.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 16, pp. 20–21, text | uniformity stated as a relation on values, as the header says |
| `theories/TypeTheory/GlueEquivSubst.v` | matches | the same, and Theorem 17, p. 21 | the structure along a substitution, a step toward Theorem 17's equations (3) |
| `theories/TypeTheory/GlueUnglueNat.v` | matches | the same, Definition 15, p. 20 | `unglue` as there; its naturality, which the source does not state, proved |
| `theories/TypeTheory/GlueFamPartial.v` | matches | the same | the partial element `t` of a glued pair |
| `theories/TypeTheory/KanCapRead.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 448, text, 2026-11-07 | `com^{1→0}_B` read back over `x` |
| `theories/TypeTheory/GlueWeakBase.v` | matches | the same | `h : HFiber(f, b)` as the pair of `t` and `ω`, named |
| `theories/TypeTheory/GlueInMor.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 15, p. 20, text | the restriction of glued elements and `unglue` where `φ` holds |
| `theories/TypeTheory/GlueWeak.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 448, text | `wglue (α ↦ h)(b)(β ↦ g)` as there |
| `theories/TypeTheory/GlueEquivCongr.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 16, pp. 20–21, text | the uniformity `eν f = eν(ρf, φf, bf, af, ωf)`, freed from the restricted element |
| `theories/TypeTheory/GlueEquivLift.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 449, text | `f_eq` under `α⟨s'/z⟩`, lifted to `Γ, φ` |
| `theories/TypeTheory/GlueEquivSieve.v` | differs, says so | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 16, pp. 20–21; Angiuli et al., MSCS 31(4) (2021), section 2.7, pp. 442–443, text | the extension `c` is the equivalence structure of Cohen et al.'s Definition 16, not `contr_extend_partial` of contractible fibres, as the header's two citations and note 255 say. The rest is a new absent row, Glue types and a univalent universe (c1b) |
| `theories/TypeTheory/GlueEquivFam.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 449, text | the two components of `c` |
| `theories/TypeTheory/GlueEquivLaws.v` | matches | the same, and `glue_to_fiber`, p. 448 | `c` restricted on `β` and `s = s'` |
| `theories/TypeTheory/GlueIcomProblem.v` | matches | the same, pp. 448–449 | `b'`, the filler at `s'`, taken as the composite itself (note 256) |
| `theories/TypeTheory/GlueIcom.v` | matches | the same, p. 449 | `icom := wglue (α⟨s'/z⟩ ↦ c) (b') [...]` as there |
| `theories/TypeTheory/GlueWeakAt.v` | matches | the same | uniformity, automatic in the source's internal language, proved |
| `theories/TypeTheory/GlueKan.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 17, p. 21 | `icom_G` as the total structure, from an equivalence structure as in Theorem 17 and `GlueEquivSieve`; uniformity proved, as the header says |
| `theories/TypeTheory/KanAdjustFill.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.7, p. 443, text | the face `β` is `∀z. φ` along the line, as the header says |
| `theories/TypeTheory/KanAdjust.v` | matches | the same | `adjust_com` and its agreement with `pcom` on `β` |
| `theories/TypeTheory/GlueRestrict.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 6.1, Figure 4, p. 13, text | `Glue [1_F ↦ (T, f)] A = T` read under `φ`, as the header says |
| `theories/TypeTheory/GlueAligned.v` | wrong result or page | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 449, text; Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorems 6.8, p. 19, and 6.13, p. 22, rendered, 2026-11-07 | the header is right; map row (c4b) cited Orton and Pitts's Theorem 6.8, the unaligned Glue structure, for the aligning step, which is their Theorem 6.13 (adapting composition structures along `∀(i : I). Φ`). The row now cites 6.13, and the section 17 hint lists it |
| `theories/TypeTheory/FibUniverse.v` | differs, says so | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 18, p. 21, text, 2026-11-07 | small types as codes, with codes `uf` in `U` as hypotheses, named (note 260); no absent row, as `PresheafUniverse` |
| `theories/TypeTheory/FibDecodeComp.v` | matches | the same, p. 21 | "likewise for the composition structure", which the source does not construct |
| `theories/TypeTheory/FibDecode.v` | matches | the same | `(El T)ρ = (Tρ) id_I` with its composition structure |
| `theories/TypeTheory/FibCode.v` | matches | the same | `⌜A⌝` and `El⌜A⌝ = A`, as a path |
| `theories/TypeTheory/FibCodeDecode.v` | matches | the same | `⌜El T⌝ = T`, as a path |
| `theories/TypeTheory/LineEnds.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, p. 15, text; Angiuli et al., MSCS 31(4) (2021), Definition 1, p. 431 | the product line `Γ, i : I ⊢ E` a special case of the lines here, as the header says |
| `theories/TypeTheory/CoeMap.v` | matches | the same | `f = λx : A. transpⁱ E x`, from any end to any end |
| `theories/TypeTheory/LineGenEl.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, p. 15, text |  |
| `theories/TypeTheory/CoePartial.v` | matches | the same | `u = λx : A. fillⁱ E [] x` for a partial `x`, as the header says |
| `theories/TypeTheory/KanFillValue.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Lemma 5.10, (5.15), p. 11, text, 2026-11-07 | filling stable under re-indexing, compared by values |
| `theories/TypeTheory/CoeExtendUniform.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, pp. 15–16, and Definition 16, p. 21, text | the uniformity of Definition 16 |
| `theories/TypeTheory/CoeFibreUniform.v` | matches | the same |  |
| `theories/TypeTheory/CoeEquivStr.v` | differs, says so | the same; section 5.3, Lemma 7, p. 13, text | coercion given an equivalence structure in the sense of Definition 16, as the header says, where section 7.1 proves `f` an equivalence with contractible fibres; the two are Lemma 7's two directions, now absent row (c1b) |
| `theories/TypeTheory/IdEquivStr.v` | differs, says so | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 16, p. 21 | `e'` an equivalence structure, not a proof that `λx.x` is an equivalence from contractible singletons, as the header says; the rest is row (c1b) |
| `theories/TypeTheory/CoeSameEnds.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | `e` agrees with `e'` under `r = r'`, by values rather than by transport, as the header says |
| `theories/TypeTheory/UnivPartial.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, p. 21, text | decoding over `y c, S` |
| `theories/TypeTheory/UnivCompType.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the types and base of the composite's Glue |
| `theories/TypeTheory/CpshMapJoin.v` | matches | the same | used there without being stated |
| `theories/TypeTheory/UnivCompMap.v` | matches | the same | `λx.coe^{z:r'→r} T(x)` on `α` and `λx.x` on `r = r'` as one map |
| `theories/TypeTheory/EquivStrSubst.v` | matches | the same | used there without being stated |
| `theories/TypeTheory/EquivStrSides.v` | matches | the same |  |
| `theories/TypeTheory/EquivStrJoin.v` | matches | the same | used there without being stated |
| `theories/TypeTheory/KanFillSubst.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Lemma 5.10, (5.15), p. 11, text |  |
| `theories/TypeTheory/EquivStrTransport.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text |  |
| `theories/TypeTheory/UnivCompStrs.v` | matches | the same | `(λx.coe, e)` and `(λx.x, e')` |
| `theories/TypeTheory/UnivCompEquiv.v` | matches | the same | "agrees with `e'` under `r = r'`" |
| `theories/TypeTheory/FibCodeSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, p. 21, text | "likewise for restrictions" |
| `theories/TypeTheory/UnivCompGlue.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the composite as Glue, its boundary equations as paths of codes, as the header says |
| `theories/TypeTheory/UnivCompCap.v` | matches | the same | the two boundary equations of a composition structure on `U` |
| `theories/TypeTheory/KanAdjustSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.7, p. 443, text | commutation with substitution, implicit there, proved |
| `theories/TypeTheory/GlueDataSubst.v` | wrong result or page | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, equations (3), p. 20, and Theorem 17, p. 21, text | the composition structure's stability under substitution is Theorem 17, p. 21, which asks equations (3), p. 20, of it; the header cited (3) alone. Header, ledger note and map row now cite Theorem 17 |
| `theories/TypeTheory/GlueWeakSubst.v` | wrong result or page | the same | the same |
| `theories/TypeTheory/GlueValueSubst.v` | wrong result or page | the same | the same |
| `theories/TypeTheory/GlueKanSubst.v` | wrong result or page | the same | the same; map rows (d5f2b1)–(d5f2b2b) also now cite Theorem 17 |
| `theories/TypeTheory/GlueAlignedSubst.v` | matches | the same | equations (3) and Theorem 17 both cited |
| `theories/TypeTheory/UnivCompTypeSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | "implicitly closed under substitution for the 'shape' context", on p. 428 |
| `theories/TypeTheory/UnivCompMapSubst.v` | matches | the same |  |
| `theories/TypeTheory/KanCase.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, proof of Theorem 7.3, p. 24, text, 2026-11-07 | `C` by cases on the side of a line, for any side, as the header says; a natural line lies on one side without ax1 |
| `theories/TypeTheory/KanCaseSubst.v` | matches | the same | `(C, γ)[⟨id, 0, ∗⟩] = (A, α)` for any map onto one side |
| `theories/TypeTheory/IntervalSides.v` | matches | the same | `C` and `γ` and their ends |
| `theories/TypeTheory/CaseMap.v` | matches | the same | `f'` by cases |
| `theories/TypeTheory/CaseEquivStr.v` | overstated, reworded | the same; Definition 6.7, p. 19, rendered; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 16, pp. 20–21 | Orton and Pitts's `eq` and `idEq` prove `Equiv`, contractible fibres; the file combines equivalence structures, which the header did not say. Header and ledger note 298 now name it; the bridge is absent row (c1b) |
| `theories/TypeTheory/IntervalSidesMap.v` | overstated, reworded | the same | the same, for `eq'` |
| `theories/TypeTheory/IntervalGlue.v` | overstated, reworded | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 7.3, pp. 23–24, and Definition 6.7, p. 19, text | Theorem 7.3 takes `e : Equiv f`; `line_ty` takes an equivalence structure `E`, unnamed. Header, ledger note 299 and map row (e4) now name it; the theorem as stated is absent row (f1b) |
| `theories/TypeTheory/UaLine.v` | overstated, reworded | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, p. 21 | the same, for `equivToPath` as a code; ledger note 300 |
| `theories/TypeTheory/UaCoerce.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 7.4, p. 25, text | `coerce (P, ρ) x a = ρ 0 ⟨x, id⟩ ⊥ elim∅ a`, for the line of IntervalGlue |
| `theories/TypeTheory/UaCoercePath.v` | overstated, reworded | the same; Definition 6.7, p. 19 | the path `f ∼ coerce` as a map over `Γ × I`, by another proof, as the header says; but for an equivalence structure `E` where Theorem 7.4 takes `eq : Equiv f`, unnamed. Header, ledger note 302 and map row (e6b) now name it |
| `theories/TypeTheory/UaPath.v` | overstated, reworded | the same | pointwise, in the path type over `Γ.A`, as the header says; `E` a structure, unnamed, now named in the header, ledger note 303 and map row (f1). Both remainders are absent row (f1b) |
| `theories/TypeTheory/UnglueEquivSieve.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, proof of Theorem 9, p. 16, rendered, 2026-11-07 | `t` and `β` from Lemma 7 on `φ`, for a path `ω` that need not be constant |
| `theories/TypeTheory/UnglueEquivFam.v` | matches | the same | `t` and `β` as families over `x` |
| `theories/TypeTheory/UnglueEquivLaws.v` | matches | the same | `t : T [ψ ↦ b]` and `β : Path A u (f t) [ψ ↦ α]`, paths reversed, as the header says |
| `theories/TypeTheory/UnglueEquivFill.v` | matches | the same | the header quoted `α̃ = Comp^i A …`, the LaTeX macro's name; the page prints `fill^i`, now quoted, as in ledger note 306 |
| `theories/TypeTheory/UnglueEquivGlue.v` | matches | the same | `b̃ = glue [φ ↦ t] ã`; the quotation of `α̃` fixed as in `UnglueEquivFill` |
| `theories/TypeTheory/UnglueEquivUniform.v` | matches | the same | stability of judgements in `Γ` as uniformity |
| `theories/TypeTheory/UnglueEquiv.v` | differs, says so | the same; section 5.3, Lemma 7, p. 13 | `unglue` given an equivalence structure, "in the form of their Lemma 7", as the header says, where Theorem 9 states an equivalence; the rest is absent row (c1b) |
| `theories/TypeTheory/UnglueRestrict.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, p. 16, rendered | "unglue extends f", as a path of maps over a path of types, as the header says |
| `theories/TypeTheory/UnglueEquivExtends.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Appendix B, p. 32, footnote 11, text | the proof of Theorem 9 extends `f.2`, pointwise |
| `theories/TypeTheory/UnglueEquivRestrict.v` | matches | the same | the same, as one path of structures |
| `theories/TypeTheory/UnglueSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, equation (3) and the definition of `unglue(φ, w)`, p. 20, text | `unglue` along `σ`; (3) is cited for the types, not a composition structure |
| `theories/TypeTheory/UnglueEquivFamSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, proof of Theorem 9, p. 16, rendered | `t` and `β` stable under substitution, by values |
| `theories/TypeTheory/UnglueEquivFillSubst.v` | matches | the same | `ã`, `b̃` and `α̃` stable under substitution, by values |
| `theories/TypeTheory/UnglueEquivSubst.v` | matches | the same | Theorem 9's structure stable under substitution |
| `theories/TypeTheory/CoeExtDecode.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text, 2026-11-07 | "implicitly closed under substitution for the 'shape' context", for coercion's extension in decoded types, by values |
| `theories/TypeTheory/CoeFibPathDecode.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, pp. 15–16, text | the same, for the fibre path |
| `theories/TypeTheory/UpartCoeSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428, text | the same, along a map of cubes |
| `theories/TypeTheory/UnivStrLSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | `(λx.coe, e)` along a map of cubes |
| `theories/TypeTheory/IdDecodePush.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428, text | the identity's fill and extension, pushed |
| `theories/TypeTheory/UnivStrRSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | `(λx.x, e')` along a map of cubes |
| `theories/TypeTheory/UnivEquivStrSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the joined structure along a map of cubes |
| `theories/TypeTheory/UnivGlueEqvSubst.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definitions 16 and 18, pp. 20–21, text | the quoted uniformity and "simply substitution along y f" as on the page |
| `theories/TypeTheory/GlueAlignedPath.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 17 and Definition 18, p. 21, text | Theorem 17 cited for the stability of Glue's composition structure, as batch 50 asked |
| `theories/TypeTheory/UnivCodeSubst.v` | matches | the same; Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450 | the composite's code along `h` |
| `theories/TypeTheory/UnivKan.v` | wrong result or page | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21, text; Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450; Licata, Orton, Pitts and Spitters, FSCD 2018, LIPIcs 108, Theorems 3.1, p. 22:7, and 5.2, p. 22:11, and section 6, p. 22:13, text; Orton and Pitts, arXiv 1712.04864v4, Theorem 8.4, p. 28, text | the header and ledger note 291 are right; map row (d5f3e) also cited Licata et al.'s Theorems 3.1 (no internal universe) and 5.2 (a universe from a tiny interval) and Orton and Pitts's Theorem 8.4 (ax9 for `Ω_dec`), none a Kan structure on the universe. The row now cites Cohen et al. and Angiuli et al.; Licata et al.'s section 6, (b), leaves the fibrancy of their universe open |
| `theories/TypeTheory/UnivCompTypeVal.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 18, p. 21; Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the decoded data by values |
| `theories/TypeTheory/UnivCompMapVal.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | `λx.coe` on `α` and `λx.x` on `r = r'`, by values |
| `theories/TypeTheory/UnivStrLVal.v` | matches | the same | `(λx.coe, e)` by values |
| `theories/TypeTheory/UnivStrRVal.v` | matches | the same | `(λx.x, e')` by values |
| `theories/TypeTheory/UnivEquivStrVal.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21 | the joined structure by values |
| `theories/TypeTheory/UnivKanSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21, after Definition 18, text | "so that U ∈ FTy(Γ)"; its stability under substitution, implicit there, proved, as the header says |
| `theories/TypeTheory/IntervalCof.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, proof of Theorem 7.3 and (7.3), p. 24, text | `Φ` and the side of a line, without ax1 and ax2, as the header says |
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
| `theories/Combinatorics/GraphPaths.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/GraphPaths.v`, lines 1-25 and the declaration list | `gpaths_of_length` and `IsSymmetric` as upstream; `gpaths_of_length_concat` an original addition, as the header says |
| `theories/Complexity/ScottEncoding.v` | matches | the same paper, p. 3, rendered 2026-11-07, `true := λxy.x`; Gäher and Kunze, ITP 2021, p. 5, rendered 2026-11-07 | the Scott encodings of strings are written out here, as ledger note 100 says neither paper does |
| `theories/Complexity/LComputable.v` | differs, says so | Forster, Kunze and Roth, p. 3, rendered | no space bound, the program an abstraction, a given size: named in the header, the docstring and ledger note 100. The space bound is absent row (b2) |
| `theories/Complexity/ComplexityClasses.v` | overstated, reworded | Gäher and Kunze, section 3, Definitions 1-4, p. 5, and 5 and Lemma 7.3, p. 6, rendered | Definition 4's certificates are L-terms, the file's bit strings, and neither the header, the docstring nor ledger note 101 said so. They do now; the general form is absent row (a2) |
| `theories/Complexity/NPHardness.v` | differs, says so | the same, Definition 6 and Lemma 7.1-7.2, p. 6, rendered | over bit strings, named in ledger note 102 and now in the header; the general form is absent row (a2) |
| `theories/Logic/Syntax.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definitions 1-2, pp. 4-5, text, 2026-11-07 | scoped where theirs is unscoped, named; the substitution laws are original |
| `theories/Logic/ContextIncl.v` | matches | none | cites no work |
| `theories/Logic/Fragments.v` | matches | none | cites no work |
| `theories/Logic/NaturalDeduction.v` | differs, says so | the same, Definition 90, p. 37, text, Definition 91, p. 38, rendered, the quantifier rules and Lemma 3, p. 5, text | one inductive with a mode for their two systems, and scoped formulas, named |
| `theories/Logic/SequentG3.v` | differs, says so | Pfenning, 15-317 Lecture 9 (3 October 2017), the summary, p. L9.9, and Lecture 10 (5 October 2017), Theorem 4, p. L10.9, text | identity on atoms only and `⊤` as `⊥ → ⊥`, named; the quantifier rules are original, as the header says |
| `theories/Logic/G3Structural.v` | overstated, reworded | Pfenning, Lecture 9, Theorems 4-5, p. L9.7, rendered 2026-11-07 | the theorems say "with a structurally identical deduction"; `g3i_weaken` and `g3i_contract` give derivability only, and the header cited them unqualified. It says so now; the structural form is absent row (a2) |
| `theories/Logic/CutAdmissible.v` | differs, says so | Pfenning, Lecture 10, Theorems 1 and 2, pp. L10.2 and L10.6, text | first-order where the notes are propositional, and no derivation height, named |
| `theories/Logic/G3Properties.v` | differs, says so | Pfenning, Lecture 9, section 3 and Theorems 1-3, p. L9.6, text | Theorem 3's "for arbitrary A" at an atom, and the existence property original, named |
| `theories/Logic/NormalDeduction.v` | differs, says so | the same, section 2, pp. L9.2-L9.5, and footnote 1, p. L9.5, text | `↓↑` only at atoms, the footnote's stricter version, named; the quantifier rules are original |
| `theories/Logic/NormalForm.v` | matches | the same, section 2, pp. L9.2-L9.5, text | the notes read the correspondence off the rules; the proofs both ways are original, as the header says |
| `theories/Logic/ClassicalG3.v` | differs, says so | the same, section 5, p. L9.10, text | the notes' one paragraph written out, identity at atoms, named |
| `theories/Logic/ClassicalCut.v` | matches | the same, section 5, p. L9.10, and Lecture 10, Theorem 1, p. L10.2, text | the notes state no classical cut; the statement and proof are original, as the header says |
| `theories/Logic/ClassicalNd.v` | matches | the same, section 5, p. L9.10, text, and Lecture 10, Theorem 2, p. L10.6, text | the notes state no translation; both are original, as the header says |
| `theories/Logic/KripkeModel.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 43, p. 17, text, 2026-11-07 | one domain and `∀` at the same world, named; the fragment added to the header |
| `theories/Logic/KripkeSound.v` | differs, says so | the same, Definition 43, Fact 44, p. 17, text | the whole language over expanding domains, named; the header now says the paper's exploding is `K ⊩ ⊥ → φ` and that it gives no countermodel |
| `theories/Logic/UniversalModel.v` | overstated, reworded | the same, Definition 46, p. 18, text, Corollary 48, p. 19, rendered | proves only that the model is exploding; the equivalence is the new absent row Kripke semantics (b2) |
| `theories/Logic/KripkeComplete.v` | overstated, reworded | the same, Lemma 47, p. 18, text, Fact 49, Lemma 50, p. 19, rendered | cited Fact 49 whole; proves (1) only, the header now says so; (2) is in Kripke semantics (b2); Lemma 50's form named |
| `theories/Logic/HenkinSig.v` | differs, says so | the same, proof of Lemma 11, p. 8, rendered, p. 9, text | constants for the paper's fresh variables, named; the proof's pages corrected to 8-9 |
| `theories/Logic/HenkinNd.v` | differs, says so | the same, Lemma 11, step b, p. 8, rendered | constants and `ϕ⊥ := ⊥`, named |
| `theories/Logic/FormEnum.v` | overstated, reworded | the same, Fact 6, p. 6, and proof of Lemma 11, p. 8, rendered | p. 6 has no statement for an enumerable signature; the file proves part of Fact 6, now named, over merely countable symbols; the rest is in `FormDec` and `NdEnum` |
| `theories/Logic/HenkinEnum.v` | differs, says so | the same, proof of Lemma 11, p. 8, rendered | quoted exactly; constants, named, and the whole language in scope 1 for `F*`, added to the header |
| `theories/Logic/ProductLambda.v` | differs, says so | Abramsky and Tzevelekos, arXiv 1102.1313v1, Definition 89 and Table 1.5, p. 63, text, 2026-11-08 | `⊤` added and de Bruijn lists for contexts, named |
| `theories/Logic/ProductLambdaSubst.v` | wrong result or page | the same, Table 1.5, p. 63, text, Exercise 91, pp. 63-64, p. 64 rendered | Exercise 91's rules are on p. 64; corrected |
| `theories/Logic/ProductInterp.v` | differs, says so | the same, Definition 96, p. 67, Proposition 97, Definition 98, Proposition 99, pp. 68-69, text | the empty context and the unit type, named; the file's substitution goes between any two contexts, as the ledger says |
| `theories/Logic/ProductSound.v` | differs, says so | the same, pp. 68 and 70, text | the unit η added with `⊤`, named |
| `theories/Logic/ProductTermModel.v` | differs, says so | the same, Definition 102, Propositions 103-105, pp. 71-72, text | `⊤` as the terminal object for the paper's extra `1`, named |
| `theories/Logic/ProductComplete.v` | differs, says so | the same, p. 72, text | the header now says the paper's equivalence is read in the term model and the theorems quantify over every category; the term-model statement is the new absent row Proofs as morphisms (d2b) |
| `theories/Logic/ProductHeyting.v` | differs, says so | the same, the example after Definition 78, p. 55, text | Heyting algebras for the paper's Boolean algebras, named |
| `theories/Logic/Subobject.v` | overstated, reworded | UniMath at `5ed6c6b7`, `CategoryTheory/Subobjects.v`, lines 57-106, 179-200; Jacobs, *Categorical Logic and Type Theory* (1999), pp. 43, 184, rendered, 2026-11-08 | header credited `make_z_iso_in_Subobjectscategory`, which goes from an isomorphism of domains to one of subobjects; `sub_equiv_iso` goes the other way, now said; new absent row Subobjects and regular logic (a2) |
| `theories/Logic/SubobjectPullback.v` | differs, says so | UniMath as above, lines 86, 300-314; Jacobs pp. 43, 81, rendered | quoted exactly; preorder for the quotient, named |
| `theories/Logic/SubobjectImage.v` | differs, says so | Jacobs, Definition 4.4.2 (i), p. 257, Example 4.4.3, p. 258, rendered | quoted exactly; images chosen, added to the header |
| `theories/Logic/SubobjectExists.v` | differs, says so | the same, Observation 4.4.1, p. 256, Theorem 4.4.4, proof of (i) ⇒ (iii), pp. 258-259, rendered | quoted exactly; the monic case needs images here; Observation 4.4.1 without images is the new absent row (b1b) |
| `theories/Logic/SubobjectStable.v` | differs, says so | the same, Definition 4.4.2 (ii), p. 257, Theorem 4.4.4's proof, pp. 258-259, rendered | quoted exactly; chosen pullbacks and the direct Frobenius, named |
| `theories/Logic/RegularCategory.v` | overstated, reworded | the same, Definition 4.4.2 (iii), p. 257, Theorem 4.4.4 and proof, pp. 258-259, rendered | header cited (i) ⇔ (iii); the file has (i) ⇒ (iii) and the stability step of (iii) ⇒ (i), with images a hypothesis, and the book builds them from the adjoints; the rest is the new absent row (b2a2) |
| `theories/Categories/Coequalizer.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Limits/Coequalizers.v`, lines 25-37, 116-141, 2026-11-08 | the equation as part of `IsCoequalizer` rather than a parameter, added to the header; `IsCoequalizer` is otherwise upstream's |
| `theories/Logic/RegularEpi.v` | differs, says so | UniMath as above, `RegularAndExact/RegularEpi.v`, lines 34-40, 120, 193-200, `RegularEpiFacts.v`, line 219 | the regular epi on the other side of the chosen pullback, added; the rest named already |
| `theories/Logic/RegularImage.v` | wrong result or page | UniMath as above, `RegularCategory.v`, lines 347-371, 467-493; Jacobs, Definition 4.4.2, p. 257, rendered | header named `regular_epi_mono_factorization`, which upstream does not declare; corrected to `regular_category_epi_mono_factorization`; page `pp. 257` corrected to `p. 257` |
| `theories/Logic/KernelPair.v` | differs, says so | UniMath as above, `RegularCategory.v`, lines 109-135, 307-330 | the stability hypothesis on chosen pullbacks only, named |
| `theories/Logic/KernelPairImage.v` | wrong result or page | the same, lines 43-49, 61-72, 345-371, 439 | header named `regular_epi_mono_factorization`, which upstream does not declare; corrected to `regular_epi_mono_factorization_image` |
| `theories/Logic/RegularSyntax.v` | differs, says so | Butz, BRICS LS-98-2 (1998), section 3, (T1)-(F4), p. 12, rendered, 2026-11-08 | single-sorted, no constants, no names for variables, named; the many-sorted language is the new absent row (c1b) |
| `theories/Logic/RegularCalculus.v` | differs, says so | the same, section 4, rules 1.1-3.5, pp. 19-20, rendered; Lemma 4.2, p. 22, text | contexts as scopes and `rd_frob` named; ledger note 32 said Frobenius was not among the rules, stale since `rd_frob` was added; corrected |
| `theories/Logic/FinitePowers.v` | differs, says so | Butz, BRICS LS-98-2 (1998), Remark 3.1, p. 12, rendered, 2026-11-08 | products bracketed from the left as he has them; chosen pullbacks for chosen products, named already |
| `theories/Logic/ExtensionSquare.v` | differs, says so | the same, Lemma 2.9, p. 10, proof of Lemma 3.3, pp. 14-15, rendered | Butz's square has `h` a projection, added; the map from the chosen pullback, named already |
| `theories/Logic/TermInterp.v` | wrong result or page | the same, (T1)-(T3), p. 13, Lemmas 3.3, p. 14, and 3.4, p. 15, rendered | "the term case of Lemma 3.4 (pp. 14-15)" corrected to the term cases of Lemmas 3.3 (p. 14) and 3.4 (p. 15); one sort and constants named |
| `theories/Logic/RegularSemantics.v` | wrong result or page | the same, (T1)-(F4), p. 13, Lemmas 3.3-3.4 and proofs, pp. 14-16, rendered | Lemma 3.4's proof ends on p. 16, corrected from pp. 14-15; one sort, constants and the substitutability condition named; the many-sorted interpretation is the new absent row (c3b) |
| `theories/Logic/RegularSoundness.v` | differs, says so | the same, Lemma 4.1 and proof, pp. 20-21, rendered | misprint and equaliser named already; one sort, axioms with a scope and the extra rule `rd_frob` added |
| `theories/Logic/RegularDerived.v` | differs, says so | the same, Lemma 4.2, p. 22, rendered; Jacobs (1999), Fig. 4.1, p. 225, rendered | clause (i) for a block in Butz, one variable here, and `rd_frob` from Jacobs's side context `Ξ`, added |
| `theories/Hierarchy/FinBlocks.v` | matches | none | cites no work |
| `theories/Logic/RegularBlock.v` | differs, says so | Butz, BRICS LS-98-2 (1998), section 6, pp. 26-27, rendered, 2026-11-08 | one variable at a time, named already |
| `theories/Logic/RegularFunctional.v` | differs, says so | the same, p. 26, rendered | quoted exactly; data in a record and `ȳ₂` innermost, named already |
| `theories/Logic/RegularCompose.v` | differs, says so | the same, p. 26, rendered | the printed composite has `x̄` and `ȳ` exchanged, in the ledger's note and now in the header |
| `theories/Logic/RegularLaws.v` | wrong result or page | the same, p. 26, rendered | the sentence quoted is on p. 26; `pp. 26-27` corrected |
| `theories/Logic/RegularSynCat.v` | differs, says so | the same, pp. 26-27, rendered | objects kept as formulas named already; the remark on p. 27 and the context a length added; the quotient of objects is the new absent row (d2c2) |
| `theories/Logic/RegularTerminal.v` | matches | the same, Lemma 6.1 (i) and proof, pp. 26-27, rendered | both quotations exact |
| `theories/Logic/RegularProduct.v` | differs, says so | the same, Lemma 6.1 (ii) and proof, pp. 27-28, rendered | `π₁` and `μ` exact; uniqueness by another route, named already |
| `theories/Logic/RegularPullback.v` | differs, says so | Butz, BRICS LS-98-2 (1998), Lemma 6.1 (iv), p. 27, the remark closing its proof, p. 28, and Exercise E.2, p. 33, rendered, 2026-11-08 | mere derivations named already; "leaves the proof to the reader" replaced: he says it follows from products and equalisers, and this proof is direct |
| `theories/Logic/RegularEqualizer.v` | differs, says so | the same, Lemma 6.1 (iii), p. 27, and Exercise E.10, pp. 28, 33, rendered | he prints `ε` with `γ` twice; read with `γ'` second, now named in the header, ledger row and note 36 |
| `theories/Logic/RegularMonic.v` | differs, says so | the same, Lemma 6.2 (i), (iii), p. 28, and Exercise E.11, p. 33, rendered | mere derivation named already; his (iii) printed as "monomorphism iff" now named as read: an arrow iff `p ⊢ q`, then monic |
| `theories/Logic/RegularCover.v` | matches | the same, Lemma 6.2 (ii), p. 28, and Exercise E.11, p. 33, rendered | derivations for the exercise; Exercise E.11 now named |
| `theories/Logic/RegularCoverEpi.v` | differs, says so | the same | mere derivation named already; Exercise E.11 now named |
| `theories/Logic/RegularPbStable.v` | differs, says so | Butz, BRICS LS-98-2 (1998), Proposition 6.3 and proof, p. 29, rendered, 2026-11-08 | every pullback square and the elimination order named already; `φ` and `γ` exchanged from his, now named |
| `theories/Logic/RegularMere.v` | matches | none | cites no work |
| `theories/Logic/RegularSynRegular.v` | differs, says so | the same, Proposition 6.3, p. 29, Definition 2.2, p. 3, and the Prologue, p. 1, rendered | a property with a choice as hypothesis named already; factorisations in place of Definition 2.2's coequalisers of kernel pairs now named; the coequalisers are the new absent row (d4c) |
| `theories/Logic/RegularTuples.v` | differs, says so | the same, section 6, p. 29, rendered | `{x \| ⊤}` for `{x \| x = x}` named already |
| `theories/Logic/RegularGenericPower.v` | differs, says so | the same | chosen products replaced by a comparison, named already |
| `theories/Logic/RegularGeneric.v` | differs, says so | the same, and Exercise E.12, p. 34, rendered | structure over any regular structure named already; constants as arity 0 and Exercise E.12 now named |
| `theories/Logic/RegularInclFactor.v` | matches | the same | quotation exact; "an easy induction" exact |
| `theories/Logic/RegularGenericForm.v` | differs, says so | the same | equality as factoring the same arrows named already |
| `theories/Logic/RegularGenericExists.v` | differs, says so | the same | equality in the preorder of subobjects named already |
| `theories/Logic/RegularCompleteness.v` | differs, says so | the same, Proposition 6.4 and the paragraph before it, p. 30, rendered | the regular structure on R(T) a hypothesis and the derivation merely, named already; the unconditional form is the new absent row (d5e) |
| `theories/Logic/CoherentCategory.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), Definition 4.5.1, Theorem 4.5.3 and proof, pp. 266-267, rendered, 2026-11-08 | chosen joins in a preorder and the first half of the proof named already; the unproved converse now named and the new absent row (e1d) |
| `theories/Logic/HSetCoherent.v` | differs, says so | the same, Lemma 4.5.2, p. 266, and Example 4.5.6 (i), p. 268, rendered | truncated union named already; Lemma 4.5.2 only for sets and no Boolean argument now named; the general lemma is the new absent row (e1c) |
| `theories/Logic/CoherentSyntax.v` | differs, says so | the same, pp. 223 and 227, rendered | quotation exact; one sort and scopes named already; the many-typed language is the new absent row (e2d) |
| `theories/Logic/CoherentCalculus.v` | differs, says so | the same, Fig. 4.1, p. 225, rendered | one formula each side and `cd_distr` for Fig. 4.1's context `Θ` named already |
| `theories/Logic/CoherentSemantics.v` | differs, says so | the same, Theorem 4.5.3 and proof, pp. 266-267, rendered; section 4.3's heading, p. 246, text; Butz as for `Logic/RegularSemantics` | the theorem states only the fibred structure; that it does not mention formulas, and section 4.3's functorial interpretation, now named |
| `theories/Logic/CoherentSoundness.v` | differs, says so | the same, Theorem 4.5.3 and proof; Butz as for `Logic/RegularSoundness` | the sources prove ingredients only, Butz's soundness regular and Jacobs's theorem the structure, named already |
| `theories/Logic/HeytingCategory.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), Definition 4.5.4, Theorem 4.5.5 and proof, pp. 267-268, rendered, 2026-11-08 | chosen `Π_u` in a preorder and Beck-Chevalley by the transposed square named already; the unproved converse now named and the new absent row (e3f) |
| `theories/Logic/HSetHeyting.v` | differs, says so | the same, Example 4.5.6 (i), p. 268, rendered | quotation of `Π` exact; `∀_u` along any function named already |
| `theories/Logic/FirstOrderSyntax.v` | differs, says so | the same, pp. 223 and 225, rendered; p. 224, text | one sort and scopes named already; Jacobs's `¬φ` is defined as `φ ⊃ ⊥` (p. 224), so no connective is lost; the many-typed language is the new absent row (e3g) |
| `theories/Logic/FirstOrderCalculus.v` | differs, says so | the same, Fig. 4.1, p. 225, and Lemma 4.1.8, p. 230, rendered | `[∀]`-mate quotation exact; one formula each side named already |
| `theories/Logic/FirstOrderSemantics.v` | differs, says so | the same, Theorem 4.5.5 and proof, pp. 267-268, rendered; section 4.3's heading, p. 246, text | the theorem states only the fibred structure; that it does not mention formulas, and section 4.3's functorial interpretation, now named |
| `theories/Logic/FirstOrderSoundness.v` | differs, says so | the same, Lemma 4.3.3, p. 249, Definition 4.3.2, p. 249, rendered | Lemma 4.3.3 is for a model that is a morphism of fibrations and has no proof, now named; the structure model and the induction named |
| `theories/Logic/HeytingPreorder.v` | matches | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), Definition 4.2.1, p. 233, rendered, 2026-11-08 | finite products, coproducts and exponents in each preorder fibre |
| `theories/Logic/Hyperdoctrine.v` | differs, says so | the same, Definition 4.2.1 (iii), p. 233, Definition 1.9.1, pp. 94-95, Definition 3.4.1, pp. 190-191, rendered | indexed form, chosen products, derived Frobenius and halves of each law named already; no terminal object now named and the Beck-Chevalley definitions cited; the remainder is the new absent row (a2) |
| `theories/Logic/HyperdoctrineLaws.v` | differs, says so | the same, Definition 4.2.1, p. 233, Lemma 1.9.12, p. 102, rendered; Exercise 3.4.2 (i), p. 199, text | the derivation of Frobenius from exponents is Jacobs's own Lemma 1.9.12, credited only to UniMath before, now cited; that it is the half of an isomorphism now named |
| `theories/Logic/PowersetHyperdoctrine.v` | differs, says so | the same, Example 4.2.3, pp. 235-236, rendered | quotations exact; `HProp`-valued fibres named already; the base, which Jacobs takes to be the sorts of a model, now named in the header; the model's fibration is the new absent row (b2) |
| `theories/Logic/SubobjectHyperdoctrine.v` | differs, says so | the same, Theorem 4.4.4, p. 258, Theorem 4.5.5 and proof, pp. 267-268, rendered | chosen binary products and the form of equality named already; only the first half of the proof, and the unproved converse, now named; the converse is row (e3f) |
| `theories/Logic/HyperdoctrineSemantics.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), section 4.3, pp. 246-248, Notation 3.4.2, p. 191, rendered, 2026-11-08 | one sort and equality over the terminal object named already; the interpretation of `⊥`, `∨`, `⊃`, `∀` is on p. 248, now cited |
| `theories/Logic/HyperdoctrineSoundness.v` | differs, says so | the same, Lemma 4.3.3 and Definition 4.3.2, p. 249, rendered | Lemma 4.3.3 is for a model that is a morphism of fibrations and has no proof, now named in the header; the morphism form is the new absent row (d3) |
| `theories/Logic/FamilyHyperdoctrine.v` | differs, says so | the same, Example 4.2.5, pp. 239-240, Example 3.4.4 (iii), p. 194, rendered | a complete Heyting algebra with `inf` for a frame named already; equality as a join over paths, where Jacobs splits on `j = j'`, now named in the header |
| `theories/Logic/Tripos.v` | differs, says so | Hyland, Johnstone and Pitts, "Tripos theory", Math. Proc. Camb. Phil. Soc. 88 (1980), Definition 1.2 and Remark 1.3 (ii), p. 207, rendered, 2026-11-08, from the authors' copy | power objects as the definition, the base and the variable last named already; Definition 1.2's quantifiers along every map and Beck along every pullback now named, the remainder is the new absent row (f2); Pitts (2002) not read, named already |
| `theories/Logic/GenericPredicate.v` | differs, says so | the same, Definition 1.2 (iii) and Remark 1.3 (ii), p. 207, rendered | code chosen as there, quotation of `∈_I` exact; the base and the exponentials named already |
| `theories/Logic/SetTripos.v` | differs, says so | the same, Example 1.6 (i), pp. 210-211, rendered | locale as a set-valued complete Heyting algebra and univalence for `HProp` named already; quantifiers only along projections now named |
| `theories/Logic/PartialSetoid.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PERs.v`, lines 1-34, 61-87, 107-114, 163-172, 338-364, 575-587, 622-626, 706-720, 2026-11-08; `Hyperdoctrine.v`, lines 76-100 | axioms at generic elements, relations as predicates, `hd_eqm` for equality, Pitts unread, all named already; UniMath's base (terminal object and binary products) and poset fibres now named |
| `theories/Logic/PartialSetoidMorphism.v` | differs, says so | the same, `PERMorphisms.v`, lines 1-40, 55-132 | the five laws, in order; internal language for reindexing named; Pitts and van Oosten unread named; no remainder |
| `theories/Logic/PartialSetoidCompose.v` | differs, says so | the same, `PERCategory.v`, lines 51-57, 178-183 | the identity and composite formulas as upstream's; laws at every context and originals named |
| `theories/Logic/PartialSetoidCategory.v` | differs, says so | the same, `PERCategory.v`, lines 1-32, 399-419 | hom-sets as a quotient of morphisms, with preorder fibres for posets, and one inclusion per law, named already |
| `theories/Logic/PartialSetoidTerminal.v` | differs, says so | the same, `PERTerminal.v`, lines 32-37, 136-140, 168-173 | the formula as upstream's; uniqueness as one inclusion named already; ledger note 87's "not ported" for section 4 stale, corrected to row (g2e1) |
| `theories/Logic/PartialSetoidProduct.v` | differs, says so | the same, `PERBinProducts.v`, lines 1-30, 71-76, 223-228, 383-388, 539-544, 676-677 | formulas as upstream's; equations as one inclusion and eta for uniqueness named already; header and ledger note 88's "not ported" for section 6 stale, corrected to `Logic/PartialSetoidConstant` |
| `theories/Logic/PartialSetoidEqualizer.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PEREqualizers.v`, lines 1-20, 46-53, 278-282, 534-538, 2026-11-08 | the narrowed relation reindexed from a predicate on `X`, one inclusion per equation and `Univalence` for the universal property, named already |
| `theories/Logic/PartialSetoidConstant.v` | differs, says so | the same, `PERConstantObjects.v`, lines 1-20, 31-36 | the graph `t(x) = y` as upstream's; functor laws as one inclusion, and the comparison as `ps_iso_of_le` for upstream's explicit inverse, named already |
| `theories/Logic/PartialSetoidFormula.v` | differs, says so | the same, `PERMonomorphisms.v`, lines 74-80, 222-228, 423-432 | restriction of `eq_partial_setoid A` for upstream's direct formula and the morphism from an entailment without `φ(y)`, named already, quotation of the form exact; ledger note 91's "left to" stale, corrected |
| `theories/Logic/PartialSetoidPoint.v` | differs, says so | the same, lines 767-768, 1345-1362, 1420-1431 | point relation as upstream's `ζ`; no displayed functors, `ps_formula_ff` on hom-sets, truncation of `ps_mono_eq` for upstream's untruncated conclusion and `Univalence`, named already; ledger note 92's "left to" stale, corrected |
| `theories/Logic/PartialSetoidMonoFormula.v` | differs, says so | the same, lines 1-48, 740-752, 1178-1182, 1325-1341 | image, map and converse formulas as upstream's; displayed isomorphism as an `Iso` with its triangle, inverse laws proved for upstream's local propositionality, propositional order assumed as in UniMath, named already |
| `theories/Logic/HyperdoctrineIff.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/FirstOrderHyperdoctrine.v`, lines 1531-1625, 2026-11-08 | original, as the header says; the six upstream names exist and each law is upstream's as an inequality in the fibre |
| `theories/Logic/PartialSetoidOmega.v` | differs, says so | the same, `PartialEqRels/PERSubobjectClassifier.v`, lines 1-48, 71-78, 113-135, 180-262; `GenericPredicate.v`, lines 142-153 | relation and truth formula as upstream's; any predicate for `Prf`, generic only for truth, named already; ledger note 94 said UniMath reindexes the code of `⊤` from the terminal object, but it is taken at the law's context, corrected; "left to" stale, corrected |
| `theories/Logic/PartialSetoidCharacteristic.v` | differs, says so | the same, `PERSubobjectClassifier.v`, lines 272-290, 450-478 | formula as upstream's; any morphism for upstream's monic, checked (`Hφ` first used at line 696), and the square by one inclusion, named already; ledger note 95's "left to" stale, corrected |
| `theories/Logic/PartialSetoidCharPullback.v` | differs, says so | the same, lines 540-561, 696-734, 778-792, 893-925, 983, 995-1013 | gap relation as upstream's up to the order of the meet, read as a composite; one inclusion per equation and `Univalence` with propositional entailment, named already |
| `theories/Logic/PartialSetoidClassifier.v` | differs, says so | the same, lines 1016-1045, 1228-1245, 1391-1415 | test object and point as upstream's, at every context; one inclusion for upstream's two, `Univalence` and propositional entailment, named already |
| `theories/Logic/PartialSetoidFunRel.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/ExponentialPER.v`, lines 1-46, 62-112, 2026-11-08 | five laws as upstream's, each quantified once over a product with one meet of hypotheses, named already; van Oosten's Theorem 2.2.1 through UniMath's citation, as the header says, the book unread |
| `theories/Logic/PartialSetoidExpPer.v` | differs, says so | the same, lines 373-380, 482-492, 662-669, 722, 731, 788 | pointwise equality and relation as upstream's, one quantifier over `X × Y`, named already |
| `theories/Logic/PartialSetoidExpEval.v` | differs, says so | the same, `ExponentialEval.v`, lines 37-49, 212 | formula as upstream's; laws at every context for the internal language, named already |
| `theories/Logic/PartialSetoidLamImage.v` | differs, says so | the same, `ExponentialLam.v`, lines 302-352 | image formula over `Z × (X × Y)` for `(X × Y) × (1 × Z)`, two inclusions for the equation of formulas, every term for the variable, named already |
| `theories/Logic/PartialSetoidLam.v` | wrong result or page | the same, lines 51-80, 185, 511-534, 720 | formula as upstream's; header, ledger row and note 100 put section 3's `lam_partial_setoid_eq_image_form` under sections 1, 2 and 4, corrected; other differences named already |
| `theories/Logic/PartialSetoidExpComm.v` | overstated, reworded | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/ExponentialEqs.v`, lines 49-133, 150-260, 2026-11-08 | composite as upstream's; `ps_exp_comm_intro` is `to_exp_comm_partial_setoid` at `t₁ = t₂ = x`, `t₃ = z` and `ps_exp_comm_elim` identifies upstream's witnesses (a weaker hypothesis), unnamed, now named in the docstrings, header and note 101; no remainder row, upstream's more general intro follows by compatibility |
| `theories/Logic/PartialSetoidLamBeta.v` | overstated, reworded | the same, lines 322-475 | upstream proves both inclusions (lines 403, 472), the header and note 101 said one; the three `lam_partial_setoid_comm_form` declarations were credited but serve only the inclusion not ported, removed from the header's list and the ledger row; `ps_lam_beta` is the second inclusion, named one way already; no remainder row, the other inclusion follows from `psm_le_ge` |
| `theories/Logic/PartialSetoidLamEta.v` | differs, says so | the same, lines 555-576, 787, 1020-1026 | `ps_lam_eta` is `lam_partial_setoid_unique_left` for `φ := ζ`; `_unique_right` not ported, hypothesis on classes, named already |
| `theories/Logic/PartialSetoidExponential.v` | differs, says so | the same, `PERExponentials.v`, lines 1-46 | exponentials on `- × X` through the swap for upstream's coreflections on `X × -`, over a hyperdoctrine with power objects, named already; `cartesianclosed_ps` original |
| `theories/Categories/PullbackEqualizer.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory/Limits/Pullbacks.v`, lines 478-525, 2026-11-08 | statement as upstream's, for one product and one equalizer; the contraction for `unique_exists` named already |
| `theories/Logic/PartialSetoidPullback.v` | overstated, reworded | the same, `Hyperdoctrines/TriposToTopos.v`, lines 88-102 | `Univalence`, through `isequalizer_ps`, was in the map row but not in the header or note 103, named now; chosen for representatives, named already; the rest of `tripos_to_topos` is row (g2h2) |
| `theories/Logic/PowerObject.v` | overstated, reworded | UniMath at `5ed6c6b7`, `CategoryTheory/PowerObject.v`, lines 1-13, 46-57, 129-141 | transposes and universal property as upstream's with the factors swapped, named already; the header attributed the relational form to Mac Lane and Moerdijk through UniMath's header, which says only that the file follows chapter IV.1, the book not in the library; reworded, the relational form original |
| `theories/Logic/ElementaryTopos.v` | differs, says so | the same, `ElementaryTopos.v`, lines 40-83 | record as upstream's with products named, named already; "upstream builds no instance" in the header and note 80 was false (`tripos_to_topos`, `psh_topos`), corrected, the topos of sets still original |
| `theories/Logic/SingletonMap.v` | differs, says so | the same, lines 102-125, 189-250 | `KroneckerDelta`, `SingletonArrow`, `SingletonPred` as upstream's; monicity proved directly and only products, classifier and powers assumed, named already |
| `theories/Logic/ToposExponential.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/ElementaryTopos.v`, lines 254-557, 2026-11-08 | `v`, `u`, `name_true`, `G0`, `ev`, `h`, `g`, `universality`, `Exponentials_from_Topos` as upstream's with the factors swapped; contractible lift for the coreflection, assumed limits for a topos, `rel_slice_inj` for the transposing uniqueness proof, `sc_char_factor` for `PullbackArrow`, named already |
| `theories/Logic/OmegaConjunction.v` | overstated, reworded | the same, `SubobjectClassifier/Operations.v`, lines 91-121 | monic out of `1` for upstream's `T × T`, named already; laws original, upstream proves none; the header said all the semilattice laws hold as maps `Ω × Ω -> Ω`, but `omega_conj_comm` is commutativity alone, reworded; `sc_holds_ext` takes pullbacks, as the header says |
| `theories/Logic/OmegaImplication.v` | differs, says so | the same, lines 149-165 | `⟨∧, π₁⟩ · δ_Ω` for upstream's characteristic map of the equalizer of `∧` and `π₁`, without its `Equalizers`, named already, `sc_holds_imp_eq` giving the agreement; laws original, upstream proves none |
| `theories/Logic/SyntheticComputability.v` | differs, says so | Kirst and Peters, CSL 2023, LIPIcs 252, Definitions 1, 3, 4, Facts 2, 5, pp. 30:4-30:5, LIPIcs PDF, text, 2026-11-08 | each as the paper's, for `Type`-valued predicates and `hexists`, named in ledger note 60 |
| `theories/Logic/FormalSystem.v` | differs, says so | the same, Definitions 7, 8, 11, Lemma 9, Fact 10, Theorem 12, pp. 30:6-30:7, text | each as the paper's, with a sum for completeness and the decider returned, named in note 60; Theorem 12's contrapositive, "therefore `S′` is incomplete", is not stated separately |
| `theories/Logic/Undecidability.v` | differs, says so | the same, Axiom 13, Definitions 14, 17, 18, Facts 15, 19, Theorems 16, 20, 21, pp. 30:7-30:9, p. 30:8 rendered | each as the paper's; `EPF` a class, points that merely exist for the paper's constructed ones, the separating system not required to be formal, named in note 61 |
| `theories/Logic/Robinson.v` | differs, says so | Kirst and Peters, CSL 2023, LIPIcs 252, section 2.3, p. 30:5, section 5, p. 30:9, LIPIcs PDF, text, 2026-11-08 | Q as the paper's prose, equality axioms and first-argument recursion named already, classical derivability one of the paper's two flavours |
| `theories/Logic/RobinsonIncompleteness.v` | differs, says so | the same, Axiom 24, Definition 27, Theorems 28 (2), 29, 30, pp. 30:10-30:11, text | capture formula as the paper's; no `Σ₁` condition, `EPF` beside `CTQ`, semi-decidable derivability for enumerable axiomatisations, Definition 17 for Definition 27, named already; `Funext` a section hypothesis, the library's convention |
| `theories/Logic/FormDec.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 5, Fact 6, p. 6, text, 2026-11-08 | discreteness half of Fact 6, for decidable symbols alone where the paper has data types; `FormEnum` has enumerability |
| `theories/Logic/NdCheck.v` | differs, says so | the same, Fact 6, p. 6 | the paper refers Fact 6 to earlier techniques; the checker the repository's own, as the header says |
| `theories/Logic/NdEnum.v` | overstated, reworded | the same, Fact 6, p. 6; Kirst and Peters, p. 30:5 | both state enumerability, the header claimed it; the file proves semi-decidability (`chk_complete`, `semi_decider_ndctheory`), no enumerator of sequents; header, note 63 and map row (c2) reworded; remainder row (c2b), the enumerator |
| `theories/Logic/RobinsonEnum.v` | differs, says so | Kirst and Peters, p. 30:5, Theorem 29, p. 30:11, text | Theorem 29 for an enumerable theory under `EPF` and `CTQ`, as the paper's axiomatisations are; Q's consistency a hypothesis of `robinson_incomplete`, named already |
| `theories/Logic/RobinsonModel.v` | differs, says so | the same, p. 30:5, text | standard model as the paper's; soundness through the Gödel–Gentzen translation, classical derivations, named already in the header and note 64 |
| `theories/Logic/RobinsonChurch.v` | differs, says so | the same, Definition 23, Axiom 24, Fact 25, p. 30:10, Theorems 29, 30, p. 30:11, text | Definition 23 and `CTQ_sigma1` as the paper's, `hor` for its disjunction, data for the prefix; determinism through consistency, not in the paper, named in note 64; `epf_of_ctq` from the weaker `CTQ` |
| `theories/Logic/CantorNormalForm.v` | wrong result or page | Castéran et al., *Hydras & Co.*, 19 February 2024, chapter 4, `T1`, p. 74, rendered; `compare` and `lt`, pp. 78–79; `nf_b`, `restrict` and `LT`, pp. 80–81, text, 2026-11-08 | cited p. 75 for `T1`, which is on p. 74; p. 75 shows Gaia's version; header, ledger row and map row (d) corrected; the rest as the book's, `cnf_ltb` for `compare`, `cnf_below` for the case on the tail, named in note 65 |
| `theories/Logic/CantorWellFounded.v` | differs, says so | the same, Exercise 4.4, p. 87; `Acc_strong`, `Acc_implies_Acc_strong`, p. 88; `nf_Acc`, `T1_wf`, p. 89, text | `T1_wf` as the book's; `cnf_LT_accessible` drops `nf_Acc`'s hypothesis, since a term out of normal form has nothing below it, named in its docstring and note 65 |
| `theories/Logic/MuRecursive.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, type of algorithms and Figure 2, p. 35:24, rendered, 2026-11-08 | the seven constructors and clauses as the paper's; new arguments last, each `y < x` with its own value, `mu_rel` as data, named in the header and note 66 |
| `theories/Logic/MuRecursiveSteps.v` | matches | the same, Figure 2, p. 35:24, rendered | cited only for what each part computes; `mu_rec_eval_sound` and `mu_search_sound` target the clauses as `MuRecursive` states them |
| `theories/Logic/MuRecursiveEval.v` | differs, says so | the same; Kirst and Peters, CSL 2023, LIPIcs 252, Definition 31, p. 30:12, text | `EPF_mu` indexes the interpreter by algorithms, not numbers, named in the header and note 66; the enumeration is `MuRecursiveEnum` |
| `theories/Logic/MuRecursiveEnum.v` | matches | Kirst and Peters, Definition 3, p. 30:4, Definition 31, p. 30:12, text | `EPF_mu_nat` is Definition 31, `pf_deterministic` for the paper's `ℕ ⇀ ℕ` and `hexists` for its `∃`; the paper leaves the encoding of algorithms to its reference [32], the decoder here is fresh, named in the header and note 67 |
| `theories/Logic/SigmaCompleteness.v` | differs, says so | Kirst and Peters, CSL 2023, LIPIcs 252, Fact 33 and proof, p. 30:12, rendered; `⊢` for both flavours, p. 30:5, text, 2026-11-08 | Fact 33 for a `Δ₁` matrix with a stability hypothesis, classical derivations reaching ℕ through `ggn`, and witnesses one quantifier at a time, named in the header and note 68; remainder row (e3a2), Fact 33 with no hypothesis |
| `theories/Logic/RobinsonOpen.v` | differs, says so | the same, proof of Lemma 32, p. 30:12, rendered | the paper fixes no treatment of open formulas; Q's axioms at every scope and as rules, named in the header and note 69 |
| `theories/Logic/RobinsonLeibniz.v` | differs, says so | the same | the steps the paper calls tedious written out; `Δ₁` closed under the connectives, which the paper does not state, named in note 70 |
| `theories/Logic/RobinsonBounded.v` | differs, says so | the same | the paper decides bounded quantifiers through iterated disjunctions in Q; here case splits and a finite search, no disjunction built, named in note 71 |
| `theories/Logic/RobinsonMerge.v` | matches | the same | `fmerge` is the paper's `ψ(z)`, by `fbex_l` and `fbex_r`, and `z := x + y` its instantiation |
| `theories/Logic/SigmaPrefix.v` | differs, says so | the same, Lemma 32 and proof, p. 30:12, rendered | Lemma 32 with `Q ⊢ φ ↔ ∃ψ` as `qequiv`, both implications at the formula's scope, and a vacuous quantifier for an empty prefix, named in note 73 |
| `theories/Logic/RobinsonFriedman.v` | differs, says so | Kirst and Hermes, J. Autom. Reason. 67:13 (2023), the Springer PDF, Definition 29 to Lemma 33, p. 12, text; Theorem 34, p. 13, rendered, 2026-11-08 | the translation into ℕ by reading `⊥` as `A`, Lemma 33 for every positive sentence and Theorem 34's last step, named in the header and note 74; Q alone, added to both; remainder row (e4a2) |
| `theories/Logic/Diophantine.v` | overstated, reworded | the same, Facts 20, 22, 25, p. 11, rendered, and section 4, pp. 9-10, text; Kirst and Peters, CSL 2023, LIPIcs 252, Definition 27, p. 30:11, and proof of Fact 34, p. 30:12, text | the header and note 75 cited Facts 20 to 25, but Fact 20, `φ_{p,q}` in every model of `Q′`, is not stated and Fact 25 is from Q, not `Q′`; header, ledger and note 75 reworded, Definition 27's page added; remainder row (e4a2) |
| `theories/Logic/DioLogic.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 2.2, Definition 2.1 and Proposition 2.2, pp. 35:6-35:7, text | `dform`, `df_sem` and maps 1-5 as stated; relations `Type`-valued and `∨`, `∃` truncated, named in the header and note 76 |
| `theories/Logic/DioFun.v` | matches | the same, Definition 2.3, Propositions 2.4 to 2.6, pp. 35:7-35:9, text | the maps and the division equivalence as stated; routes for `+`, `×`, `<`, `≠` named in note 76 |
| `theories/Logic/DioConvex.v` | differs, says so | the same, Proposition 4.1, p. 35:12, text | Proposition 4.1 for two pairs, named in the header and note 77; remainder row (e4b3) |
| `theories/Logic/DioSingle.v` | differs, says so | the same, Theorem 4.3 and Corollary 4.4, p. 35:13, rendered; section 3, pp. 35:11-35:12, text | a formula to one equation directly, unknowns `Fin m`, not through section 3's constraint lists, named in the header and note 77; a stale Contents line naming Proposition 4.5 removed; remainder row (e4b3) |
| `theories/Logic/DioFinite.v` | differs, says so | the same, Proposition 4.5 and the paragraph after it, p. 35:13, rendered | the parameters cut down to `Fin n`, the unknowns finite from the start, named in the header and note 77; remainder row (e4b3) |
| `theories/Logic/Pell.v` | differs, says so | Mathlib `NumberTheory/PellMatiyasevic` at `56a005855ea1`, statements `pell_eq`, `xn_add`, `yn_add`, `xn_succ_succ`, `yn_succ_succ`, `xn_ge_a_pow`, `strictMono_x`, `strictMono_y`, `yn_ge_n`, `n_lt_xn`; Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.1, p. 35:15, text, 2026-11-08 | Mathlib's `1 < a` as `a ≥ 1`, the equation as `x² = dy² + 1`, named in the header and note 78; "the equivalent equation" reworded, the paper's form being this one only for `b = 2a` |
| `theories/Logic/PellSolutions.v` | differs, says so | the same, `eq_pell`, read | `a ≥ 1` and the converse added, named in the header |
| `theories/Combinatorics/NatCongruence.v` | matches | none | cites no numbered result, only `Nat.ModEq`'s laws, stated additively as the header says |
| `theories/Logic/PellDivides.v` | differs, says so | Mathlib `NumberTheory/PellMatiyasevic` at `56a005855ea1`, `xy_coprime`, `y_mul_dvd`, `y_dvd_iff`, `yn_modEq_a_sub_one`, `yn_modEq_two`, read | `a ≥ 1` and additive congruences, named in the header |
| `theories/Logic/PellSquare.v` | differs, says so | the same, `xy_modEq_yn`, `ysq_dvd_yy`, `dvd_of_ysq_dvd`, read | the congruences at `k + 1` with `Xᵏ`, named in the header and ledger |
| `theories/Logic/PellCongruence.v` | differs, says so | the same, `xn_modEq_x2n_add`, `xn_modEq_x2n_sub`, `xn_modEq_x4n_add`, `xn_modEq_x4n_sub`, `xy_modEq_of_modEq`, `x_sub_y_dvd_pow`, read | each subtraction moved across, named; `pell_x_sub_y_cong` assumes `y ≤ a` and `y² + 1 ≤ 2ay` where `x_sub_y_dvd_pow` holds for every `y` over ℤ, added to the header and ledger; remainder row (e4c3a) |
| `theories/Logic/PellResidue.v` | matches | the same, `eq_of_xn_modEq'`, `modEq_of_xn_modEq`, read | stated as Mathlib's, with additive congruences |
| `theories/Logic/Matiyasevic.v` | differs, says so | the same, `matiyasevic`, read; `chineseRemainder` in its proof | Mathlib's ten conditions, the equation and congruences rewritten, `b` explicit, named in the header |
| `theories/Logic/DioPell.v` | differs, says so | the same; Larchey-Wendling and Forster, arXiv 2003.04604v5, Definition 2.1, p. 35:6, text | the system with `∨` and `∃` truncated and `d` eliminated, named in the header |
| `theories/Logic/DioPow.v` | differs, says so | the same, `eq_pow_of_pell`, read; the same paper, Theorem 2.7, p. 35:10, text | `w = n + k`, `a − n` named, the Pell equation rewritten, named in the header; `∨`, `∃` truncated, added to the header and ledger |
| `theories/Combinatorics/BinomialParity.v` | wrong result or page | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.2, p. 35:15, text; Lemma B.1, p. 35:36, text; Theorem B.2, Definition B.3, Corollary B.4, p. 35:38, rendered, 2026-11-08 | cited Lemma B.1 as Lucas's theorem, which is Theorem B.2, and did not cite Corollary B.4, its main statement; "by counting" corrected to factorials; remainder row (e4d1a) |
| `theories/Logic/DioBinomial.v` | differs, says so | the same, section 5.2, p. 35:16, and Lemma 2.9, p. 35:10, text | the binomial theorem only as `binom_expand`, named; `is_digit`'s shape matches; "no sums" now "no Σ" |
| `theories/Combinatorics/BinaryMeet.v` | matches | the same, section 5.2, p. 35:15, text | cites no numbered result; the quotation's comma restored |
| `theories/Logic/DioMeet.v` | matches | the same, section 5.2, p. 35:15, text | cites no numbered result; quotation exact |
| `theories/Combinatorics/BaseDigits.v` | differs, says so | the same, Appendix C, pp. 35:39-35:40, text | places `0, …, N − 1` for `φ`, named; that the bounds cover every digit of the family now named |
| `theories/Combinatorics/SparseCipher.v` | overstated, reworded | the same, Appendix C, (C.1)-(C.3), pp. 35:38-35:40, text | header said `cipher_mul_digits` gives the cross terms at `2ⁱ + 2ʲ`, which it does not state; "shows" now "states"; only (C.3) reformulates Matiyasevich's (40); remainder row (e4d3c1) |
| `theories/Combinatorics/CipherMask.v` | differs, says so | the same, (C.3), p. 35:39, text; `q ≥ 1`, p. 35:38, rendered | `cipher_mask_iff`'s bounds `aᵢ + aⱼ < r`, `bᵢcⱼ + bⱼcᵢ < r` now named in the header and note 323 |
| `theories/Combinatorics/DigitShift.v` | matches | none | cites no numbered result |
| `theories/Combinatorics/CipherOnes.v` | overstated, reworded | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.2, p. 35:16, rendered; their Coq library, `theories/H10/Matija/cipher.v` at `11c41e06`, `seqs_of_ones_dio`, statement, 2026-11-08 | the header gave `u²`'s digits as `1` at `2ⁱ⁺¹`, where `cipher_one_sq` states only `εₚ + 2Eₚ` with `Eₚ < 2`; `k ≥ 2` named; the quotation's `w` restored |
| `theories/Combinatorics/BaseSquare.v` | matches | the same library, `const_1_cs`, statement | cites no numbered result; the hypothesis `hz` of `base_val_sq` now named |
| `theories/Combinatorics/CipherOnesUnique.v` | differs, says so | the same library, `seqs_of_ones_dio`, `const_1_cs`, statements; p. 35:16, rendered | the equation for `u₂` not needed, and fresh proof over digit families, named |
| `theories/Logic/DioCipher.v` | differs, says so | the same; p. 35:16, rendered | the library's `u²` equation and `0 < n` not needed, `r − 1` avoided, named; the quotation's `w` restored |
| `theories/Logic/DioElem.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 3, p. 35:11, text | odd and even variables for the source's intervals, named |
| `theories/Logic/DioElemNormal.v` | differs, says so | the same, Theorem 3.1, Definition 3.2, Lemma 3.3, pp. 35:11-35:12, text | the bound `n ≤ 8\|A\|` named already; Definition 3.2's item (2), Lemma 3.3's `a` and the truncated `∃` now named in the header and note 82; remainder row (e4d4a1) |
| `theories/Combinatorics/CipherCode.v` | differs, says so | the library's `Code_dio`, `Const_dio`, `is_cipher_of`, statements; p. 35:16, text | `a ≲ (2^q − 1)u` as `a = a & (2^q − 1)u`, named; no `l = 0` split |
| `theories/Logic/DioCipherCode.v` | matches | the library's `Code_dio`, `Code_mult`, statements; p. 35:16, text | statements only |
| `theories/Combinatorics/CipherNat.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.2, p. 35:16, text; their Coq library, `theories/H10/Matija/cipher.v` at `11c41e06`, `CodeNat`, `is_cipher_of`, `CodeNat_dio`, statements, 2026-11-08 | `z = y + u` named already; the library's `l = 0` case and `l + 1 < q` now named in the header and note 328 |
| `theories/Logic/DioCipherNat.v` | differs, says so | the same library, `CodeNat_dio`, statement | `u`, `u′` variables pinned by `cipher_ones`, where the library quantifies them, named in note 84, now in the header |
| `theories/Combinatorics/ChoiceBelow.v` | matches | none | cites no numbered result |
| `theories/Logic/DioMany.v` | matches | the same paper, Theorem 2.8 and its remark, p. 35:10, section 5.2, p. 35:16, text | no statement attributed to the paper; "used without being named", which the sketch does not show, reworded |
| `theories/Logic/DioCipherElem.v` | differs, says so | the same, section 5.2, p. 35:16, text | only `+` and `×` are the paper's; the other tests and `m < 2^q` named as written here |
| `theories/Logic/DioBoundedAll.v` | matches | the same, Theorem 2.8, p. 35:10, section 5.2, p. 35:16, text | `drel_bounded_all` is Theorem 2.8 as stated; "no further detail" corrected, the normalisation by Theorem 3.1 and Matiyasevich's proof now named |
| `theories/Logic/DioIterate.v` | matches | the same, Lemma 2.9, Theorem 2.10, p. 35:10, text | `is_digit` reordered, `Rⁱ` and `R*` truncated, named |
| `theories/Logic/Fractran.v` | matches | the same, section 6.2, p. 35:18, text | the two rules, regularity and halting as the paper's |
| `theories/Logic/DioFractran.v` | matches | the same, Lemmas 7.1, 7.2, Theorem 7.3, pp. 35:19-35:20, text | as stated; the header's "one step of the reflexive-transitive closure" corrected to the closure of one step |
| `theories/Logic/Minsky.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 6.1, pp. 35:17-35:18, text, 2026-11-08 | registers a valuation, the spare registers all those from `n` on, named; `mm_out` is the paper's by `mm_out_iff` |
| `theories/Logic/MinskySelfLoop.v` | matches | the same, Theorem 6.1 and its proof, pp. 35:17-35:18, text | the four replacements and the three-instruction tail as the paper's; "runs from register 0" corrected |
| `theories/Logic/MinskyFractran.v` | matches | the same, Lemma 6.2 and its proof, pp. 35:18-35:19, text | for any start label and state, and any two injective disjoint prime sequences; the remark on `p_j / p_i` reworded to say which states it excludes |
| `theories/Logic/MinskyFractranHalt.v` | matches | the same, Theorem 6.3, p. 35:19, text | as stated; the two sequences of primes named |
| `theories/Combinatorics/InfinitePrimes.v` | differs, says so | Euclid, *Elements*, IX.20, Heath's translation in Joyce's online edition, read 2026-11-08 | a prime above every natural from `n! + 1`, where Euclid takes the least number measured by the given primes; "in the factorial form" named |
| `theories/Logic/DioMinsky.v` | matches | the same paper, Proposition 8.1, Lemma 8.2, Theorem 8.3, pp. 35:20-35:21, text | `dprm` is one equation in `m + n` variables as stated; the projection to `n` parameters named |
| `theories/Logic/MinskySubcode.v` | matches | the same, section 10.2, Definition 10.3, p. 35:26, text | no numbered result stated; Forster and Larchey-Wendling, CPP 2019, named as not read |
| `theories/Logic/MinskyGadgets.v` | matches | the same, Definition 10.3, p. 35:26, text | no numbered result stated; the run shape `ρ{o ← x}` as Definition 10.3's |
| `theories/Logic/MuCompile.v` | matches | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 10.2, Definition 10.3, p. 35:26, rendered 2026-11-08 | as stated, completeness with `hexists`; the header's "constraints on `i`" removed, Theorem 10.4 has none, and "defers the compiler" reworded: the paper leaves out the details and credits [FL19] only for techniques |
| `theories/Logic/MuCompileComp.v` | matches | the same, Definition 10.3 and Theorem 10.4, p. 35:26, rendered | `mu_compiles` is Theorem 10.4's hypotheses over a code family, so the code does not depend on the hypotheses; "defers the compiler" reworded |
| `theories/Logic/MinskyLoop.v` | matches | the same, p. 35:26, rendered | cites no numbered result; "defers the compiler" reworded |
| `theories/Logic/MuCompileRec.v` | matches | the same, Definition 10.3 and Theorem 10.4, p. 35:26, rendered | "defers the compiler" reworded |
| `theories/Logic/MuCompileMin.v` | matches | the same, Definition 10.3 and Theorem 10.4, p. 35:26, rendered | "defers the compiler" reworded |
| `theories/Logic/MuCompiler.v` | differs, says so | the same, Theorems 10.4 and 10.5, p. 35:26, rendered | Theorem 10.5's `P` has registers in `F_(k+1+n)`, here register indices are unbounded; docstring and ledger now say so as the header did. No remainder row: `mm_regs_bound` gives the bound for any machine |
| `theories/Logic/MuGraph.v` | matches | the same, Theorem 10.5, p. 35:26, rendered | cites Theorem 10.5 for halting only and marks the graph as written here |
| `theories/Logic/RobinsonOrder.v` | matches | Kirst and Peters, CSL 2023, LIPIcs 252, proof of Fact 34, p. 30:13, rendered 2026-11-08 | the paper's `ȳ ⊕ k̄` is against numerals, as `qd_fle_total` is; the header had dropped the overbars, restored |
| `theories/Logic/RobinsonRosser.v` | differs, says so | the same, Fact 34 and proof, pp. 30:12-30:13, rendered | `φ'` and `φ` as the paper's; `ψ` positive added, not in the paper, now named in the header and note 104; the tail derived from `Δ₁` decisions, named already |
| `theories/Logic/RobinsonFact34.v` | differs, says so | the same, Fact 34 and proof, pp. 30:12-30:13, rendered; Theorems 29, 30, p. 30:11, text | `CTQ` has no `Σ₁` condition, named in the header and now in the docstring and ledger row; remainder (e5d) added |
| `theories/Logic/CantorArith.v` | matches | Bryce and Goré, arXiv 2603.00487v1, section 2.2, p. 10, text, 2026-11-08 | the paper names the operations and omits them; the header says so, and claims no numbered result |
| `theories/Logic/ArithNnf.v` | differs, says so | the same, Definition 11, p. 10, text | their `¬`, `∨`, `∀` over atoms against negation normal form with `∧`, `∃`, scoped; named in the header and note 107; `nrank` as the longest branch, against their count of all connectives, named in batch 88; no remainder, a restatement |
| `theories/Logic/PAOmega.v` | differs, says so | the same, Definitions 12-14, pp. 11-13, p. 12 rendered | lists for sequents, height and cut bounds, ω-rule over numerals named; their weakening, a height-raising rule, now also named in the header, and in batch 88 rank against their count of all connectives |
| `theories/Logic/PAOmegaInversion.v` | wrong result or page | the same, Theorem 12, p. 24, text; proof of Theorem 14, p. 30, text | Theorem 12 as restated; the false-atom step cited to the proof of Theorem 13 is in Theorem 14's, corrected in the header and note 109 |
| `theories/Logic/PAOmegaReduce.v` | wrong result or page | the same, proof of Theorem 14, pp. 29-31, text; Theorem 14, p. 28, rendered | the cut cases are in the proof of Theorem 14, pp. 29-31, not of Theorem 13, pp. 28-31; corrected in the header, ledger row, note 110 and map row (f3), which also now gives the height bound in full |
| `theories/Logic/PAOmegaCutElim.v` | differs, says so | the same, Theorems 13, 14, p. 28, rendered; proof of Theorem 14, pp. 29-31, Lemma 15, `inconsistent_danger`, pp. 31-32, text | one step to `ω^α` against their `2^α`, named in the header and note 111; remainder (f4b) added; Theorem 13's unknown height is named here |
| `theories/Logic/PAOmegaLem.v` | differs, says so | Bryce and Goré, arXiv 2603.00487v1, section 2.5, pp. 18-19, Theorem 9, p. 20, text, 2026-11-08 | bound `2n` against their `2n + 1`, and over substitutions, named; `n` the rank, now named in the header; no remainder, the bound is stronger |
| `theories/Logic/PAOmegaRules.v` | differs, says so | the same, section 2.6, pp. 20-21, Theorems 10, 11, Definition 19, text | rules of `nd` in place of their Hilbert calculus, named; no remainder, a restatement |
| `theories/Logic/PAOmegaEmbed.v` | differs, says so | the same, section 2.6, Theorems 10, 11, pp. 20-21, Definition 19, p. 21, Theorem 16, p. 32, text | `nd` without axioms, heights computed, named; Theorem 16, the closure of a theorem by any closed term, added to the header, ledger row, note 114 and map row; no remainder |
| `theories/Logic/PAOmegaQ.v` | differs, says so | the same, section 3.5, Examples 14, 15, pp. 34-35, Theorem 17, p. 38, text | `q_axiom` in place of their axioms, named; no derivation of `⊥` against Theorem 17's no `A` with `¬A`, now named; no remainder, one modus ponens away |
| `theories/Logic/PAOmegaPA.v` | differs, says so | the same, section 3.5, Definitions 21-24, pp. 36-37, Examples 16-18, pp. 37-38, height bound and Theorem 17, p. 38, text | numerals in the ω-rule, no chain `C(m)`, named; no derivation of `⊥` against Theorem 17's no `A` with `¬A`, now named; no remainder, one modus ponens away |
| `theories/Learning/SignAverage.v` | differs, says so | Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21; the authors' host returns an error page), proof of Lemma 26.8, p. 380, Lemma A.6, p. 421, rendered, 2026-11-08 | steps of the proof, named as steps; Jensen's inequality for `exp` where the book takes it for `log`, one inequality; no remainder |
| `theories/Learning/SignMassart.v` | differs, says so | the same, Lemma 26.8 and its proof, pp. 380-381, rendered | no centring and absolute values, named; the factor `1/m` now named; locator extended to p. 381, where `λ` is chosen; remainder (b1b) added |
| `theories/Probability/FiniteCylinders.v` | matches | none | cites no work |
| `theories/Probability/SampleExchange.v` | differs, says so | the same, proof of Theorem 6.11, p. 77, rendered | any involution of the first places where the book swaps two names, on sequences, under countable choice, named; locator narrowed to p. 77; no remainder |
| `theories/Probability/SampleSwap.v` | differs, says so | the same, p. 77, rendered | the exchange step only, named; locator narrowed; no remainder |
| `theories/Probability/SampleBlock.v` | wrong result or page | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), Theorems 2.1.7, 2.1.9, 2.1.12, pp. 46-48, Theorem 2.1.9 rendered, the others text, 2026-11-08 | cited Theorem 2.1.12, the formula for `E h(X, Y)`, where the grouping of independent σ-fields is Theorem 2.1.9; edition added; one block against one later point now named; no remainder |
| `theories/Learning/Symmetrisation.v` | differs, says so | Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21; the authors' host returns an error page), proof of Theorem 6.11, p. 76, rendered | the sides of (6.5)'s first inequality, over a class indexed by `nat`, named; locator narrowed; no remainder |
| `theories/Learning/SymmetrisationBlock.v` | differs, says so | the same, p. 76, rendered | conditioning done on the sets of the block's σ-algebra, named; locator narrowed; no remainder |
| `theories/Learning/SymmetrisationGhost.v` | differs, says so | the same, p. 76, rendered | the first inequality of (6.5) only, named as the first step; locator narrowed; no remainder |
| `theories/Learning/GhostSigns.v` | differs, says so | the same, p. 77, rendered | `φ` in place of `\|·\|`, named; the term's two losses in the other order, now named; locator narrowed; no remainder |
| `theories/Learning/GhostSignAverage.v` | differs, says so | the same, p. 77, rendered | the sign average of the proof, with `φ`, named; locator narrowed; no remainder |
| `theories/Learning/GrowthDeviation.v` | differs, says so | the same, Theorem 6.11, p. 75, proof, pp. 76-77, rendered | Massart's constant against the book's, named; header's signed term reordered to the statement's; remainder in (b4) |
| `theories/Learning/GrowthUniform.v` | overstated, reworded | the same, Theorem 6.7, p. 72, rendered, section 6.5, p. 73, text, Theorem 6.11, p. 75, and its proof, rendered, Lemma 4.2, p. 54, text | claimed agnostic PAC learnability by ERM: the failure probability is bounded at each `m`, no `m_H(ε, δ)`, reworded in the header and map row (b3); docstring's `3 ⇒ 2` corrected to `6 ⇒ 2`; class indexed by `nat` now named; remainder (b4) added |
| `theories/Learning/Representativeness.v` | wrong result or page | Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), section 26.1, (26.1), p. 375, Theorem 26.5, Lemma 26.4, p. 378, proof, p. 379, rendered, 2026-11-08 | the definition was cited to p. 376 and the proof of Theorem 26.5 to p. 378, from the hint's record: corrected to p. 375 and p. 379, read here; the zero term and `1/m` for losses in `[0, 1]`, named; no remainder |
| `theories/Learning/RepresentativenessGhost.v` | differs, says so | the same, Lemma 26.2 and its proof, pp. 376-377, (26.6), (26.9), rendered | the first steps, with `max (0, ·)`, named; the term's order now named; no remainder; the hint's record is replaced by the reading |
| `theories/Learning/Rademacher.v` | differs, says so | the same, (26.4)-(26.5), Lemma 26.2, Theorem 26.5, p. 378, its proof, p. 379, rendered | the class with a zero hypothesis, losses in `[0, 1]`, the first bound of Theorem 26.5 at `c = 1` with McDiarmid's constant `1/m`, named; remainder (a2c) added |
| `theories/Probability/SubGaussian.v` | source unread | Lattimore and Szepesvári, Lemma 5.4 (b), p. 78, rendered; Vershynin, *High-Dimensional Probability*, first edition (2018), section 2.5, Proposition 2.5.2, p. 24, text; Boucheron, Lugosi and Massart, section 2.3, Lemma 2.2, closed | `subgaussian_scal` matches Lemma 5.4 (b); the tails and Hoeffding's lemma are cited to the closed book, joining the backlog line of 2026-11-08 that asks for it; section 2.5 has the equivalences with unnamed constants, not the variance proxy |
| `theories/Learning/ExploreCommit.v` | differs, says so | Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, Algorithm 1, proof of Theorem 6.1, p. 92, Lemma 5.4, Corollary 5.5, p. 78, rendered, 2026-11-08 | one independent reward sequence read by the schedule, any schedule of the first `m (k + 1)` rounds, named; no remainder |
| `theories/Learning/ExploreCommitRegret.v` | differs, says so | the same, Algorithm 1, Theorem 6.1, (6.1), (6.2), p. 92, rendered | pseudo-regret, with Lemma 4.5 in `ETCDecomposition`, the schedule and any measurable argmax, named; no remainder |
| `theories/Learning/MeasurableArgmax.v` | matches | none | cites no work |
| `theories/Learning/UCB.v` | differs, says so | the same, Algorithm 3 and (7.2), p. 103, rendered; proof of Theorem 7.1, pp. 105-106, p. 105 rendered, p. 106 text | an unplayed arm first where the book has index `∞`, ties by `fin_argmax`, named; no remainder |
| `theories/Learning/UCBCounts.v` | differs, says so | the same, Algorithm 3, p. 103, p. 105, rendered | measurability of the counts, which the book assumes, named; no remainder |
| `theories/Learning/UCBTails.v` | differs, says so | the same, Theorem 7.1 and its proof, (7.5)-(7.9), pp. 105-107, p. 107 rendered, Corollary 5.5, p. 78, rendered | `ε` for `c Δ_i`, the arms not assumed independent of each other, named; no remainder |
| `theories/Learning/UCBRegret.v` | differs, says so | the same, Theorem 7.1, p. 105, end of its proof, pp. 107-108, rendered | pseudo-regret, with Lemma 4.5 in `UCBDecomposition`, named; `n ≥ 2` against the book's any horizon, now named; no remainder |
| `theories/Learning/StackRun.v` | differs, says so | Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, section 4.6, p. 65, proof of Lemma 4.5, p. 63, rendered, 2026-11-08 | the stack model's definition and the indicator step, counting from `0` and with a policy reading the round and counts, now named; remainder (b4c) |
| `theories/Learning/UCBLocal.v` | differs, says so | the same, section 4.6, p. 65, proof of Lemma 4.5, p. 63, rendered | locality in place of the book's conditioning, named; ledger note extended; no remainder |
| `theories/Learning/UCBEntry.v` | differs, says so | the same, section 4.6, p. 65, proof of Lemma 4.5, p. 63, rendered | independence of the event and the entry in place of the book's conditioning, now named; no remainder |
| `theories/Learning/UCBDecomposition.v` | differs, says so | the same, (4.1), p. 60, Lemma 4.5, p. 62, proof, p. 63, section 4.6, p. 65, Theorem 7.1, p. 105, rendered | UCB's case only, `n ≥ 2`, entries sharing mean and sub-Gaussian bound rather than `P_i`, `best` any arm in the decomposition, now named; remainder (b4c) added |
| `theories/Learning/StackRegret.v` | differs, says so | the same, (4.1), p. 60, Lemma 4.5, p. 62, proof, p. 63, Definition 4.7, p. 64, rendered | the header understated the theorem: the choice may depend on the outcome in any way, with `ig`, `hp` to prove, corrected; `Fin (S k)` arms and `best` any arm now named; remainder (b4c) added |
| `theories/Learning/ETCStack.v` | differs, says so | the same, Algorithm 1, p. 92, section 4.6, p. 65, rendered | `Fin (S k)` arms, any schedule, `fin_argmax` for ties, now named; no remainder |
| `theories/Learning/ETCEntry.v` | differs, says so | the same, Algorithm 1, p. 92, section 4.6, p. 65, proof of Lemma 4.5, p. 63, rendered | independence of the event and the entry in place of the book's conditioning, now named; no remainder |
| `theories/Learning/ETCDecomposition.v` | differs, says so | the same, (4.1), p. 60, Lemma 4.5, p. 62, proof, p. 63, section 4.6, p. 65, Algorithm 1, Theorem 6.1, p. 92, rendered | any schedule with `m` plays, `fin_argmax`, entries sharing mean and sub-Gaussian bound rather than `P_i`, `best` any arm in the decomposition, now named; remainder (b4c) added |
| `theories/Probability/FiniteKL.v` | differs, says so | Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), proof of Theorem 31.1, (31.2), p. 416, rendered, 2026-11-08 | the change of measure now cited as step (31.2), with any `g` and by Gibbs where the book uses Jensen, named; no remainder |
| `theories/Learning/PACBayesLinear.v` | wrong result or page | the same, proof of Theorem 31.1, pp. 416-417, rendered; McAllester, arXiv 1307.2118v1, section 3, Theorem 2, pp. 4-5, rendered, appendix A, text | cited McAllester's section 3 for the linear exponent: his Theorem 2 is another bound, through Bernoulli divergences; corrected in the header, ledger and map rows; the map's locator narrowed to pp. 416-417; no remainder |
| `theories/Probability/ExpSquareTail.v` | differs, says so | Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), section 31.3, Exercise 1, p. 417, rendered | `Y ≥ 0`, `Y ≤ 1` added, named; the exercise gives no route, corrected; numbering named; remainder (b2) added |
| `theories/Learning/PACBayesMcAllester.v` | overstated, reworded | the same, Theorem 31.1 and proof, pp. 416-417, remarks, p. 417, rendered | "the statement is the book's" held only for a finite class and `q > 0`, reworded in the header, ledger and map rows; McAllester (1999), not read, removed as a source; remainder (c2) added |
| `theories/DeepLearning/PiecewiseLinear.v` | differs, says so | Bach, *Learning Theory from First Principles*, PDF of May 26, 2025, section 9.3.1, p. 256, rendered | the knot-list form, named; no remainder |
| `theories/DeepLearning/ReluPiecewiseLinear.v` | differs, says so | the same, p. 256, rendered | ReLU after any piecewise-linear function where Bach has a neuron, named; no remainder |
| `theories/DeepLearning/NetworkPiecewiseLinear.v` | differs, says so | the same, p. 256, rendered | any depth where Bach has one hidden layer, named; no remainder |
| `theories/DeepLearning/ReluRepresent.v` | differs, says so | the same, pp. 256-257, rendered | locator extended to p. 257, from the hint's record to the reading; the separate constant and interval `[a, b]` now named; no remainder |
| `theories/DeepLearning/ReluDensity.v` | differs, says so | the same, p. 257, rendered | interval `[a, b]` against `[-R, R]` now named; the hint's record is replaced by the reading; no remainder |
| `theories/Topology/CompactSubspace.v` | wrong result or page | Lebl, *Basic Analysis I*, version 6.3 (library's PDF of May 15, 2026), Proposition 7.1.10, Definition 7.1.11, p. 261, Proposition 7.2.11, p. 267, section 7.4, p. 282, text | cited section 7.2 for the subspace metric, which is section 7.1, Definition 7.1.11; corrected in the header and ledger; no remainder |
| `theories/DeepLearning/ExpSpan.v` | wrong result or page | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Lemma 2.3 and proof, pp. 13-14, rendered | the notes were said to separate points by a coordinate, from the hint's record: they separate by the same vector `x - x'`, normalised, as this file does without normalising; corrected in the header and ledger; version added; `[0, 1]`ᵈ against any box named; no remainder |
| `theories/DeepLearning/UniversalApproximation.v` | differs, says so | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Theorem 2.3, proof sketch, Remark 2.6, p. 14, rendered | any `IsUniversal1` activation and any box, named; bounded sigmoidal for continuous, named; Remark 2.6's route for ReLU against `ReluDensity`, now named; no remainder |
| `theories/DeepLearning/Feedforward.v` | differs, says so | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Basic setup, the shallow network and eq. (1), p. 4, rendered, 2026-11-08 | the last activation the identity was named; one coordinate-wise `σ` for every layer against eq. (1)'s `σ_j`, and `shallow`'s added constant, now named; no remainder |
| `theories/DeepLearning/Triangle.v` | differs, says so | the same, section 5.1, p. 34, Proposition 5.1, pp. 34-35, Remark 5.3 and Theorem 5.1, p. 35, rendered; Telgarsky, arXiv 1602.04485v2, Lemma 3.10 and proof of Theorem 1.1, p. 9, rendered | the grid values for the proposition's formula, one layer per `Δ` against the notes' two, now named; the hint's record is replaced by the reading; remainder (c) |
| `theories/DeepLearning/DepthSeparation.v` | differs, says so | the same, Theorem 5.1, p. 35, Lemma 5.1, p. 36, rendered; Telgarsky, arXiv 1602.04485v2, Theorem 1.1, p. 2, rendered | sup form and uniform widths were named; hidden layers for `L`, any `k`, and the univariate ReLU case now named; the hint's record is replaced by the reading; remainders (c), (d) |
| `theories/DeepLearning/DepthSeparationL1.v` | differs, says so | the same, Theorem 5.1, p. 35, proof, p. 38, rendered | any `Δᵏ⁺¹` for `Δ^{{L²+2}}` now named; remainder (c) |
| `theories/DeepLearning/CellIntegral.v` | wrong result or page | the same, proof of Theorem 5.1, p. 38, rendered | cited p. 35 for a plan that bounds the integral cell by cell: the proof is on p. 38 and counts triangles along each affine piece of the network, while this file counts knot-free cells; corrected in the header and ledger; no remainder |
| `theories/DeepLearning/PwlIntegral.v` | matches | none | cites no work |
| `theories/Learning/RademacherSet.v` | wrong result or page | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Definition 13.1 and the sanity checks, p. 90, Lemma 14.1, p. 100, rendered | cited section 14, p. 100, for the definition, which is Definition 13.1, p. 90; corrected in the header, ledger and map row; the relational form named; no remainder |
| `theories/Learning/RademacherSetOps.v` | differs, says so | the same, Lemma 14.1, p. 100, proofs, pp. 100-101, rendered | `c > 0` and the shift separately, and the `ℓ¹` hull in place of (3), (4), named; remainder (a1b) added |
| `theories/Combinatorics/FinMember.v` | matches | none | cites no work |
| `theories/Learning/RademacherContract.v` | differs, says so | the same, Lemma 13.3 and proof, p. 95, rendered; Bartlett and Mendelson, JMLR 3 (2002), Theorem 12 (4), p. 469, rendered | `V` bounded was named; inhabited now named; a comparison of two maps in place of one coordinate's step, named; no remainder |
| `theories/DeepLearning/NetworkRademacher.v` | differs, says so | the same, Theorem 14.1, pp. 99-100, proof, p. 101, rendered | the class of nodes, `ln (d + 1)` and `r` were named; one activation and `ExcludedMiddle` now named; remainder (a3b) added |
| `theories/Learning/SignBoundedDiff.v` | differs, says so | Golowich, Rakhlin and Shamir, arXiv 1712.06541v5, Theorem 1, p. 7, end of proof, eqs. (9)-(10), p. 8, rendered | the sub-Gaussian step proved on the sign space and `D > 0` named; `ExcludedMiddle` now named; no remainder |
| `theories/Learning/RademacherConvex.v` | differs, says so | Golowich, Rakhlin and Shamir, arXiv 1712.06541v5, Lemma 1, p. 6, proof, pp. 6-7, rendered | general `G` and `φ`, bounded `V`, named; the two-point inequality the file's own; Ledoux and Talagrand (4.20) named as unread; proof now read rendered; no remainder |
| `theories/DeepLearning/FrobeniusLayer.v` | differs, says so | the same, Lemma 1, p. 6, rendered | bounded inhabited `V`, named; no remainder |
| `theories/DeepLearning/FrobeniusPeel.v` | differs, says so | the same, Lemma 1, p. 6, proof, pp. 6-7, rendered | bounded inhabited `V` and the supremum over `‖u‖ ≤ B` named; proof now read rendered; no remainder |
| `theories/DeepLearning/FrobeniusNetwork.v` | differs, says so | the same, Theorem 1, p. 7, proof, pp. 7-8, rendered | fixed widths and `2^k` for `2^d` were named; one activation, `ExcludedMiddle` and the second inequality now named; remainder (b3b) added |
| `theories/DeepLearning/LogisticSeparable.v` | matches | Soudry, Hoffer, Nacson, Gunasekar and Srebro, JMLR 19 (2018), arXiv 1710.10345v7, eq. (1), Assumptions 1 and 2, p. 2, logistic loss, p. 3, rendered, 2026-11-08 | the statements are as cited; no remainder |
| `theories/DeepLearning/LogisticSmooth.v` | differs, says so | the same, Assumption 2, p. 2, the smoothness note, p. 3, rendered | Assumption 2 instance; `β Σ ‖xᵢ‖²` against the paper's `β σ²_max(X)` and `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/LogisticTail.v` | differs, says so | the same, Lemma 1, Definition 2, Assumption 3, p. 3, Theorem 3, p. 4, Theorem 9, p. 15, rendered | locator of Lemma 1 added; step `1/L`, genericity as hypotheses, `ExcludedMiddle` and `HasTrChoice 0 nat` now named; remainders (c4), (c5) |
| `theories/Optimization/GradientDescent.v` | differs, says so | Garrigos and Gower, arXiv 2301.11235v3, Theorem 3.4, pp. 14-15, rendered p. 14, text p. 15; Nesterov (2018), closed | step `1/L` against any `γ ≤ 1/L`, any point `xs` against a minimiser, and `ExcludedMiddle` named; version added; Nesterov named as not read, backlog line added; remainder (a2) added |
| `theories/DeepLearning/MaxMargin.v` | differs, says so | Soudry, Hoffer, Nacson, Gunasekar and Srebro, JMLR 19 (2018), arXiv 1710.10345v7, eq. (4), Theorem 3, p. 4, rendered | the paper's problem taken as given, existence added here; `ExcludedMiddle` and `HasTrChoice 0 nat` now named; no remainder |
| `theories/DeepLearning/ImplicitBias.v` | differs, says so | the same, Theorem 3, p. 4, rendered | the limit from the residual bound, a step of Theorem 3, named; no remainder |
| `theories/DeepLearning/ResidualBound.v` | differs, says so | the same, Theorem 9, p. 15, eqs. 30-36, pp. 17-18, text, eq. 41, p. 21, eqs. 69, 73-76, pp. 28-29, rendered or text | step `1/L` and the shifted index named; Lemma 11 and Lemma 14 as hypotheses named; `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/LossRisk.v` | differs, says so | the same, eq. (1), Assumption 2, p. 2, eq. (2), p. 3, rendered | `β Σ ‖xᵢ‖²` against `β σ²_max(X)` and `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/LossDescent.v` | differs, says so | the same, Assumption 2, p. 2, Lemma 1 and proof, p. 3, rendered | the paper's `limsup` route named; step `1/L` against `η < 2 β⁻¹ σ_max⁻²(X)` and `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/TailBounds.v` | differs, says so | the same, eqs. 39-41, p. 21, rendered | the terms bounded point by point, named; no remainder |
| `theories/DeepLearning/TailResidual.v` | differs, says so | the same, Definition 2, Assumption 3, p. 3, Theorem 9, p. 15, eqs. 39-41, p. 21, rendered | the identity for `ŵ` in place of `P₁`, genericity as hypotheses, named; step `1/L` and `ExcludedMiddle` now named; remainders (c4), (c5) |
| `theories/Analysis/DiscreteGronwall.v` | differs, says so | the same, Lemma 15, p. 29, rendered, proof, pp. 42-43, p. 42 rendered, p. 43 text | sums from `0` and `φ(0)²` against the paper's `C₂`, `C₃`, named; no remainder |
| `theories/Analysis/IteratedLog.v` | matches | the same, Lemma 16, change of variables, pp. 29-30, rendered | cites no statement, only the proof it serves; no remainder |
| `theories/Analysis/IteratedLogSeries.v` | differs, says so | the same, Lemma 16's proof, pp. 29-30, rendered | by telescoping against the integral test, named; no remainder |
| `theories/Analysis/IteratedLogTerm.v` | differs, says so | the same, Lemma 16 and eq. 77, pp. 29-30, rendered | by telescoping, `ν` from `0`, the sum from a threshold, named; no remainder |
| `theories/DeepLearning/ExpSystem.v` | differs, says so | the same, Lemma 17, eq. 103, p. 39, rendered | uniqueness half; the span condition by `span`, monotonicity for the Hessian, named; no remainder |
| `theories/DeepLearning/ExpPotential.v` | wrong result or page | the same, Lemma 17's proof, pp. 39-40, rendered | header called `E(s₂, …, s_K)` this potential in coordinates; `E` has no linear term and leaves `s₁` to eq. 108, corrected; no remainder |
| `theories/DeepLearning/ExpSystemExists.v` | overstated, reworded | the same, Lemma 17's proof, eqs. 103-111, pp. 39-40, rendered | `lemma17`'s docstring said exactly one, the statement gives one; `⟨xₙ, ŵ⟩ = 1` unused and `ExcludedMiddle` now named; no remainder |
| `theories/Topology/CompactMin.v` | matches | no result of the work; serves Lemma 17's proof | cites no statement; `ExcludedMiddle` and `merely` now named; no remainder |
| `theories/Topology/MetricClosed.v` | matches | no result of the work; serves Lemma 17's proof | cites no statement; no remainder |
| `theories/DeepLearning/QuadSystem.v` | overstated, reworded | the same, Lemma 18, eqs. 112-118, pp. 41-42, rendered | header said exactly one for `quad_system` and `lemma18`, which state existence; uniqueness is `quad_comb_unique`; no remainder |
| `theories/DeepLearning/BlockProjection.v` | differs, says so | the same, eq. 61, p. 26, eqs. 113-116, p. 41, rendered | eq. 61 corrected, named; the printed factor misdescribed as onto the span, now its complement; no remainder |
| `theories/DeepLearning/MaxMarginKKT.v` | matches | the same, eqs. 4, 6, p. 4, eqs. 59-60, p. 26, rendered | eq. 6 added as the form stated; no remainder |
| `theories/Optimization/ConeFarkas.v` | matches | no result of the work; the conic form of `Optimization/Farkas` | cites no statement; no remainder |
| `theories/DeepLearning/MaxMarginDual.v` | matches | the same, eq. 60, p. 26, rendered | eq. 60's dual solutions for given points; no remainder |
| `theories/DeepLearning/MaxMarginStage.v` | differs, says so | the same, eqs. 59-61, p. 26, rendered | one stage; `S_m⁼` read over `S̄_{m-1}`, next stage's separability proved, named; no remainder |
| `theories/DeepLearning/MaxMarginStep.v` | differs, says so | the same, eqs. 59-61, p. 26, rendered | corrected eq. 61, indices into the data, named; no remainder |
| `theories/DeepLearning/MaxMarginStages.v` | differs, says so | the same, eqs. 59-61, stopping stage, pp. 26-27, rendered | `M ≤ N` added, `ExcludedMiddle` and `HasTrChoice 0 nat` named; no remainder |
| `theories/Combinatorics/FinSubsetEnum.v` | matches | Mathlib `Finset.orderEmbOfFin`, `Data/Finset/Sort.lean`, at the ledger's commit | after it, for `Fin k` and a map to `Bool`, named; no remainder |
| `theories/DeepLearning/StageTilde.v` | differs, says so | the same, eqs. 63-64, p. 27, C.4, p. 38, rendered | any positive weights, named; `ExcludedMiddle` now named; no remainder |
| `theories/DeepLearning/StageTildes.v` | differs, says so | the same, eqs. 63-64 and `w̃`, p. 27, rendered | `η > 0`, stages after `M`, `ExcludedMiddle` and choice named; no remainder |
| `theories/DeepLearning/StageBlocks.v` | differs, says so | the same, eqs. 112-116, p. 41, rendered | eq. 114 telescoped, C.5's block-by-block solution corrected to block-triangular, named; no remainder |
| `theories/DeepLearning/StageChecks.v` | differs, says so | the same, eqs. 65-66, p. 27, eqs. 112-118, pp. 41-42, rendered | by back-substitution, any weights, named; no remainder |
| `theories/DeepLearning/StageDecomp.v` | differs, says so | the same, eq. 67, p. 28, rendered | sums over the data, uniqueness of the parts, named; no remainder |
| `theories/Analysis/IteratedLogStep.v` | differs, says so | the same, p. 28, eqs. 79-83, p. 31, rendered | discrete scalar forms of eq. 82 and the `τ` bound, named; no remainder |
| `theories/Analysis/IteratedLogError.v` | differs, says so | the same, eqs. 79-83, p. 31, rendered | eq. 82's scalar part, named; no remainder |
| `theories/Analysis/IteratedLogRecip.v` | differs, says so | the same, eqs. 81, 84, p. 31, rendered | scalar part of `h_m`, named; no remainder |
| `theories/Analysis/IteratedLogRecipStep.v` | differs, says so | the same, eqs. 81, 85, p. 31, rendered | scalar part of eq. 85, by telescoping, named; no remainder |
| `theories/DeepLearning/StageH.v` | differs, says so | the same, eqs. 81, 84-85, p. 31, eqs. 90-92, p. 33, rendered | eq. 92's `ψ_m ≤ 1` replaced by a two-sided bound, named; `ExcludedMiddle` and choice now named; no remainder |
| `theories/DeepLearning/StageGamma.v` | differs, says so | the same, eqs. 93-100, pp. 33-38, rendered | cases of eqs. 96-100 replaced, named; the paper has five cases, not four, corrected; no remainder |
| `theories/DeepLearning/StagePoint.v` | differs, says so | the same, eqs. 88-95, pp. 32-35, rendered | one point at a time, named; no remainder |
| `theories/DeepLearning/StageResidual.v` | wrong result or page | the same, eqs. 79-87, p. 31, rendered | cited pp. 30-31, corrected to p. 31; `ḣ_m` as increment and step `1/L` named; no remainder |
| `theories/DeepLearning/StageMargins.v` | differs, says so | the same, eqs. 59-61, pp. 26-27, eqs. 87-88, pp. 31-32, rendered | margins the paper leaves implicit; it asserts the partition, now said; no remainder |
| `theories/DeepLearning/StageQPoint.v` | wrong result or page | the same, eq. 66, p. 27, eqs. 88, 90-91, pp. 32-33, rendered | block constraint cited as eq. 65, corrected to eq. 66; no remainder |
| `theories/DeepLearning/StageGradSplit.v` | wrong result or page | the same, eq. 67, p. 28, eqs. 87, 95, pp. 31, 35, rendered | regrouping cited as eq. 93, is eq. 95's step (2), corrected; no remainder |
| `theories/DeepLearning/StageGradBound.v` | differs, says so | the same, eqs. 88-93, pp. 32-33, rendered | at a time where the point conditions hold, named; `ExcludedMiddle` and choice now named; no remainder |
| `theories/DeepLearning/StageQLarge.v` | differs, says so | the same, eqs. 88, 90, pp. 32-33, rendered | `xₙᵀq(t) → ∞` proved from the margins, named; choice now named; no remainder |
| `theories/DeepLearning/StageGradLarge.v` | differs, says so | the same, eqs. 88-92, pp. 32-33, rendered | one tower threshold, named; choice now named; no remainder |
| `theories/DeepLearning/StageSuppSeries.v` | differs, says so | the same, eqs. 94-100, pp. 34-38, rendered | point-wise terms in place of the case analysis, named; choice now named; no remainder |
| `theories/DeepLearning/StagePlusSeries.v` | differs, says so | the same, eq. 88, p. 32, Lemma 16, p. 29, rendered | `θₙ` per point for the paper's `θ_m`; choice now named; no remainder |
| `theories/DeepLearning/StageResInner.v` | differs, says so | the same, Lemma 14, eq. 74, p. 29, pp. 30-38, rendered | past a threshold with explicit `κ₁`, `κ₂`, named; choice now named; no remainder |
| `theories/DeepLearning/StageIncrement.v` | wrong result or page | the same, eqs. 70-71, p. 28, eq. 73, p. 29, eqs. 82, 86, p. 31, rendered | cited pp. 30-31, corrected to p. 31; three squares for the cross term, named; no remainder |
| `theories/DeepLearning/StageKappa0.v` | differs, says so | the same, eqs. 72-73, p. 29, Lemma 10, rendered at p. 29, its statement in PDF text | `2 L f(w(0))` is this file's constant at step `1/L`, Lemma 10's is `< ∞`, now said; no remainder |
| `theories/DeepLearning/StageDecomposition.v` | differs, says so | the same, Theorem 13, eq. 62, p. 27, C.2, pp. 28-29, rendered | step `1/L` and tail hypotheses named; choice now named; remainder (c4) |
| `theories/DeepLearning/StageLogLog.v` | differs, says so | the same, Theorem 3, eq. 3, p. 4, pp. 26-27, rendered | step and tail named; nonempty dataset, `ExcludedMiddle` and choice named; remainder (c4) |
| `theories/DeepLearning/StageDirection.v` | differs, says so | the same, Theorem 3, p. 4, rendered | step and tail named; `ExcludedMiddle` and choice now named; remainder (c4) |
| `theories/Algebra/RingHom.v` | matches | Coq-HoTT at `fd312335`, `Algebra.Rings.Ring`, the five names checked, 2026-11-08 | cites upstream declarations, no numbered result; `ringhom_sum_range` original |
| `theories/Analysis/Ln.v` | matches | none | cites no numbered result, only Stdlib `Rpower.v` for names; dependency of Recurrences (c1) |
| `theories/Analysis/Rpower.v` | matches | none | cites no numbered result, only Stdlib `Rpower.v` for names; dependency of Recurrences (c4b1) |
| `theories/Categories/BinProduct.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory.Limits.BinProducts`, the four names checked, 2026-11-08 | cites upstream declarations, no numbered result; `isbinproduct_iso` original |
| `theories/Categories/ExponentialSwap.v` | matches | none | cites no work; states UniMath's form of the universal property and proves it equivalent |
| `theories/Analysis/MonotoneConvergence.v` | matches | Rocq Stdlib 9.1.0, `Rseries.v` and `SeqProp.v`, the names checked, 2026-11-08 | cites Stdlib for names, no numbered result; `ExcludedMiddle` a section hypothesis and said so |
| `theories/Differential/DependenceSine.v` | matches | Teschl, author's preliminary version (preface April 2012), section 2.4, p. 46, (2.49), rendered 2026-11-08 | an example of (2.49) at an equilibrium, as the header says |
| `theories/LinearAlgebra/SpectralSymmetric.v` | differs, says so | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF of 16 August 2026, 7.29, p. 245, rendered 2026-11-08 | header names the matrix form, (a) ⇒ (b) and (c) only, the section-hypothesis square root and the different proof; the rest of 7.29 is map row (b1) |
| `theories/LinearAlgebra/EuclideanNorm.v` | matches | Mathlib at `56a00585`, the five names checked, 2026-11-08 | cites Mathlib for statements only, no numbered result |
| `theories/LinearAlgebra/InnerProductNorm.v` | source unread | Mathlib at `56a00585`, names checked, 2026-11-08; Kreyszig closed | cites Kreyszig, section 3.1, with no edition or page, for the textbook statements; joins the backlog line of 2026-11-08 |
| `theories/Topology/Interior.v` | source unread | UniMath at `5ed6c6b7`, `Topology.Topology`, `neighborhood_isOpen`, read 2026-11-08; Munkres closed | cites Munkres, sections 13, 17 and 18, with no edition or page; joins the backlog line of 2026-11-08 |
| `theories/Topology/Hausdorff.v` | source unread | none; Munkres closed | cites Munkres, theorems 26.3 and 26.6, with no edition or page; on the backlog line of 2026-11-08 |
| `theories/Topology/Ultrafilter.v` | matches | nLab, "compact space", last revised 2025-08-18, section "Compactness via convergence", read 2026-11-08 | cites the page for the textbook definitions; no numbered result; the prime form said so |
| `theories/StatsBook/Anova1F.v` | overstated, reworded | StatProofBook P370 (anova1-f), page read 2026-11-08 | P370 is `F ~ F(k-1, n-k)` under `H₀`; this is the two-term partition only; ledger said the non-empty hypothesis dropped where the one on each group is kept; remainder a map row |
| `theories/StatsBook/BinPmf.v` | overstated, reworded | StatProofBook P97 (bin-pmf), page read 2026-11-08 | P97 derives the mass function of a variable `Bin(n, p)`; this proves the formula a mass function; remainder a map row |
| `theories/StatsBook/LogregLonp.v` | overstated, reworded | StatProofBook P72 (logreg-lonp), page read 2026-11-08 | the step `p = b^l / (1 + b^l)` of P72's proof at base `e`, not the theorem; remainder a map row |
| `theories/StatsBook/MeanMse.v` | overstated, reworded | StatProofBook P469 (mean-mse), page read 2026-11-08 | moments as reals, a minimiser not the unique one; author corrected from Soch to Balkus; remainder a map row |
| `theories/Hierarchy/ConstructiveField.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | ledger note 9 names the restated reciprocal |
| `theories/Numbers/PremetricProd.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book section 11.3 cited for the notions | header and note 86 name the differences; no numbered result |
| `theories/Algebra/Idempotent.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 106 names the classes and the hypothesis moved to each lemma |
| `theories/Categories/WildEquivCore.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 121 names the changes |
| `theories/Categories/SigmaUnivalent.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 203 names the hypothesis on paths between extra data |
| `theories/Categories/FunctorComposeFunctor.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book, first edition, Lemma 9.9.1, p. 332, rendered 2026-11-08 | `pre_whisker_faithful` is Lemma 9.9.1; note 215 names the closure hypothesis |
| `theories/Categories/Structure.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book, first edition, Definition 9.8.1 and Theorem 9.8.2, p. 329, rendered 2026-11-08 | the notion and the principle as the Book states them; note 226 names the proof routes |
| `theories/Categories/LaxComma.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 230 names the dropped hypothesis and omissions |
| `theories/Categories/LaxCommaLaws.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 231 names the sets-of-functors hypothesis kept for strictness |
| `theories/OrderTheory/Choice.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 242: `AxiomOfChoice` a hypothesis, the class not ported |
| `theories/OrderTheory/GCHtoAC.v` | matches | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | renamed, section variables as binders, per note 248; no numbered result |
| `theories/Numbers/Locator.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 250 names the field and `Bool` locator |
| `theories/Numbers/LocatorArith.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 252 names the changes; `locator_times` a separate row |
| `theories/SyntheticHomotopy/WhiteheadsPrinciple.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book, first edition, 8.8.1 to 8.8.3, PDF pp. 313-314, text, 2026-11-08 | note 268 names the restated hypotheses |
| `theories/SyntheticHomotopy/CayleyDickson.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; Buchholtz and Rijke, arXiv:1610.01134, the definitions in the LaTeX source, 2026-11-08 | paper's imaginaroid law is `x x* = 1`, upstream's and this file's `x* x = 1`; the header now says so |
| `theories/SyntheticHomotopy/CayleyDicksonJoin.v` | matches | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; Buchholtz and Rijke, Definition (imaginaroid H-space), LaTeX, 2026-11-08 | associativity a hypothesis as in the paper and noted in the ledger |
| `theories/Numbers/CutsField.v` | overstated, reworded | HoTT Book, first edition, Definition 11.2.7 and Theorem 11.2.8, p. 381, rendered 2026-11-08 | the header called it the Book's statement, which is constructive; this is the classical form under `ExcludedMiddle` and Univalence |
| `theories/Numbers/LinarithSound.v` | matches | none | cites Stdlib `Lra`'s design in outline, no numbered result |
| `theories/Numbers/LinarithPolyCheck.v` | matches | none | cites no work |
| `theories/Numbers/LinarithTests.v` | matches | none | cites no work; restates this library's lemmas |
| `theories/Categories/WildPreCategory.v` | matches | none | cites no numbered result; says upstream has no such statement |
| `theories/Hierarchy/DependentChoice.v` | overstated, reworded | nLab, "dependent choice", last revised 2025-12-10, read 2026-11-08 | called the nLab statement, which has no starting element; the class fixes `a0`; reworded in header and note 161 |
| `theories/Hierarchy/LatticeHom.v` | differs, says so | Gehrke and van Gool, arXiv:2203.03286v5, Lemma 3.9 and Theorem 3.10, p. 54, rendered 2026-11-08 | the header states that `HasPrimeFilters` is weaker than Theorem 3.10 |
| `theories/MDP/DvoretzkyL2.v` | overstated, reworded | Dvoretzky, Third Berkeley Symposium 1956, Theorem p. 40, section 8 (8.1)-(8.5) pp. 52-53, rendered 2026-11-08 | called the theorem's first form; it is section 8's special case with `Fₙ ≤ 1`, a map of `Xₙ` alone, and (2.8) only. Header, ledger note 31 and map (a3) reworded; (a3b) added |
| `theories/MDP/DvoretzkyExtended.v` | differs, says so | Dvoretzky 1956, Extension pp. 40-41, (5.1) p. 46; Vajjha, Trager, Shinnar and Pestun, arXiv:2202.05959v2, Theorems 4 and 5, read 2026-11-08; Derman and Sacks 1959 not read | nonnegative bounds almost everywhere against Theorem 5's everywhere, no measurability of the bounds; the header now names the theorems. Derman and Sacks on the backlog |
| `theories/MDP/DvoretzkyAlphaBeta.v` | matches | FormalML rocq/QLearn/Dvoretzky.v lines 3500-3530 read 2026-11-08 | cites no numbered result; upstream's lemma; compare Jaakkola, Jordan and Singh's Lemma 1, p. 1198 |
| `theories/MDP/DvoretzkyAlphaBetaBounds.v` | matches | the same | cites no numbered result; upstream's corollaries |
| `theories/MDP/TsitsiklisLemma1.v` | overstated, reworded | Tsitsiklis, Machine Learning 16, 1994, Lemma 1 and proof, p. 190, rendered 2026-11-08 | the deterministic constant `c` case, not the lemma's adapted bound `B(t)` (in `MDP/TsitsiklisTruncation`); a separate step `β`. Header and ledger note 40 reworded |
| `theories/MDP/TsitsiklisShift.v` | differs, says so | the same, p. 190 | the lemma assumes `α(t) ∈ [0, 1]`; the header drops it and now says so |
| `theories/MDP/TsitsiklisBeta.v` | overstated, reworded | the same, Theorem 1 p. 189, Assumptions 1, 2, 3, 6 pp. 188-189, rendered 2026-11-08 | no outdated components and unit weights were not named; header, ledger note 60 and map (b4c) now do; (b4g) added |
| `theories/MDP/TsitsiklisTheorem3Any.v` | overstated, reworded | the same, Theorem 3 p. 189, Assumption 5, p. 195 | no outdated components, unit weights, bounded iterates assumed; header, ledger note 66 and map (b4e) now say so |
| `theories/MDP/JaakkolaLemma2.v` | matches | Jaakkola, Jordan and Singh, Neural Computation 6(6), 1994, Lemma 2, p. 1198, rendered 2026-11-08 | the statement in words made precise by `clip`; the header now cites it |
| `theories/MDP/JaakkolaTailProb.v` | differs, says so | the same, proof of Lemma 3, p. 1199 | steps of the proof, not the lemma; the header says so |
| `theories/MDP/QLearnOptimal.v` | differs, says so | the same, Theorem 2, p. 1190 | cited no numbered result; the header now names Theorem 2 and its conditions 3 and 4 as not covered; Q-learning (d) added |
| `theories/Measure/LpSpaceComplete.v` | matches | FormalML at 8ee433dc, `ProbTheory/RandomVariableLinf` `LiRRVq_Linf_sequential_complete` line 2107 read 2026-11-08 | cites no numbered result; sequences for filters and choice named in the header |
| `theories/Probability/UpcrossingInequality.v` | matches | FormalML at 8ee433dc, `ProbTheory/MartingaleConvergence` `upcrossing_inequality` lines 1959-1963 read 2026-11-08 | cites no numbered result; `a < b` dropped, as the header says |
| `theories/Measure/MeasureUnique.v` | differs, says so | Durrett, 5th ed. (version of 11 January 2019), Theorem A.1.5, p. 457, read 2026-11-08 | finite measures only; the header now gives edition and page and names `Measure/SigmaFiniteUnique` for the σ-finite statement |
| `theories/Analysis/InfiniteProduct.v` | matches | FormalML at 8ee433dc, `QLearn/infprod` lines 137-190 read 2026-11-08 | a lemma collection; cites no numbered result |
| `theories/MDP/SampleBudgetPolicyIteration.v` | differs, says so | Azar, Munos and Kappen, Machine Learning 91(3), 2013, manuscript hal-00831875v1, Theorem 1 p. 6, Lemma 1 p. 8, read 2026-11-08 | the header names the proof in values, the bound `2γᵏB` and the sequence of rules as a hypothesis |
| `theories/MDP/RuleSampleBudget.v` | differs, says so | the same, Theorem 2, p. 7, rendered 2026-11-08 | the header names the union over rules, the conditions on `N` left as hypotheses and the bound `2ε` |
| `theories/Learning/FiniteAgnostic.v` | matches | Shalev-Shwartz and Ben-David, authors' online copy, Definition 4.1, Lemma 4.2 and (4.2) p. 54-55, Corollary 4.6 p. 57, read 2026-11-08 | `uniform_convergence_sample_complexity` and `agnostic_sample_complexity` give Corollary 4.6's two bounds |
| `theories/Logic/SubobjectClassifier.v` | matches | UniMath at the pinned commit, `SubobjectClassifier.v` lines 32-116 read 2026-11-08 | cites no numbered result; definition and bijection from upstream |
| `theories/Logic/HSetClassifier.v` | matches | UniMath at the pinned commit, `Categories/HSET/Structures.v` lines 425-463 read 2026-11-08 | cites no numbered result; fibres resized, as the header says |
