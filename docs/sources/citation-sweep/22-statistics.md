# Citation sweep, section 22: Mathematical statistics

The sweep's verdicts for the files of section 22 of the concept map
([../../concept-map/22-statistics.md](../../concept-map/22-statistics.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Avigad, Hölzl and Serafin, arXiv 1405.7012v3 (batch 22):

- section 4.2, p. 28, `char_approx3'`: for `E X = 0` and `Var X = σ²`,
  `|φ(t) - (1 - t²σ²/2)| ≤ (t²/6) E min(6X², |t| |X|³)`; section 22,
  Characteristic functions (a1). Sort: row (Characteristic functions (a1b))
  added.
- section 4.2, pp. 28–29, `std_normal_moment_even` and `_odd`: the
  standard normal's moments `E Z^{2k} = (2k)!/(2^k k!)` and
  `E Z^{2k+1} = 0`; section 22, Characteristic functions (a3). Sort: row
  (Characteristic functions (a3b)) added.
- section 4.3, p. 29, Lévy's inversion theorem: for continuity points
  `a < b`, `μ(a, b] = lim_{T→∞} (1/2π) ∫_{-T}^{T} (e^{-ita} - e^{-itb})/(it) φ(t) dt`;
  section 22, Characteristic functions (b3). Sort: row (Characteristic
  functions (b3b)) added.

Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), p. 88 (batch 22):

- Theorem 1.36, Skorokhod's representation: `Xₙ → X` in distribution
  gives `Yₙ =ᵈ Xₙ`, `Y =ᵈ X` with `Yₙ → Y` almost surely; section 22,
  Characteristic functions (c2). Sort: row (Characteristic functions (c2b))
  added.
- Theorem 1.38, the central limit theorem for iid variables with
  `0 < σ² < ∞`, by characteristic functions; section 22, The delta
  method (a). Sort: present, Probability/LindebergLevy (`lindeberg_levy`).

Mathlib, commit 56a00585 (batch 22):

- `MeasureTheory/Measure/IntegralCharFun.lean`, `integral_charFun_Icc`:
  `∫_{-r}^{r} φ = 2r ∫ sinc(r x) dμ`; section 22, Characteristic functions
  (c3a). Sort: dropped, a step of Mathlib's proof of (c3a)'s bound, which
  Statistics/TruncationBound proves by Riemann sums.
- the same file, `measureReal_abs_dual_gt_le_integral_charFunDual`: the
  truncation bound in a normed space, through a dual vector; section 22,
  Characteristic functions (c3a). Sort: row (Characteristic functions (c4b))
  added.
- `MeasureTheory/Measure/LevyConvergence.lean`,
  `ProbabilityMeasure.tendsto_iff_tendsto_charFun`: weak convergence iff
  pointwise convergence of characteristic functions, in a finite
  dimensional inner product space; section 22, Characteristic functions
  (c4). Sort: row (Characteristic functions (c4b)) added.

Batch 23:

- Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, p. 25,
  Skorokhod's theorem, as Gentle's Theorem 1.36 above;
  section 22, Characteristic functions (c2). Sort: row (Characteristic
  functions (c2b)) added.
- Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), p. 222,
  Corollary 3.1.1: the order statistics of a sample from a distribution
  dominated by a σ-finite measure are sufficient (and, he remarks, without
  the domination); section 22, Sufficiency (b4). Sort: row (Sufficiency (b4b))
  added.
- the same, p. 264, Definitions 3.12 and 3.13: a rule dominating another,
  and admissible rules; section 22, Sufficiency (b1). Sort: dropped,
  definitions without a result.

Batch 24:

- Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), p. 518,
  Example 7.4: the binomial test of `π = 1/4` against `π = 3/4` with
  `n = 30` at `α = 0.05` has `c = 3⁻⁴` and `γ = (α - α₋)/(α₊ - α₋)`;
  section 22, The Neyman–Pearson lemma (a). Sort: dropped, a numerical example
  of (a)'s test.
- the same, p. 57, (1.125): the density of `h(X)` is
  `p_X(h⁻¹(y)) |J_{h⁻¹}(y)|`, and of `AX` is `f_X |det A⁻¹|`; section 22,
  The normal family (d2b1). Sort: row (The normal family (d2b1b)) added.
- the same, p. 59, Table 1.1's other rows: sums of independent Poisson,
  Bernoulli, binomial, geometric, negative binomial, exponential and gamma
  variables, and of `χ²_{νᵢ}`; and the inverse Gaussian sum below it;
  section 22, The normal family (c). Sort: row (The normal family (c3)) added.
- the same, p. 59, (1.129): the density of a product,
  `f_U(u) = ∫ f_X(u/v) f_Y(v) v⁻¹ dv`; section 22, The normal family (d4a).
  Sort: row (The normal family (d4a3)) added.
- the same, p. 432, Theorem 5.12: any two of Theorem 5.11's (a)–(c) give
  `rank A = Σ rank Aᵢ`; section 22, The normal family (d3b). Sort: row (The
  normal family (d3b3)) added.
- the same, p. 841, Table A.3: the t law's mean `0` and variance
  `ν/(ν - 2)`, the F law's mean and variance, the noncentral χ² variance
  `2(ν + 2λ)`, the Wishart, noncentral t and noncentral F densities;
  section 22, The normal family (d3a), (d4b) and (d4c). Sort: row (The normal
  family (d4e)) added.

Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), and Durrett,
*Probability: Theory and Examples*, 5th edition (version of January 11,
2019) (batch 25):

- Gentle, p. 24, Theorem 1.11: `X₁, …, X_k` are independent iff
  `σ(X₁), …, σ(X_k)` are; section 22, The normal family (d3d2). Sort: dropped,
  a restatement: Probability/Independence (`IndependentRV`, `IndependentSeq`)
  is independence of the preimages of measurable sets, the `σ(Xᵢ)`.
- the same, p. 24, Definition 1.19: exchangeable random variables, whose
  joint law is unchanged by permuting them; section 22, The normal family
  (d2a). Sort: dropped, a definition; the exchangeability the library uses is
  Probability/SampleSwap (`exchange`).
- the same, p. 60, (1.132): the characteristic function of a sum of `n`
  independent copies of `X` is `φ_X(t)ⁿ`; section 22, The normal family
  (d1). Sort: dropped, a trivial restatement:
  Statistics/CharacteristicFunction (`char_fn_add`) by induction.
- the same, p. 186: the matrix normal `MN_{n×m}(M, Ψ, Σ)`, its density,
  and `V(vec X) = Ψ ⊗ Σ`; section 22, The normal family (d2b2). Sort: row (The
  normal family (d2b4)) added.
- Durrett, p. 46, Theorem 2.1.6: Dynkin's π–λ theorem; section 22, The
  normal family (d3d2). Sort: present, Measure/Dynkin (`dynkin`).
- the same, p. 47, Theorem 2.1.8: `X₁, …, X_n` are independent when
  `P(X₁ ≤ x₁, …, X_n ≤ x_n) = Π P(Xᵢ ≤ xᵢ)` for all `xᵢ ∈ (-∞, ∞]`;
  section 22, The normal family (d3d2). Sort: row (The normal family (d3d2c))
  added.

Poisat, *Introduction to Large Deviations* (lecture notes, Paris-Dauphine,
dated December 19, 2025), and Gentle, pp. 337–338 (batch 26):

- Poisat, p. 3, Exercise 2: (1.3) gives `E|X₁|ᵏ < ∞` for every `k`;
  section 22, Large deviations (a). Sort: row (Large deviations (a2)) added.
- the same, p. 3, step (1) of the lower bound: `M` and `log M` twice
  differentiable, `E_λ X₁ = (log M)'(λ)`, `V_λ(X₁) = (log M)''(λ)`;
  section 22, Large deviations (b2). Sort: row (Large deviations (b2b)) added.
- the same, p. 4, Exercise 4: Theorem 1.1 for lower deviations,
  `P(Sₙ ≤ an)` with `a < E X₁`; section 22, Large deviations (b3). Sort:
  dropped, a trivial restatement: (a) and (b2) for `-X₁`.
- the same, p. 4, Exercise 6: `M` and `log M` smooth, `log M` convex,
  `I` convex where finite; section 22, Large deviations (a). Sort: row (Large
  deviations (a2)) added.
- the same, p. 4, Exercise 7: `E f(Z) g(Z) ≥ E f(Z) E g(Z)` for
  non-increasing `f`, `g` (1.8), and `P_λ(X₁ ≤ x) ≤ P(X₁ ≤ x)` for
  `λ > 0`; section 22, Large deviations (b2). Sort: row (Large deviations
  (b2b)) added.
- Gentle, p. 337, (4.22)–(4.23): the general conjugate prior for a
  density in the exponential class; section 22, Bayesian inference (a). Sort:
  row (Bayesian inference (a2)) added.
- the same, p. 338, Table 4.1's other rows: geometric–beta,
  normal–normal, normal–inverted gamma, uniform–Pareto and
  exponential–inverted gamma; section 22, Bayesian inference (a). Sort: row
  (Bayesian inference (a2)) added.

Wellner, Statistics 581 handout "Revision of Section 4.4: Consistency of
Maximum Likelihood Estimates" (2001-11-30); Balakrishnan, CMU 36-705
Lecture 19 (Fall 2019); Gentle, pp. 136–138 (batch 27):

- Wellner, p. 2, Theorem 1 (Le Cam): for compact `Θ`, `f(x, ·)`
  continuous and `|f| ≤ F` with `E F < ∞`,
  `sup_θ |ℙₙ f(·, θ) - P f(·, θ)| → 0` almost surely; section 22,
  Maximum likelihood (a2). Sort: row (Maximum likelihood (a4)) added.
- the same, p. 2, Theorem 2: under (a)–(d),
  `limsup sup_θ ℙₙ f(·, θ) ≤ sup_θ P f(·, θ)` almost surely; section 22,
  Maximum likelihood (a2). Sort: row (Maximum likelihood (a4)) added.
- the same, p. 4, Lemma 1: under Theorem 2's conditions
  `g(θ) = P f(·, θ)` is upper semicontinuous; section 22, Maximum
  likelihood (a1). Sort: row (Maximum likelihood (a4)) added.
- Balakrishnan, p. 19-4, Example: for `Exp(θ)` the estimator `1/X̄`
  with `θ̂ - θ → N(0, θ²/n)`; section 22, Maximum likelihood (b2b2). Sort:
  dropped, a worked example of (b2b2).
- Gentle, p. 136, (1.290): the Dvoretzky–Kiefer–Wolfowitz–Massart
  inequality `Pr(sup_x √n |Fₙ(x) - F(x)| > z) ≤ 2e^{-2z²}`; section 22,
  The Glivenko–Cantelli theorem. Sort: row (The Glivenko–Cantelli theorem (b))
  added.
- the same, p. 138, Theorem 1.72: `F ∈ L¹` gives
  `‖Fₙ - F‖_p → 0` with probability one (its proof is a placeholder in
  this PDF); section 22, The Glivenko–Cantelli theorem. Sort: row (The
  Glivenko–Cantelli theorem (c)) added.

Gentle, pp. 43, 170, 222, 234 and 518 (batch 28):

- Gentle, p. 222: a statistic of which a sufficient statistic is a
  measurable function is sufficient (stated as an exercise); section 22,
  Sufficiency (a). Sort: row (Sufficiency (b4c)) added.
- the same, p. 222, Corollary 3.1.1: the order statistics of a sample
  from a dominated distribution are sufficient; section 22,
  Sufficiency (b4). Sort: row (Sufficiency (b4b)) added.
- the same, p. 234, the proof of Lemma 3.7.2: the covariance inequality
  `V(Y) ≥ Cov(Y, Z)² / V(Z)` and its vector form
  `V(T) ≥ Cov(T, S)ᵀ V(S)⁻¹ Cov(T, S)`; section 22, Fisher
  information (b2). Sort: in row (Fisher information (b2)).
- the same, p. 518, Example 7.4: the most powerful Bernoulli test of
  `π = 1/4` against `3/4` with `n = 30`, `c = 3⁻⁴` and `γ` from
  (7.16)–(7.18); section 22, The Neyman–Pearson lemma (a). Sort: dropped, a
  numerical example of (a)'s test.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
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
| `theories/Probability/QuantileLaw.v` | matches | none | cites no work; "textbook statements" |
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
| `theories/Statistics/Sufficiency.v` | overstated, reworded | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Definition 3.3 and Theorem 3.1, printed p. 222, and Definition 2.2, (2.7), p. 170, rendered 2026-11-07 | Theorem 3.1 on a finite outcome type, as the header says; map row (a) said "finite and discrete models", now "finite models", countable ones being (b4)'s |
| `theories/Statistics/FisherInformation.v` | differs, says so | the same, (1.83), p. 43, and Theorem 3.7, (3.39), p. 234, rendered | (3.39) for one parameter, with positive densities and dominating bounds for the regularity conditions and differentiation under the integral, and as a product so `I(θ) = 0` is allowed, as the header says; map row (b2) |
| `theories/Statistics/NeymanPearsonUnique.v` | differs, says so | the same, Theorem 7.1 (iii), p. 518, rendered | (iii) off the tie set `{p₁ = c p₀}`, where the printed (iii) claims `δ̃ = δ` a.e. everywhere, which fails on the tie set; the header says so |
| `theories/Measure/MeasureUnique.v` | differs, says so | Durrett, 5th ed. (version of 11 January 2019), Theorem A.1.5, p. 457, read 2026-11-08 | finite measures only; the header now gives edition and page and names `Measure/SigmaFiniteUnique` for the σ-finite statement |
| `theories/Statistics/NeymanPearsonLaws.v` | differs, says so | Gentle, *Theory of Statistics* (author's PDF, © 2000–2025), Theorem 7.1, printed p. 518 (PDF p. 536), rendered 2026-11-13 | parts (ii) and (iii) for two arbitrary laws, the common measure built; the test given by `c` and `γ` in place of a level `α`, (i) being `NeymanPearsonLevel`'s, (iii) off the tie set as `NeymanPearsonUnique`, `Univalence` and `ExcludedMiddle` now named; no remainder |
