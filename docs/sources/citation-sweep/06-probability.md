# Citation sweep, section 6: Probability and statistics

The sweep's verdicts for the files of section 6 of the concept map
([../../concept-map/06-probability.md](../../concept-map/06-probability.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Batch 23:

- Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, p. 25, the
  Portmanteau theorem's items 2 and 4: `∫ f dμₙ → ∫ f dμ` for bounded `f`
  continuous almost everywhere, and `μₙ(A) → μ(A)` for Borel `A` with
  `μ(∂A) = 0`; section 6, Convergence in distribution (b). Sort: in row
  (Convergence in distribution (c)).

Flajolet and Sedgewick, *Analytic Combinatorics* (book-site PDF, 2008/10/3), Artin, *The Gamma Function* (transl. Butler, 1964), van Handel's APC 550 notes (2016), Avigad, Hölzl and Serafin, arXiv 1405.7012v3, and Ross, arXiv 1109.1880v1 (batch 39):

- van Handel, Lemma 3.7 and Corollary 3.9, p. 51: Azuma's lemma for
  conditionally subgaussian increments, and Azuma–Hoeffding with
  `Aₖ ≤ Δₖ ≤ Bₖ`; section 6, Concentration (b1). Sort: row (Concentration
  (b1b)) added.
- van Handel, Example 3.10 and Theorem 3.11, p. 52: Hoeffding for averages;
  McDiarmid with variance proxy `¼ Σ ‖Dₖ f‖²`; section 6, Concentration (d).
  Sort: present, Probability/McDiarmidSharp (`mcdiarmid_subgaussian`) and
  Probability/Hoeffding (`hoeffding`, whose rescaling is the form for
  averages).
- Avigad, Hölzl and Serafin, pp. 25–26: Skorohod's theorem; a measure has
  countably many atoms; section 6, Convergence in distribution (c). Sort: row
  (Convergence in distribution (c2)) added.
- Ross, Proposition 3.21, p. 30: the zero-bias version of a sum; section
  6, The central limit theorem (c). Sort: row (The central limit theorem (c2))
  added.

Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), van Handel's APC 550 notes (2016-12-21), Vershynin, *High-Dimensional Probability*, first edition (author's PDF of 2024-05-20), Ross, arXiv 1109.1880v1, FormalML at `8ee433dc` (batch 133):

- Durrett, Theorem 2.1.8, p. 47: `X₁, …, Xₙ` are independent if their joint distribution function factors; section 6, Independence.
- Durrett, Theorem 2.1.11, p. 48: independent `(X₁, …, Xₙ)` has law `μ₁ × ⋯ × μₙ`; section 6, Independence.
- Durrett, Theorem 2.1.15, p. 49: `P(X + Y ≤ z) = ∫ F(z − y) dG(y)` for independent `X`, `Y`, and Theorem 2.1.16, p. 50, the density of the sum; section 6, Independence.
- Durrett, Example 2.1.14, p. 49: `E(XY) = EX EY` without independence; section 6, The strong law of large numbers (a).
- Durrett, Theorem 2.3.4, p. 69: a continuous `f` preserves convergence in probability, and for bounded `f`, `E f(Xₙ) → E f(X)`; section 6, Convergence in distribution (b).
- Durrett, Theorem 2.3.8, p. 70: i.i.d. with `E|Xᵢ| = ∞` gives `P(|Xₙ| ≥ n i.o.) = 1`, so `Sₙ/n` has no finite limit; section 6, The strong law of large numbers (c).
- Durrett, Theorem 2.4.5, p. 78: i.i.d. with `EX⁺ = ∞`, `EX⁻ < ∞` gives `Sₙ/n → ∞` almost surely; section 6, The strong law of large numbers (c).
- Durrett, Theorem 2.4.7, p. 78: the renewal theorem, `N_t/t → 1/μ` almost surely; section 6, The strong law of large numbers (c).
- Durrett, Theorem 4.2.12, p. 222: a non-negative supermartingale converges almost surely, with `E X ≤ E X₀`; section 6, Martingales (b2).
- Durrett, Example 4.2.13, p. 222: the stopped simple random walk converges almost surely but not in `L¹`; section 6, Martingales (b2).
- FormalML, `ProbTheory/Martingale.v` line 1023, `is_stopping_time_max`: the maximum of two stopping times is one; section 6, Martingales (a).
- van Handel, Remark 3.8, p. 51: a conditional sub-Gaussian bound on the moment generating function forces `E[Δₖ | Fₖ₋₁] = 0`; section 6, Concentration (b1b).
- van Handel, Problems 3.6 and 3.7, p. 53: bin packing, `P[|Bₙ − EBₙ| ≥ t] ≤ 2e^{−2t²/n}`; the supremum of a Rademacher process, where McDiarmid's proxy scales wrongly in `n`; section 6, Concentration (d).
- Vershynin, Theorem 2.2.5 and Exercise 2.2.8, p. 17: two-sided Hoeffding for weighted Rademacher sums, `2 exp(−t²/(2‖a‖²))`; boosting by majority vote with `N ≥ ln(1/ε)/(2δ²)`; section 6, Concentration (a).
- Vershynin, Theorems 2.8.1 and 2.8.2, Corollary 2.8.3, pp. 36–37, text: Bernstein for independent mean-zero sub-exponential variables, weighted and averaged; section 6, Concentration (c).
- Ross, p. 9, through his Proposition 1.2: `d_K(W, Z) ≤ (2/π)^{1/4} √(d_W(W, Z))`, the Kolmogorov distance from the Wasserstein one; section 6, The central limit theorem (c).

StatProofBook at `c93146bf`, FormalML at `8ee433dc`, Axler, *Measure, Integration & Real Analysis* (2020), Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019) (batch 136):

- StatProofBook P12 (bayes-rule): for mutually exclusive `A₁`, `A₂`, `p(A₁|B)/p(A₂|B) = p(B|A₁)/p(B|A₂) · p(A₁)/p(A₂)`, posterior odds as the Bayes factor times the prior odds; section 6, Probability axioms and elementary theorems.
- StatProofBook P105 (logreg-pnlo): in logistic regression the log-odds are `lᵢ = log_b [p(xᵢ|yᵢ=1) p(yᵢ=1) / (p(xᵢ|yᵢ=0) p(yᵢ=0))]`, by Bayes' theorem; no file proves it since its citation moved to P72; section 6, Model evidence.
- StatProofBook P305 (mlr-mll), eq. (v2): `MLL(m) = -(n/2) log(wRSS/n) - (n/2)[1 + log 2π] - ½ log|V|` for `ε ~ N(0, σ²V)`; section 6, Goodness of fit and maximum log-likelihood.
- StatProofBook P319 (prob-exh2), proof: `p(B₁ ∪ … ∪ Bₙ) = Σᵢ p(Bᵢ) − Σ_{i<n} p(Bᵢ ∩ ⋃_{j>i} Bⱼ)` for any events; section 6, Probability axioms and elementary theorems.
- Axler, *Measure, Integration & Real Analysis* (2020), 7.23, p. 205: a sequence converging in `Lᵖ` has a subsequence converging almost everywhere, for `1 ≤ p ≤ ∞`; section 6, `Lᵖ` spaces of random variables (a4).
- Axler (2020), Exercise 7A.9, p. 206: 7.20 also holds for `p ∈ (0, 1)`; section 6, `Lᵖ` spaces of random variables (a4).
- Axler (2020), Exercise 7A.10, p. 206: 7.23 also holds for `p ∈ (0, 1)`; section 6, `Lᵖ` spaces of random variables (a4).
- FormalML, `ProbTheory/RandomVariableLinf.v` line 568, `Linfty_norm_const`: `‖c‖∞ = |c|` on a probability space; section 6, `Lᵖ` spaces of random variables (a3).
- FormalML, `ProbTheory/RandomVariableLpR.v` line 230, `IsLp_bounded`: `|X|ᵖ ≤ Y` with `Y` integrable gives `X ∈ Lᵖ`; section 6, `Lᵖ` spaces of random variables (a1).
- FormalML `utils/RealAdd.v` line 1691, `power_Ropp`: `power x (−y) = / power x y` for `0 < x`; section 6, `Lᵖ` spaces (a1).
- FormalML `utils/RealAdd.v` line 1798, `power_lt`: `power x y < power x z` for `1 < x`, `y < z`; section 6, `Lᵖ` spaces (a1).
- FormalML `utils/RealAdd.v` line 1838, `power_eq_inv`: `power x n = power y n` gives `x = y` for `n ≠ 0`, `x, y ≥ 0`; section 6, `Lᵖ` spaces (a1).
- FormalML `utils/RealAdd.v` lines 1850, 1932, `power_pow`, `power_sqrt`: `power x (INR n) = xⁿ` for `0 < x`; `power x (/2) = sqrt x` for `0 ≤ x`; section 6, `Lᵖ` spaces (a1).
- FormalML `utils/RealAdd.v` line 2009, `derivable_pt_lim_abs_power2'`: the derivative of `|x|^y` at `0 ≤ x` is `y · x^(y−1)` for `1 < y`; section 6, `Lᵖ` spaces (a1).
- FormalML `utils/RealAdd.v` line 2094, `power_scale_le`: `(a x)ᵉ ≤ a xᵉ` for `1 ≤ e`, `a ∈ [0, 1]`, `0 < x`; section 6, `Lᵖ` spaces (a1).
- FormalML `utils/RealAdd.v` line 2228, `power_abs_ineq`: `|x + y|ᵖ ≤ 2ᵖ (|x|ᵖ + |y|ᵖ)` for every `0 ≤ p`; section 6, `Lᵖ` spaces (a1).
- Durrett, Exercise 2.3.19, p. 76: independent Poisson `Xₙ` with `Σ λₙ = ∞` give `Sₙ/ESₙ → 1` almost surely; section 6, The strong law of large numbers (b).
- Durrett, Exercise 2.3.20, p. 76: St. Petersburg plays have `lim sup Xₙ/(n log₂ n) = ∞` almost surely, so `Sₙ/(n log₂ n) → 1` fails almost surely; section 6, The strong law of large numbers (c).

StatProofBook at `c93146bf` (batch 209):

- StatProofBook P375 (anova1-repara), parts 1 and 2: the one-way model
  `yᵢⱼ = μᵢ + εᵢⱼ` rewritten as `yᵢⱼ = μ + δᵢ + εᵢⱼ` with
  `Σᵢ (nᵢ/n) δᵢ = 0` has `δᵢ = μᵢ − μ`, and OLS estimates `δ̂ᵢ = ȳᵢ − ȳ`,
  `μ̂ = ȳ`; section 6, One-way ANOVA (c).
- StatProofBook P169 (wald-mean) and P170 (wald-var): `X ~ Wald(γ, α)` has
  `E(X) = α/γ` and `Var(X) = α/γ³`; section 6, Method of moments (b).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Probability/Ramp.v` | matches | none | cites no work |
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
| `theories/Probability/SubGaussian.v` | source unread | Lattimore and Szepesvári, Lemma 5.4 (b), p. 78, rendered; Vershynin, *High-Dimensional Probability*, first edition (2018), section 2.5, Proposition 2.5.2, p. 24, text; Boucheron, Lugosi and Massart, section 2.3, Lemma 2.2, closed | `subgaussian_scal` matches Lemma 5.4 (b); the tails and Hoeffding's lemma are cited to the closed book, joining the backlog line of 2026-11-08 that asks for it; section 2.5 has the equivalences with unnamed constants, not the variance proxy |
| `theories/StatsBook/Anova1F.v` | overstated, reworded | StatProofBook P370 (anova1-f), page read 2026-11-08 | P370 is `F ~ F(k-1, n-k)` under `H₀`; this is the two-term partition only; ledger said the non-empty hypothesis dropped where the one on each group is kept; remainder a map row |
| `theories/StatsBook/BinPmf.v` | overstated, reworded | StatProofBook P97 (bin-pmf), page read 2026-11-08 | P97 derives the mass function of a variable `Bin(n, p)`; this proves the formula a mass function; remainder a map row |
| `theories/StatsBook/LogregLonp.v` | overstated, reworded | StatProofBook P72 (logreg-lonp), page read 2026-11-08 | the step `p = b^l / (1 + b^l)` of P72's proof at base `e`, not the theorem; remainder a map row |
| `theories/StatsBook/MeanMse.v` | overstated, reworded | StatProofBook P469 (mean-mse), page read 2026-11-08 | moments as reals, a minimiser not the unique one; author corrected from Soch to Balkus; remainder a map row |
| `theories/Measure/LpSpaceComplete.v` | matches | FormalML at 8ee433dc, `ProbTheory/RandomVariableLinf` `LiRRVq_Linf_sequential_complete` line 2107 read 2026-11-08 | cites no numbered result; sequences for filters and choice named in the header |
| `theories/Probability/UpcrossingInequality.v` | matches | FormalML at 8ee433dc, `ProbTheory/MartingaleConvergence` `upcrossing_inequality` lines 1959-1963 read 2026-11-08 | cites no numbered result; `a < b` dropped, as the header says |
| `theories/Probability/BorelCantelli.v` | matches | none | cites section 2.3 only; Theorems 2.3.1 and 2.3.7 (pp. 68, 70) agree, and the header already names the product bound used in place of the exponential |
| `theories/Probability/Etemadi.v` | matches | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), Theorem 2.4.1, p. 76, rendered 2026-11-12 | pairwise independent, identically distributed, `E\|X\| < ∞`, as in 2.4.1; Etemadi's paper (1981) is closed, and Durrett carries the statement |
| `theories/Probability/EtemadiBounds.v` | matches | the same, proof of Theorem 2.4.1, pp. 76–77, rendered 2026-11-12 | the Chebyshev step summed along `k(n) = [αⁿ]`, here `index j`, with `C` for `4(1-α⁻²)⁻¹` and `2` for `4`; cited for the argument |
| `theories/Probability/EtemadiNonneg.v` | matches | the same, proof of Theorem 2.4.1, pp. 76–78, rendered 2026-11-12 | the case `Xₙ ≥ 0` the proof reduces to (p. 77), named in the header |
| `theories/Probability/FiniteLebesgue.v` | matches | none | cites section 1.6 only |
| `theories/Probability/Independence.v` | matches | none | cites section 2.1 only |
| `theories/Probability/IndependentBlock.v` | wrong result or page | the same, Theorems 2.1.10, 2.1.12, 2.1.13, pp. 47–49, rendered 2026-11-12 | cited 2.1.12 (two variables) for the `N`-fold product, which is 2.1.13 (b) for `h k ∘ g k`; header and ledger note 30 now say so and name that every `h k ∘ g k` is integrable |
| `theories/Probability/IndependentComplements.v` | matches | none | cites section 2.1 only |
| `theories/Probability/IndependentLeaveOut.v` | wrong result or page | the same, Theorems 2.1.7, 2.1.9, 2.1.10, 2.1.12, pp. 46–48, rendered 2026-11-12 | cited 2.1.7 (π-systems); the statement is 2.1.10 with two groups and 2.1.12's product formula, `leave_out_moments` its case `v y = y, y²` with bounded continuous `u`; header and ledger note 45 corrected |
| `theories/Probability/IndependentNonneg.v` | overstated, reworded | the same, Theorem 2.1.12, p. 48, rendered 2026-11-12 | only the product formula, for factors non-negative and integrable (Durrett's non-negative case needs no integrability); the first part, `E h(X, Y)` as a double integral, not stated; header and ledger note 15 now name both |
| `theories/Probability/IndependentProduct.v` | overstated, reworded | the same, Theorem 2.1.12, p. 48, rendered 2026-11-12 | only the product formula's integrable case; the first part not stated; header and ledger note 16 now say so |
| `theories/Probability/IndependentSelection.v` | wrong result or page | the same, Theorems 2.1.7, 2.1.9, 2.1.10, pp. 46–47, rendered 2026-11-12 | cited 2.1.7 and 2.1.12; the statement is 2.1.9 with two groups (the selected terms below `n`, and `f j`), by 2.1.7's π-λ argument; `measurable_select_term` a step of 2.1.10's proof; header and ledger note 51 corrected |
| `theories/Probability/IndependentSeqNonneg.v` | wrong result or page | the same, Theorem 2.1.13, p. 49, rendered 2026-11-12 | cited 2.1.12; it is 2.1.13 (a) with every `g k` integrable added (Durrett's (a) allows infinite expectations); header and ledger note 50 corrected |
| `theories/Probability/IndependentSeqSimple.v` | wrong result or page | the same, Theorems 2.1.12, 2.1.13, pp. 48–49, rendered 2026-11-12 | cited 2.1.12; it is 2.1.13 (b) where each factor is a simple `φ k` of `g k`, a step of the library's own; header and ledger note 49 corrected |
| `theories/Probability/IndependentSimple.v` | differs, says so | the same, Theorem 2.1.12, p. 48, rendered 2026-11-12 | the header says "for indicators and simple functions" |
| `theories/Probability/MarkovIntegral.v` | overstated, reworded | the same, Theorem 1.6.4 and (1.6.1), pp. 29–30, rendered 2026-11-12 | `markov` is 1.6.4's outer inequality for `f` itself on any event where `t ≤ f`, integrability added, the middle term not stated; `chebyshev` is (1.6.1) for `f - E f`; header and ledger note 13 now say so |
| `theories/Probability/StrongLawIID.v` | matches | the same, Theorem 2.3.5, p. 69, rendered 2026-11-12 | i.i.d. weakened to pairwise independence with equal laws, which the header names |
| `theories/Probability/Truncation.v` | wrong result or page | the same, Lemmas 2.4.2–2.4.4 and the proof of Theorem 2.4.1, pp. 76–77, rendered 2026-11-12 | cited Lemmas 2.4.3–2.4.4 for all three parts: the tail-sum bound is in the proof of 2.4.2, `E (truncate) → E h` the dominated convergence step of 2.4.1's proof, the middle part 2.4.3 with `E Yₖ²` for `var Yₖ` and `2` for `4`, for one `h ≥ 0` kept where `h < k`; header and ledger note 22 corrected |
| `theories/Probability/UnionBound.v` | matches | none | cites section 1.1 only |
| `theories/Probability/VarianceSum.v` | overstated, reworded | the same, Theorem 2.2.1, p. 56, rendered 2026-11-12 | assumes pairwise independence where 2.2.1 needs only uncorrelated variables; header and ledger note 17 now say so |
| `theories/Probability/Filtration.v` | overstated, reworded | FormalML at `8ee433dc`, `ProbTheory/Martingale.v` lines 845–1003 (`IsStoppingTime` 883, `is_stopping_time_as_alt` 890, `is_stopping_time_min` 1003), read 2026-11-12 | upstream defines stopping times by `{τ = n}`; here by `{τ ≤ n}`, upstream's `is_stopping_time_alt`, with one direction of `is_stopping_time_as_alt`; header and ledger row now say so; remainder row Martingales (a2) |
| `theories/Probability/LpRandom.v` | overstated, reworded | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLpR.v` lines 244 and 418, read 2026-11-12 | `IsLp_down_le` allows the smaller exponent `0`; here it is positive; header and ledger row now name it |
| `theories/Probability/Martingale.v` | overstated, reworded | FormalML at `8ee433dc`, `ProbTheory/Martingale.v` lines 32, 128–560, read 2026-11-12 | the header gave the submartingale condition as an equivalence, of which one direction is proved; the negation lemmas one direction each where upstream has iffs; header and ledger note 55 reworded; remainder row Martingales (a2) |
| `theories/Probability/MartingaleConvergence.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/MartingaleConvergence.v` lines 2517, 2864; Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), Theorems 4.2.10–4.2.11, pp. 221–222, rendered 2026-11-12 | the hypothesis bounds `E \|Yₙ\|` where both bound the positive parts, as the header says; remainder row Martingales (b2b) |
| `theories/Probability/OptionalStopping.v` | overstated, reworded | FormalML at `8ee433dc`, `ProbTheory/MartingaleStopped.v` lines 491–760, read 2026-11-12 | upstream bounds `τ ≤ N` almost surely, here everywhere; header and ledger row now name it; remainder row Martingales (a4) |
| `theories/Probability/Oscillation.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/MartingaleConvergence.v` lines 2748–2756, 2850–2880, read 2026-11-12 | no extended limits, grid points for rationals; both named |
| `theories/Probability/StoppedProcess.v` | overstated, reworded | FormalML at `8ee433dc`, `ProbTheory/Martingale.v` lines 1357–1551, `MartingaleStopped.v` 47–459, read 2026-11-12 | upstream's `martingale_transform` starts at `0`, this at `Y 0`; header and ledger row now name it; remainder row Martingales (a3) |
| `theories/Probability/UpcrossingCount.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/MartingaleConvergence.v` lines 2467, 2748, read 2026-11-12 | an automaton in place of upcrossing times, named |
| `theories/Probability/UpcrossingStates.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/MartingaleConvergence.v` lines 61, 169, read 2026-11-12 | the automaton; `(Y - a)⁺` by integrals, not Jensen; named |
| `theories/Probability/Upcrossings.v` | wrong result or page | FormalML at `8ee433dc`, `ProbTheory/MartingaleConvergence.v` lines 47–160, 1932; Durrett, 5th edition (version of January 11, 2019), pp. 220–221, `H_m` and Theorem 4.2.10, rendered 2026-11-12 | "the automaton as in Durrett, Theorem 4.2.10": Durrett builds `H_m` from upcrossing times, and the file proves the step `(b - a) Uₙ ≤ (H · Y)ₙ` of 4.2.10's proof; header, ledger note 60 and map row (b1) corrected |
| `theories/Probability/Conditional.v` | matches | none | Mathlib modules for statement shapes only |
| `theories/Probability/Expectation.v` | matches | none | cites no numbered result |
| `theories/Probability/FiniteSpace.v` | matches | none | statement shapes only |
| `theories/Probability/ConvergenceInProbability.v` | differs, says so | Mathlib at `56a0058`, `MeasureTheory/Function/ConvergenceInDistribution.lean` lines 175, 192, read 2026-11-12 | both names exist; the limit law and the proof by distribution functions are named |
| `theories/Probability/Slutsky.v` | overstated, reworded | the same, lines 309, 329, 341, read 2026-11-12 | real-valued only, the limit on the same space, the sum and product images without the pair, unnamed before; header and ledger note 43 now name them; remainder row Convergence in distribution (b2) |
| `theories/Probability/Azuma.v` | source unread | Williams, *Probability with Martingales*, E14.2, and Boucheron, Lugosi and Massart, Lemma 2.2, closed | |
| `theories/Probability/CondExpIndependent.v` | source unread | Williams, section 9.7, closed | |
| `theories/Probability/MartingaleDifference.v` | source unread | Williams, section 9.7; Boucheron, Lugosi and Massart, Theorem 2.8 and Lemma 2.2, closed | |
| `theories/Probability/DensityMeasure.v` | source unread | Folland, *Real Analysis*, Theorem 2.28 and section 10.1, closed | |
| `theories/Probability/DistributionFunction.v` | source unread | Folland, sections 1.5 and 10.1, closed | sections only |
| `theories/Probability/LebesgueExpectation.v` | overstated, reworded | Durrett, 5th edition (version of January 11, 2019), Theorem 1.6.9, p. 32, rendered 2026-11-12; Folland, section 10.1, closed | proves 1.6.9's case `S = R` only; header and ledger note 10 now say so and point to `Measure/ChangeOfVariables` |
| `theories/Probability/ProbabilityMeasure.v` | source unread | Folland, sections 1.3 and 10.1, closed | sections only |
| `theories/Probability/RandomVariable.v` | source unread | Folland, section 10.1, closed | sections only |
| `theories/Probability/DensityKL.v` | matches | none | Cover and Thomas, chapter 8, for the statements only, no numbered result |
| `theories/Probability/DiffEntropy.v` | matches | none | the same |
| `theories/Probability/NormalEntropy.v` | matches | none | the same |
| `theories/Probability/StrongLaw.v` | overstated, reworded | Durrett, 5th edition (version of January 11, 2019), Theorem 2.3.5, p. 69, rendered 2026-11-12; Chung, Theorem 5.1.2, closed | 2.3.5 is the i.i.d. case with `E X⁴ < ∞` by a fourth-moment bound, not this theorem; the header now says how they differ and that `StrongLawIID` derives 2.3.5 |
| `theories/Probability/StrongLawBounds.v` | source unread | Chung, *A Course in Probability Theory*, Theorem 5.1.2, closed | |
| `theories/Probability/Hoeffding.v` | overstated, reworded | Vershynin, *High-Dimensional Probability*, first edition (author's PDF of 2024-05-20), Theorem 2.2.6, p. 17, rendered 2026-11-12; Boucheron, Lugosi and Massart, Theorem 2.8, closed | strict `a_k < b_k` where Vershynin allows equality, an independent sequence, `t ≥ 0`; header and ledger note 31 now name them |
| `theories/Probability/DoobProcess.v` | matches | van Handel, APC 550 notes (version of 2016-12-21), section 3.2, the proof of Theorem 3.11, p. 52, rendered 2026-11-12 | cited for the route only; the conditional-expectation difference is named |
| `theories/Probability/DoobMartingale.v` | matches | the same | as for `DoobProcess` |
| `theories/Probability/McDiarmid.v` | overstated, reworded | the same, Theorem 3.11, p. 52, and Corollary 3.9, p. 51, rendered 2026-11-12 | the weaker constant was named; the header and ledger note 58 now also say the sub-Gaussian part is not proved and `c i > 0`, `Σ cᵢ² > 0` are added |
| `theories/Probability/McDiarmidIncrement.v` | wrong result or page | the same, Lemma 3.7 and Corollary 3.9, p. 51, Theorem 3.11, p. 52, rendered 2026-11-12 | put Corollary 3.9 on p. 52, not 51; now cited as one step of Theorem 3.11's proof, for the Doob martingale only |
| `theories/Probability/McDiarmidSharp.v` | wrong result or page | the same, Corollary 3.9, p. 51, Theorem 3.11, p. 52, rendered 2026-11-12 | Corollary 3.9's page corrected; proves Theorem 3.11's tail, with `c i > 0` added, now named in the header and ledger note 59 |
| `theories/Probability/BernsteinInequality.v` | overstated, reworded | Vershynin, *High-Dimensional Probability*, first edition (author's PDF of 2024-05-20), Theorem 2.8.4 and Exercises 2.8.5, 2.8.6, p. 38, rendered 2026-11-12 | "the book's is the case `v = σ²`" fails for `σ² = 0`, since `v > 0` is required; the header and ledger note 60 now name it |
| `theories/Probability/CentralLimit.v` | overstated, reworded | Ross, arXiv 1109.1880v1, Theorem 3.2 and the remark after it, p. 10, Lemmas 3.3 and 3.4, pp. 10–11, rendered 2026-11-12 | Theorem 3.2 bounds the Wasserstein distance; `clt_bound` bounds each bounded `h` with bounded `h'`, its constant depending on them; the remark mentions the third-moment form without stating it. Header and ledger note 46 reworded |
| `theories/Probability/SteinStep.v` | overstated, reworded | the same, Lemma 3.4, (3.5), p. 11, and the remark, p. 10, rendered 2026-11-12 | the second term `B₂ / √n` replaces (3.5)'s `‖f'‖ √(Σ E Xᵢ⁴) / n`; header and ledger note 54 now name it |
| `theories/Probability/NormalTail.v` | overstated, reworded | the same, Lemma 2.5, p. 9, rendered 2026-11-12 | "following Lemma 2.5" overstated: Ross refers its proof to Chen, Goldstein and Shao; the file is a step towards those bounds. Header and ledger note 44 reworded |
| `theories/Probability/SteinBounded.v` | overstated, reworded | the same | item 1 only, with constants `2` and `3` against `√(π/2)` and `2`; item 2 not proved; header reworded |
| `theories/Probability/SteinSolution.v` | overstated, reworded | the same | the existence, item 1 with cruder constants and a second-derivative bound in another form; item 2's bounds through `‖h'‖` not proved; header and ledger note 44 reworded |
| `theories/Probability/StepApprox.v` | wrong result or page | Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, pp. 25–26, rendered 2026-11-12 | the paper's continuous step functions approximate the indicator of `(-∞, x]`, for condition 3 to 1; this file's piecewise-constant approximation of a bounded `g` is not from the paper; header reworded |
| `theories/Probability/WeakConverse.v` | wrong result or page | the same | the quoted step-function phrase belongs to 3 → 1, not 1 → 3, which the paper takes through Skorohod's theorem; header and ledger note 42 corrected, the statement's citation kept |
| `theories/Probability/BinomialMoments.v` | matches | none | cites no numbered result |
| `theories/Probability/Density.v` | matches | none | cites no numbered result |
| `theories/Probability/ExponentialDensity.v` | matches | none | cites no numbered result |
| `theories/Probability/FiniteSelection.v` | matches | none | cites no numbered result; the ledger's Durrett sections 1.1, 2.1, 2.3 are a statement list |
| `theories/Probability/Markov.v` | matches | none | cites no numbered result |
| `theories/Probability/NormalDensity.v` | matches | none | cites no numbered result |
| `theories/Probability/NullEvents.v` | matches | none | cites no numbered result; names the first Borel–Cantelli lemma, unnumbered |
| `theories/Probability/UniformDensity.v` | matches | none | cites no numbered result |
| `theories/Probability/WeakLaw.v` | matches | none | cites no numbered result |
| `theories/Analysis/BoundedDifferences.v` | overstated, reworded | van Handel, APC 550 notes (version of 2016-12-21), section 3.2, Theorem 3.11 and its proof, p. 52, rendered 2026-11-12 | "following the proof of Theorem 3.11": the proof states neither the splices nor the telescoping bounds (it takes `E f` to exist); the header now says `gc` is his `‖Dᵢ f‖∞ ≤ cᵢ`, the splices carry his conditioning for `DoobProcess`, and section 2's bounds are not in the proof; the rest of 3.11 is in Concentration (b2a2), (b2b), (d) |
| `theories/Analysis/BoundedOscillation.v` | matches | none | cites no work |
| `theories/Analysis/Cesaro.v` | matches | none | cites no work |
| `theories/Analysis/DerivativeBound.v` | matches | none | cites no numbered result; "textbook statements" |
| `theories/Analysis/ExpBernsteinBound.v` | matches | Vershynin, *High-Dimensional Probability*, first edition (author's PDF of 2024-05-20), Theorem 2.8.4 and Exercise 2.8.5 with its hint, p. 38, rendered 2026-11-12 | `exp_bernstein_bound` is the hint's inequality `e^z ≤ 1 + z + (z²/2)/(1 − \|z\|/3)` for `\|z\| < 3`, as stated |
| `theories/Analysis/ExpPolyDecay.v` | matches | none | cites no work; the ledger says "textbook statements" |
| `theories/Analysis/GaussianTail.v` | matches | none | cites no numbered result; the ledger's Cover and Thomas, chapter 8, is a statement list |
| `theories/Analysis/GeometricIndices.v` | matches | none | cites no numbered result; Etemadi (1981) named only for the use of geometric indices |
| `theories/Analysis/GeometricInterpolation.v` | differs, says so | Durrett, *Probability: Theory and Examples*, 5th edition (version of January 11, 2019), the proof of Theorem 2.4.1, pp. 77–78, rendered 2026-11-12 | the last step of 2.4.1's proof, for a deterministic `T`, with the indices `index j n` and `γ = 1 + 2/(j + 1)` where Durrett has `[αⁿ]` for every `α > 1`; the header and ledger note 39 say both; the rest of 2.4.1 is `Probability/Etemadi` |
| `theories/Analysis/HoeffdingBound.v` | source unread | Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013), Lemma 2.2, closed | the real inequality behind Hoeffding's lemma, cited "for the statement"; backlog line extended |
| `theories/Analysis/ImproperAlgebra.v` | matches | none | cites no numbered result; the ledger's Cover and Thomas, chapter 8, is a statement list |
| `theories/Analysis/ImproperPiecewise.v` | matches | none | cites no work; the ledger says "textbook statements" |
| `theories/Analysis/ImproperSubstitution.v` | matches | none | cites no numbered result; the ledger's Cover and Thomas, chapter 8, is a statement list |
| `theories/Analysis/IntegralPiecewise.v` | matches | none | cites no work; the ledger says "textbook statements" |
| `theories/Analysis/InverseSquares.v` | matches | none | cites no work |
| `theories/Analysis/LimitAtInfinity.v` | matches | none | cites no numbered result; "textbook statements" |
| `theories/Analysis/MonotoneContinuity.v` | matches | Avigad, Hölzl and Serafin, arXiv 1405.7012v3, section 4.1, p. 26, rendered 2026-11-12 | cited for the need of a continuity point in any open interval, which p. 26 states and meets by `countable_atoms`; the different proof (nested intervals) is named |
| `theories/Analysis/PowerContinuity.v` | overstated, reworded | FormalML at `8ee433dc`, `utils/RealAdd.v` lines 1978–2010 (`derivable_pt_lim_power'`), read 2026-11-12 | upstream's lemma is the derivative `y · power x (y − 1)` at `0 < x` for every exponent; here continuity only, for `e > 0`; header and ledger row now say so; remainder (a1d) |
| `theories/Analysis/RealPower.v` | overstated, reworded | FormalML at `8ee433dc`, `utils/RealAdd.v` section `power`, lines 1651–2273, read 2026-11-12 | upstream's `power_inv_cancel` and `inv_power_cancel` take `e ≠ 0`; here (`power_cancel_inv`, `power_inv_cancel`) `0 < e`; header and ledger note 2 now say so; remainder (a1b) |
| `theories/Analysis/SquareSums.v` | matches | none | cites no work |
| `theories/Analysis/Young.v` | overstated, reworded | FormalML at `8ee433dc`, `utils/RealAdd.v` lines 1268, 2146–2227, 2342, 2622–2692, read 2026-11-12 | upstream's `power_convex` is on all of `R`, here for `x, y ≥ 0`; `power_ineq_convex` has the constant `2^(p−1)`, `power_sum_le` has `2ᵉ`; header and ledger note 3 now say so; remainder (a1c) |
| `theories/LinearAlgebra/Symmetric.v` | wrong result or page | Mathlib at `56a0058`, `LinearAlgebra/Matrix/Symmetric.lean`, `NonsingularInverse.lean`, `Hermitian.lean`, read 2026-11-12 | `Matrix.IsSymm.transpose_mul_mul` does not exist at `56a0058`; the header now names `IsSymm.inv` and the Hermitian `isHermitian_conjTranspose_mul_mul` for `Bᵀ W B` |
| `theories/Statistics/LinearRegression.v` | wrong result or page | Mathlib at `56a0058`, `LinearAlgebra/Matrix/NonsingularInverse.lean`, `Hermitian.lean`, read 2026-11-12 | `Matrix.transpose_mul_mulVec_eq_iff` does not exist at `56a0058`; dropped from the header and ledger note 26 |
| `theories/Measure/AELimit.v` | source unread | Folland, *Real Analysis*, sections 2.1–2.2, Proposition 2.7 and the remarks after Proposition 2.11, closed | original; no other citation |
| `theories/Measure/AlmostEverywhere.v` | source unread | Folland, section 2.2, Proposition 2.16, Theorem 1.9, closed | original; no other citation |
| `theories/Measure/Borel.v` | source unread | Folland, sections 1.2 and 2.1, Corollary 2.2, closed | original; no other citation |
| `theories/Measure/CondExpL1.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/ConditionalExpectation.v` lines 25–48, 5492, 5565, 5665, 6060, read 2026-11-12 | on the quotient `L¹`, by unique choice; "real-valued, the integrable case only" is named, where `Condexp_id` takes every `G`-measurable `f`; remainder (b2b) |
| `theories/Measure/CondExpL1Exists.v` | differs, says so | the same, lines 5245, 5492, 5565 | `Condexp_cond_exp` also asks `f` integrable; mere existence and the `L¹` limit of truncations are named; no remainder (`CondExpL1` gives the function on classes) |
| `theories/Measure/CondExpL1Laws.v` | overstated, reworded | the same, lines 2946, 4199, 5680, 5806, 5824, 5887 | it cited `is_cond_rle_abs` (`\|E f\| ≤ E\|f\|` almost everywhere) but proves only `∫ \|E u\| ≤ ∫ \|u\|`; header and ledger note 41 now say so; remainder (b2c) |
| `theories/Measure/CondExpL2.v` | matches | the same, lines 4233–4268 | the projection's nearest-point property is section 12's `ortho_proj_nearest`; the setting change is named |
| `theories/Measure/CondExpOrder.v` | matches | the same, lines 4667, 4739 | the hypotheses are weakened to almost everywhere (a generalisation); the test function is named |
| `theories/Measure/CondExpPos.v` | differs, says so | the same, lines 485, 4199, 5348, 5467, 6499 | a relation with mere existence in place of a function, named; `[0, ∞]`-valued `f` is a generalisation |
| `theories/Measure/CondExpPosExists.v` | differs, says so | the same, lines 5245, 5348 | mere existence and running maxima, named |
| `theories/Measure/CondExpPosFactor.v` | differs, says so | the same, lines 6032–6050 | integrals against `h` in place of `NonNegCondexp_factor_out`'s equation, named; remainder (b5b) |
| `theories/Measure/CondExpSets.v` | differs, says so | the same, lines 4527, 4583, 4596, 5718 | the `L²` case of `Condexp_Expectation` (which is for integrable `f`), named by the file's `L²` setting; finite measure in place of a probability |
| `theories/Measure/CondExpTower.v` | differs, says so | the same, lines 4199, 5978 | `Condexp_factor_out` takes any `G`-measurable `g` with `f`, `f g` integrable; here bounded `g` in `L²`, named; remainder (b5b) |
| `theories/Measure/CondExpVector.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/VectorConditionalExpectation.v` lines 32, 97, read 2026-11-12 | vectors of `L¹` classes; on functions mere existence by finite choice, named |
| `theories/Measure/CondExpVectorLaws.v` | matches | the same, lines 163, 204, 275, 692 | the cited laws componentwise on classes; factor-out and Jensen named as not ported |
| `theories/Measure/EssentialSup.v` | matches | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLinf.v` lines 33–46, 150, 314, 627–646, 977, read 2026-11-12 | real infimum of the non-negative bounds for `Glb_Rbar`, named |
| `theories/Measure/ExtendedSets.v` | matches | FormalML at `8ee433dc`, `ProbTheory/ConditionalExpectation.v` lines 204, 485, read 2026-11-12 | comparison by `≤` of the set integrals generalises upstream's; the grid sets are named |
| `theories/Measure/ExtendedToReal.v` | source unread | Folland, sections 1.3 and 2.1, closed | sections only |
| `theories/Measure/Holder.v` | source unread | Folland, Theorem 6.2, closed | FormalML is cited only as not stating Hölder |
| `theories/Measure/IntegrableSets.v` | differs, says so | the same as ExtendedSets, lines 25–48, 882, 1459 | upstream's candidates are `[−∞, ∞]`-valued and not assumed integrable; "real-valued integrable functions" is named; remainder (b2b) |
| `theories/Measure/IntegrableTruncation.v` | differs, says so | the same, line 4608 | `f 1_{\|f\| ≤ n}` of an integrable `f` for `min f n` of a non-negative one, named; a proof device, no remainder |
| `theories/Measure/IntegralAE.v` | source unread | Folland, Proposition 2.16, Theorem 6.7, section 6.1, closed | original; no other citation |
| `theories/Measure/L2Hilbert.v` | matches | FormalML at `8ee433dc`, `ProbTheory/RandomVariableL2.v` line 725, read 2026-11-12 | section 12's classes; completeness under `HasTrChoice 0 nat`, named |
| `theories/Measure/L2Inner.v` | matches | the same, lines 43–74, 270, 564 | domination by `f² + g²`; the indicators are original, named |
| `theories/Measure/L2Sub.v` | matches | FormalML at `8ee433dc`, `ProbTheory/OrthoProject.v` lines 29, 252, 583, 639, read 2026-11-12 | closed (upstream also proves `complete_subset`), by sequences, named |
| `theories/Measure/LinfComplete.v` | matches | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLinf.v` lines 1889, 2085, read 2026-11-12; Folland, Theorem 6.8, closed | the verdict rests on `Linf_sequential_complete`; Folland is unread |
| `theories/Measure/LinfIntegrable.v` | overstated, reworded | the same, lines 604, 651, 748, 759–777, 857, 921 | it cited `IsLinfty_const` (any constant); it proves `islinf_zero` only; header and ledger row now say so; remainder (a2b) |
| `theories/Measure/LinfSpace.v` | matches | the same, lines 1424–1630 | quotient, metric and the norm laws as upstream, encodings named |
| `theories/Measure/LpComplete.v` | differs, says so | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLpR.v` line 2637; Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020), author's PDF dated 12 June 2026, 7.20, p. 204, rendered 2026-11-12; Folland, Theorem 6.6, closed | Axler's `f` takes values in `F`, `R` or `C`; "real-valued functions and `p < ∞`" is named, as are functions rather than the quotient; the verdict rests on Axler and FormalML; remainder (a4b) |
| `theories/Measure/LpIntegrable.v` | overstated, reworded | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLpR.v` lines 54, 204–228, 321–370, 437, read 2026-11-12 | `IsLp_plus` holds for every `p ≥ 0`, here `1 ≤ p`; `IsLp_const` takes any constant, here `0` only; neither was in Changes; header and ledger note 4 reworded; remainder (a2b) |
| `theories/Measure/LpModule.v` | overstated, reworded | the same, lines 662–950 | `LpRRVq_ModuleSpace` is for every `p ≥ 0`, here `1 ≤ p`; header and ledger note 18 reworded; remainder (a2b) |
| `theories/Measure/LpSpace.v` | overstated, reworded | the same, lines 467–650, 662–950, 2054–2084 | `LpRRVq_plus` is for every `p ≥ 0`, here `1 ≤ p` throughout; header and ledger note 6 reworded; remainder (a2b) |
| `theories/Measure/LpSums.v` | matches | the same, line 1922 | Minkowski for finite sums as a `[0, ∞]` bound, named |
| `theories/Measure/LpTelescope.v` | matches | the same, lines 1922, 2555, 2848; Folland, Theorem 6.6, closed | general tail bounds `B k` generalise upstream's `1/2ⁿ` gaps; Folland is cited for the argument only and is unread |
| `theories/Measure/Minkowski.v` | matches | the same, lines 1062–1175 | `1 ≤ p` as upstream; the proof route is named |
| `theories/Measure/Pushforward.v` | source unread | Folland, section 2.1, closed | section only |
| `theories/Measure/SubSigma.v` | matches | FormalML at `8ee433dc`, `ProbTheory/OrthoProject.v` line 234, read 2026-11-12 | the integral comparisons behind `prob_space_sa_sub` |
| `theories/Measure/WithDensity.v` | source unread | Folland, section 2.2, Exercise 2.14, closed | original; no other citation |
| `theories/StatsBook/AiccAic.v` | differs, says so | StatProofBook P316 (aicc-aic) at `c93146bf`, page read 2026-11-12 | the index runs over the sample size less `2k + 3`; the header says the denominator is offset and the ledger says `Un_cv`; AIC a real constant as on the page; no remainder |
| `theories/StatsBook/AiccMll.v` | matches | StatProofBook P315 (aicc-mll) at `c93146bf`, page read 2026-11-12 | an identity of reals; `n - k - 1 ≠ 0` is implicit on the page |
| `theories/StatsBook/Anova1Fols.v` | overstated, reworded | StatProofBook P377 (anova1-fols) at `c93146bf`, page read 2026-11-12 | part 1 only; part 2, F in the estimates of the reparametrized model, is not proved; header and ledger reworded; remainder One-way ANOVA (c) |
| `theories/StatsBook/Anova1Ols.v` | overstated, reworded | StatProofBook P369 (anova1-ols) at `c93146bf`, page read 2026-11-12 | the group means are a minimiser for non-empty groups, not shown the unique one; reworded; remainder One-way ANOVA (c) |
| `theories/StatsBook/Anova2Fme.v` | overstated, reworded | StatProofBook P372 (anova2-fme) at `c93146bf`, page read 2026-11-12 | P372 is `F_A ~ F(a-1, n-ab)` and `F_B ~ F(b-1, n-ab)` under `H₀`; the file defines the mean squares and statistics for balanced data, two identities by `reflexivity`; remainder Two-way ANOVA (b) |
| `theories/StatsBook/Anova2Means.v` | matches | none | cites no numbered result ("no single page") |
| `theories/StatsBook/Anova2Pss.v` | differs, says so | StatProofBook P379 (anova2-pss) at `c93146bf`, page read 2026-11-12 | the page has general `n_ij`; the header says balanced data; the cross terms vanish only for balanced cells, so no remainder |
| `theories/StatsBook/BayesRule.v` | wrong result or page | StatProofBook P12 (bayes-rule) and P4 (bayes-th) at `c93146bf`, pages read 2026-11-12 | P12 is the odds form; the file proves P4's `p(A\|B) = p(B\|A)p(A)/p(B)` for reals; citation, author and date corrected to P4 in the header and ledger, reals named |
| `theories/StatsBook/BayesTh.v` | overstated, reworded | StatProofBook P4 (bayes-th) at `c93146bf`, page read 2026-11-12 | P4 is the two-event form; the file proves the partition form over lists of reals, the evidence defined as the sum (the law of total probability not proved); reworded |
| `theories/StatsBook/BernEnt.v` | overstated, reworded | StatProofBook P334 (bern-ent) at `c93146bf`, page read 2026-11-12 | page in bits (log₂), file in nats, entropy a two-term sum over the mass function; reworded |
| `theories/StatsBook/BernKl.v` | overstated, reworded | StatProofBook P419 (bern-kl) at `c93146bf`, page read 2026-11-12 | proves the first line of (bern-KL-s2), not the theorem's final form; remainder Shannon entropy (b2) |
| `theories/StatsBook/BernMean.v` | overstated, reworded | StatProofBook P22 (bern-mean) at `c93146bf`, page read 2026-11-12 | `E[X]` is the two-term sum `E_bern`; representation only, no remainder |
| `theories/StatsBook/BernPmf.v` | overstated, reworded | StatProofBook P96 (bern-pmf) at `c93146bf`, page read 2026-11-12 | P96 is the values `f(1) = p`, `f(0) = 1 - p` (`StatsLibBern`'s `bern_pmf_1`, `_0`); the file proves they sum to one; no remainder |
| `theories/StatsBook/BernVar.v` | overstated, reworded | StatProofBook P301 (bern-var) at `c93146bf`, page read 2026-11-12 | `Var` is `E[X²] - E[X]²` of two-term sums; representation only |
| `theories/StatsBook/BernVarrange.v` | differs, says so | StatProofBook P303 (bern-varrange) at `c93146bf`, page read 2026-11-12 | header ("the variance p(1-p)") and ledger (`Var_bern`) name the representation |
| `theories/StatsBook/BetaMome.v` | differs, says so | StatProofBook P28 (beta-mome) at `c93146bf`, page read 2026-11-12 | sample moments are reals and the estimators recover α, β when they equal the population moments, as the docstring says; no remainder |
| `theories/StatsBook/BfTrans.v` | matches | StatProofBook P163 (bf-trans) at `c93146bf`, page read 2026-11-12 | Faulkenberry, 2020-09-07, correct |
| `theories/StatsBook/BinMean.v` | overstated, reworded | StatProofBook P23 (bin-mean) at `c93146bf`, page read 2026-11-12 | `E_disc` over the mass function, not a sum of Bernoulli trials; the variable is in the absent row Binomial distribution (b) |
| `theories/StatsBook/BinVar.v` | overstated, reworded | StatProofBook P302 (bin-var) at `c93146bf`, page read 2026-11-12 | `Var_disc` over the mass function; as BinMean |
| `theories/StatsBook/BinVarrange.v` | differs, says so | StatProofBook P304 (bin-varrange) at `c93146bf`, page read 2026-11-12 | the ledger names `Var_disc` |
| `theories/StatsBook/BmaDer.v` | overstated, reworded | StatProofBook P143 (bma-der) at `c93146bf`, page read 2026-11-12 | assumes the two-model sum and proves only the substitution `p(m₂\|y) = 1 - p(m₁\|y)`; remainder Model evidence (b2) |
| `theories/StatsBook/BmaLme.v` | overstated, reworded | StatProofBook P67 (bma-lme) at `c93146bf`, page read 2026-11-12 | two models; only the right-hand side over a common denominator; remainder Model evidence (b2) |
| `theories/StatsBook/BonfIneq.v` | overstated, reworded | StatProofBook P484 (bonf-ineq) at `c93146bf`, page read 2026-11-12 | reals; the addition law and `P(A∪B) ≤ 1` are hypotheses; no remainder |
| `theories/StatsBook/BoolIneq.v` | overstated, reworded | StatProofBook P483 (bool-ineq) at `c93146bf`, page read 2026-11-12 | P483 is countable unions; the file proves the two-event inductive step for reals; the theorem is present (`Probability/UnionBound`) |
| `theories/StatsBook/CmiJcde.v` | overstated, reworded | StatProofBook P60 (cmi-jcde) at `c93146bf`, page read 2026-11-12 | the last step for reals, with P59 and the chain rules as hypotheses; remainder Mutual information (b) |
| `theories/StatsBook/CmiMcde.v` | overstated, reworded | StatProofBook P58 (cmi-mcde) at `c93146bf`, page read 2026-11-12 | from P59 and the chain rules as hypotheses, not P58's integral proof; CmiMjde assumes P58 in turn; remainder Mutual information (b) |
| `theories/StatsBook/CmiMjde.v` | overstated, reworded | StatProofBook P59 (cmi-mjde) at `c93146bf`, page read 2026-11-12 | from P58 and a chain rule as hypotheses; remainder Mutual information (b) |
| `theories/StatsBook/CorrInd.v` | overstated, reworded | StatProofBook P472 (corr-ind) at `c93146bf`, page read 2026-11-12 | reals; `E[XY] = E[X]E[Y]` is a hypothesis; the product rule is present (`Probability/IndependentProduct`) |
| `theories/StatsBook/CorrRange.v` | overstated, reworded | StatProofBook P300 (corr-range) at `c93146bf`, page read 2026-11-12 | the last step only, from `0 ≤ 2 ± 2ρ`; remainder Correlation (b) |
| `theories/StatsBook/CorrZ.v` | overstated, reworded | StatProofBook P299 (corrsamp-z) at `c93146bf`, page read 2026-11-12 | P299 is the sample correlation; the file proves the population analogue for reals; remainder Standard scores (b) |
| `theories/StatsBook/CovCorr.v` | overstated, reworded | StatProofBook P119 (cov-corr) at `c93146bf`, page read 2026-11-12 | covariance and standard deviations are reals; representation only |
| `theories/StatsBook/CovInd.v` | overstated, reworded | StatProofBook P158 (cov-ind) at `c93146bf`, page read 2026-11-12 | reals; `E[XY] = E[X]E[Y]` is a hypothesis; as CorrInd |
| `theories/StatsBook/CovMean.v` | overstated, reworded | StatProofBook P118 (cov-mean) at `c93146bf`, page read 2026-11-12 | the last step; the expansion by linearity is built into `cov_centered`; linearity is present (Expectation as a Lebesgue integral (a)) |
| `theories/StatsBook/CovSymm.v` | overstated, reworded | StatProofBook P353 (cov-symm) at `c93146bf`, page read 2026-11-12 | reals, Cov in partition form, not the centred definition; representation only |
| `theories/StatsBook/CovTot.v` | overstated, reworded | StatProofBook P293 (cov-tot) at `c93146bf`, page read 2026-11-12 | the last steps for reals; total expectation and the conditional covariance partition are hypotheses (the docstring had called them all the tower property); remainder Covariance (b) |
| `theories/StatsBook/CovVar.v` | overstated, reworded | StatProofBook P352 (cov-var) at `c93146bf`, page read 2026-11-12 | reals, partition forms, `E[X·X]` given as `E[X²]`; representation only |
| `theories/StatsBook/DmiJce.v` | overstated, reworded | StatProofBook P21 (dmi-jce) at `c93146bf`, page read 2026-11-12 | P21 is about discrete random variables; this file proves the last algebraic step from P20's relation and the chain rules, as hypotheses on reals; header and ledger reworded; remainder Mutual information (c) |
| `theories/StatsBook/DmiMce.v` | overstated, reworded | StatProofBook P19 (dmi-mce) at `c93146bf`, page read 2026-11-12 | P19 is proved from the mass-function sums; here derived from P20 and the chain rules as hypotheses on reals; reworded; remainder Mutual information (c) |
| `theories/StatsBook/DmiMje.v` | overstated, reworded | StatProofBook P20 (dmi-mje) at `c93146bf`, page read 2026-11-12 | derived from P19's first relation and the chain rule as hypotheses on reals; reworded; remainder Mutual information (c) |
| `theories/StatsBook/DuniEnt.v` | differs, says so | StatProofBook P410 (duni-ent) at `c93146bf`, page read 2026-11-12 | the case `a = 0`, `b = n` and the mass-function form are named in the header; no remainder, the entropy depending only on the masses |
| `theories/StatsBook/DuniMaxent.v` | differs, says so | StatProofBook P411 (duni-maxent) at `c93146bf`, page read 2026-11-12 | the added hypothesis that every mass is positive is named; remainder Shannon entropy (b) |
| `theories/StatsBook/DuniPmf.v` | overstated, reworded | StatProofBook P140 (duni-pmf) at `c93146bf`, page read 2026-11-12 | as for BinPmf: P140 derives the mass function of a variable `U(a, b)`; this file proves the formula (with `a = 0`) a mass function; reworded; remainder Discrete uniform distribution (b) |
| `theories/StatsBook/EntNonneg.v` | differs, says so | StatProofBook P57 (ent-nonneg) at `c93146bf`, page read 2026-11-12 | `0 < p(i) ≤ 1` on {0, ..., n} is named; P57 allows zero masses and any discrete support; remainder Shannon entropy (b) |
| `theories/StatsBook/FstatMll.v` | differs, says so | StatProofBook P443 (fstat-mll) and P305 (mlr-mll) at `c93146bf`, pages read 2026-11-12 | since 473914c3 the header names that the MLL is taken through RSS (`mll_rss`, P305 (v1), not derived) and that `F` is written out by its definition; the step `exp(ΔMLL)^(2/n) = RSS₀/RSS` is proved; remainder Goodness of fit and maximum log-likelihood (b) |
| `theories/StatsBook/FstatRsq.v` | overstated, reworded | StatProofBook P442 (fstat-rsq) at `c93146bf`, page read 2026-11-12 | only the first relation; the converse `R² = 1 - 1/(F (p-1)/(n-p) + 1)` not proved; `F` through TSS and RSS, no regression model; reworded; remainder F-statistic and R² (b) |
| `theories/StatsBook/GammaMome.v` | matches | none | original; cites no numbered result; no `gam-mome` page at `c93146bf` |
| `theories/StatsBook/IndSelf.v` | overstated, reworded | StatProofBook P470 (ind-self) at `c93146bf`, page read 2026-11-12 | P470 is an iff for an event; this proves only the forward direction, for a real number in [0, 1]; reworded; remainder Independence (c) |
| `theories/StatsBook/KlEnt.v` | differs, says so | StatProofBook P113 (kl-ent) at `c93146bf`, page read 2026-11-12 | positive masses on {0, ..., n} are named in the header and ledger note 5; remainder Shannon entropy (b) |
| `theories/StatsBook/KlNonneg.v` | overstated, reworded | StatProofBook P117 (kl-nonneg) at `c93146bf`, page read 2026-11-12 | P117's equality case (`KL = 0` iff `P = Q`) not proved and was unnamed; positive masses now named; reworded; remainder Shannon entropy (b) |
| `theories/StatsBook/LbfDer.v` | overstated, reworded | StatProofBook P137 (lbf-der) at `c93146bf`, page read 2026-11-12 | `bayes_factor` is the evidence ratio by definition, so P137's derivation from the posterior odds is not proved, only `ln BF = ln a - ln b`; header and docstring had narrated it as proved; reworded; remainder Model evidence (b) |
| `theories/StatsBook/LbfLme.v` | differs, says so | StatProofBook P64 (lbf-lme) at `c93146bf`, page read 2026-11-12 | evidences as positive reals; the header gives P64's definitions `LBF = ln(m1/m2)` and `LME = ln m`; representation only |
| `theories/StatsBook/LfeLme.v` | overstated, reworded | StatProofBook P65 (lfe-lme) at `c93146bf`, page read 2026-11-12 | two models in one family; the family evidence (by marginal probability) taken as given; only the substitution `p(y\|m) = exp LME`; reworded; remainder Model evidence (b) |
| `theories/StatsBook/LogregPnlo.v` | wrong result or page | StatProofBook P105 (logreg-pnlo) and P72 (logreg-lonp) at `c93146bf`, pages read 2026-11-12 | `1/(1+e^{-l}) = e^l/(1+e^l)` is not in P105, whose theorem is the log-odds as a log ratio of likelihood times prior; it is the last step of P72's proof at base `e`; Source line, header and ledger corrected to P72 (Soch, 2020-03-03) |
| `theories/StatsBook/MeanLin.v` | overstated, reworded | StatProofBook P53 (mean-lin) at `c93146bf`, page read 2026-11-12 | each statement is its own hypothesis, so nothing of P53 is proved; header points to `Probability/Expectation`'s `expect_plus`, `expect_scal` and `LebesgueExpectation`; defect S6-32; the file deleted in batch 138 (S6-32) |
| `theories/StatsBook/MeanMinimizesSse.v` | matches | none | original; cites no numbered result; P369 and P469 named as context only |
| `theories/StatsBook/MeanMono.v` | overstated, reworded | StatProofBook P54 (mean-mono) at `c93146bf`, page read 2026-11-12 | P54's last step only, linearity and non-negativity as hypotheses on reals; present for random variables (`expect_le`, `expectation_mono`) |
| `theories/StatsBook/MeanMult.v` | overstated, reworded | StatProofBook P55 (mean-mult) at `c93146bf`, page read 2026-11-12 | part 1 is its own hypothesis; of part 2 only the arithmetic `1/2 ≠ 1/4`; header and part-1 docstring reworded; remainder Finite probability spaces (b); defect S6-32, whose fix (batch 138) deleted `mean_mult` |
| `theories/StatsBook/MeanNonneg.v` | overstated, reworded | StatProofBook P52 (mean-nonneg) at `c93146bf`, page read 2026-11-12 | the statement is its own hypothesis; header points to `expect_nonneg`; defect S6-32; the file deleted in batch 138 (S6-32) |
| `theories/StatsBook/MeanTot.v` | overstated, reworded | StatProofBook P291 (mean-tot) at `c93146bf`, page read 2026-11-12 | a two-cell form stated as its own hypothesis (`P_Y1 + P_Y2 = 1` unused); nothing of P291 proved; defect S6-32; the file deleted in batch 138 (S6-32) |
| `theories/StatsBook/MomcentFirst.v` | overstated, reworded | StatProofBook P167 (momcent-1st) at `c93146bf`, page read 2026-11-12 | only the last step `E X - E X = 0`; the linearity step not proved; remainder Moments of a random variable (b) |
| `theories/StatsBook/MomcentSecond.v` | overstated, reworded | StatProofBook P173 (momcent-2nd) at `c93146bf`, page read 2026-11-12 | moments as reals, the variance as `E X² - (E X)²`; proves the centred expansion equals it, where P173 holds by definition; remainder Moments of a random variable (b) |
| `theories/StatsBook/MomrawFirst.v` | overstated, reworded | StatProofBook P171 (momraw-1st) at `c93146bf`, page read 2026-11-12 | `E_X - 0 = E_X`, the centring outside the expectation; remainder Moments of a random variable (b) |
| `theories/StatsBook/MomrawSecond.v` | overstated, reworded | StatProofBook P172 (momraw-2nd) at `c93146bf`, page read 2026-11-12 | with the variance defined as `E X² - (E X)²`, only the rearrangement; `σ²` not stated; remainder Moments of a random variable (b) |
| `theories/StatsBook/MseBnv.v` | overstated, reworded | StatProofBook P5 (mse-bnv) at `c93146bf`, page read 2026-11-12 | estimator moments as reals and the MSE as its expansion after linearity; the algebra only; remainder Moments of a random variable (b) |
| `theories/StatsBook/PmpBf.v` | overstated, reworded | StatProofBook P74 (pmp-bf) at `c93146bf`, page read 2026-11-12 | two models besides `m₀`; the posterior taken as P139's formula (P74's first step) without saying so; reworded; remainder Model evidence (b) |
| `theories/StatsBook/PmpDer.v` | overstated, reworded | StatProofBook P139 (pmp-der) at `c93146bf`, page read 2026-11-12 | two models; Bayes' theorem not proved and `p(y) = Σ` a hypothesis; only the substitution; remainder Model evidence (b) |
| `theories/StatsBook/PmpLbf.v` | differs, says so | StatProofBook P73 (pmp-lbf) at `c93146bf`, page read 2026-11-12 | the posterior odds `= BF` and the sum `= 1` are explicit hypotheses, named in `pmp_bf_equal_priors`' docstring; remainder Model evidence (b) |
| `theories/StatsBook/PmpLme.v` | differs, says so | StatProofBook P66 (pmp-lme) at `c93146bf`, page read 2026-11-12 | "the posterior model probability formula" as the starting point and "for two models" are named; remainder Model evidence (b) |
| `theories/StatsBook/ProbAdd.v` | overstated, reworded | StatProofBook P247 (prob-add) at `c93146bf`, page read 2026-11-12 | probabilities as reals, the two instances of the third axiom hypotheses, P247's last step; present for events (`FiniteSpace`'s `prob_or_and`) |
| `theories/StatsBook/ProbComp.v` | overstated, reworded | StatProofBook P245 (prob-comp) at `c93146bf`, page read 2026-11-12 | `P(A) + P(Aᶜ) = 1` is a hypothesis; present (`prob_not`, `ProbabilityMeasure`'s `prob_compl`) |
| `theories/StatsBook/ProbEmp.v` | overstated, reworded | StatProofBook P244 (prob-emp) at `c93146bf`, page read 2026-11-12 | finite additivity `P(A) = P(A) + P(∅)` a hypothesis, where P244 argues from countable additivity; present (`FiniteSpace`'s `prob_empty`) |
| `theories/StatsBook/ProbExc.v` | overstated, reworded | StatProofBook P242 (prob-exc) at `c93146bf`, page read 2026-11-12 | the last step of P242's proof for probabilities as real numbers, with the addition law a hypothesis; header and License line reworded; the theorem is present on finite spaces (`Probability/FiniteSpace`, `prob_disjoint`) |
| `theories/StatsBook/ProbExh.v` | overstated, reworded | StatProofBook P249 (prob-exh) at `c93146bf`, page read 2026-11-12 | proves nothing of P249: the hypothesis `P(B1) + P(B2) = 1` is the conclusion; header, docstring and License line reworded; remainder a map row; defect S6-32; the file deleted in batch 138 (S6-32) |
| `theories/StatsBook/ProbExh2.v` | overstated, reworded | StatProofBook P319 (prob-exh2) at `c93146bf`, page read 2026-11-12 | `ProbExh`'s statement, proving nothing of P319; header, docstring and License line reworded; remainder a map row; defect S6-32; the file deleted in batch 138 (S6-32) |
| `theories/StatsBook/ProbInd.v` | overstated, reworded | StatProofBook P241 (prob-ind) at `c93146bf`, page read 2026-11-12 | probabilities as real numbers, independence as the product, the conditional probability as the ratio, non-zero denominators as hypotheses; header reworded; the theorem is present on finite spaces (`Probability/Conditional`, `independent_cond`) |
| `theories/StatsBook/ProbMon.v` | overstated, reworded | StatProofBook P243 (prob-mon) at `c93146bf`, page read 2026-11-12 | the last step of P243's proof, with `P(B) = P(A) + P(B \ A)` a hypothesis; header reworded; present on finite spaces (`prob_mono`) |
| `theories/StatsBook/ProbRange.v` | overstated, reworded | StatProofBook P246 (prob-range) at `c93146bf`, page read 2026-11-12 | the last step of P246's proof, with axiom 1 and the complement law hypotheses; header reworded; present (`prob_nonneg`, `prob_le_1`; `probability_nonneg`, `prob_le_one`) |
| `theories/StatsBook/ProbTot.v` | overstated, reworded | StatProofBook P248 (prob-tot) at `c93146bf`, page read 2026-11-12 | proves nothing of P248: the hypothesis is the conclusion's two-set case; header and License line reworded; remainder a map row; defect S6-32; the file deleted in batch 138 (S6-32) |
| `theories/StatsBook/RsqMll.v` | differs, says so | StatProofBook P14 (rsq-mll) and P305 (mlr-mll, eq. v1) at `c93146bf`, page read 2026-11-12 | the MLL through RSS is P305's (v1), taken as a definition and not derived; the step and the theorem are proved from it, and the header says so; remainder a map row |
| `theories/StatsBook/RsqResvar.v` | overstated, reworded | StatProofBook P440 (rsq-resvar) at `c93146bf`, page read 2026-11-12 | RSS and TSS as real numbers, the page's definitions of `σ̂²` and `s²` as hypotheses, no regression; a representation difference only, no remainder; header reworded |
| `theories/StatsBook/SkewMean.v` | overstated, reworded | StatProofBook P407 (skew-mean) at `c93146bf`, page read 2026-11-12 | moments as real numbers; the expansion by linearity is the definition `skew_centered`; header reworded; remainder a map row |
| `theories/StatsBook/SlrComp.v` | overstated, reworded | StatProofBook P275 (slr-comp) at `c93146bf`, page read 2026-11-12 | the OLS intercept (P/slr-ols) a hypothesis, no data or regression; header reworded; remainder a map row |
| `theories/StatsBook/SlrCorr.v` | overstated, reworded | StatProofBook P279 (slr-corr) at `c93146bf`, page read 2026-11-12 | the OLS slope and `s_xy = s_x r_xy s_y` as hypotheses; header reworded; remainder a map row |
| `theories/StatsBook/SlrOlsvar.v` | overstated, reworded | StatProofBook P273 (slr-olsvar) at `c93146bf`, page read 2026-11-12 | `Var(Σ wᵢyᵢ)` taken as the definition `σ² Σ wᵢ²`, `(n-1)s_x²` written `s_xx`, no random variable; header and docstring reworded; remainder a map row |
| `theories/StatsBook/SnrMll.v` | differs, says so | StatProofBook P444 (snr-mll), with P63 and P14, at `c93146bf`, page read 2026-11-12 | SNR as ESS/RSS, the signal-mean condition not stated, the MLL through `mll_rss`; all said in the header and ledger; remainder a map row |
| `theories/StatsBook/SnrRsq.v` | overstated, reworded | StatProofBook P63 (snr-rsq) at `c93146bf`, page read 2026-11-12 | the last steps of P63's proof: SNR as ESS/RSS (what the condition gives), condition and regression not modelled; header reworded; remainder a map row |
| `theories/StatsBook/StatsLibBern.v` | matches | none | cites no numbered result (shared definitions) |
| `theories/StatsBook/StatsLibBin.v` | matches | none | cites no numbered result |
| `theories/StatsBook/StatsLibCov.v` | matches | none | cites no numbered result |
| `theories/StatsBook/StatsLibEntropy.v` | matches | none | cites no numbered result |
| `theories/StatsBook/StatsLibList.v` | matches | none | cites no numbered result |
| `theories/StatsBook/StatsLibPMF.v` | matches | none | cites no numbered result |
| `theories/StatsBook/StatsLibRange.v` | matches | none | cites no numbered result |
| `theories/StatsBook/StatsLibRatios.v` | matches | none | cites no numbered result |
| `theories/StatsBook/VarAdd.v` | overstated, reworded | StatProofBook P130 (var-add) at `c93146bf`, page read 2026-11-12 | moments as real numbers, the expansions by linearity in the statement, independence as `E[XY] = E[X]E[Y]`; header reworded; remainder a map row |
| `theories/StatsBook/VarConst.v` | overstated, reworded | StatProofBook P124 (var-const) at `c93146bf`, page read 2026-11-12 | the first part only; `Var(X) = 0 ⇒ X` constant is not proved; header reworded; remainder a map row |
| `theories/StatsBook/VarInv.v` | overstated, reworded | StatProofBook P126 (var-inv) at `c93146bf`, page read 2026-11-12 | moments as real numbers, the expansions in the statement; header reworded; remainder a map row |
| `theories/StatsBook/VarLincomb.v` | overstated, reworded | StatProofBook P129 (var-lincomb) at `c93146bf`, page read 2026-11-12 | as VarInv; header reworded |
| `theories/StatsBook/VarMean.v` | overstated, reworded | StatProofBook P104 (var-mean) at `c93146bf`, page read 2026-11-12 | moments as real numbers; the linearity expansion is the definition `var_centered`; header reworded |
| `theories/StatsBook/VarNonneg.v` | overstated, reworded | StatProofBook P123 (var-nonneg) at `c93146bf`, page read 2026-11-12 | the hypothesis `E[X]² ≤ E[X²]` is the conclusion rearranged; the page's argument not formalised (`StatsLibPMF`'s `Var_disc_nonneg` proves it on {0..n}); header reworded |
| `theories/StatsBook/VarScal.v` | overstated, reworded | StatProofBook P127 (var-scal) at `c93146bf`, page read 2026-11-12 | as VarInv; header reworded |
| `theories/StatsBook/VarSum.v` | overstated, reworded | StatProofBook P128 (var-sum) at `c93146bf`, page read 2026-11-12 | as VarInv; header reworded |
| `theories/StatsBook/VarTot.v` | overstated, reworded | StatProofBook P292 (var-tot) at `c93146bf`, page read 2026-11-12 | the algebra only; the two uses of the law of total expectation are hypotheses; header and docstring reworded; remainder a map row |
| `theories/StatsBook/WaldMome.v` | differs, says so | StatProofBook P423 (wald-mome) at `c93146bf`, page read 2026-11-12 | the squared forms only, with the Wald mean and variance given; the header says so; remainder a map row |
| `theories/Measure/ChangeOfVariables.v` | source unread | Folland, *Real Analysis*, sections 2.1 and 10.1, closed, 2026-11-12 (batch 153) | sections only; passed over by batch 136, its map row naming it with the directory `Measure/` |
| `theories/Measure/HolderLinf.v` | source unread | Folland, Theorem 6.8 (a) and Proposition 2.16, closed, 2026-11-12 (batch 153) | original; passed over by batch 136, its map row giving the bare name after a `Probability/` file |
| `theories/StatsBook/LogregProb.v` | matches | StatProofBook P72 (logreg-lonp) and D/logreg at `c93146bf`, pages read 2026-11-13 (batch 194) | P72's theorem for each `i < n`; `b > 0`, `b ≠ 1` and `Pr(yᵢ = 1)` in `(0, 1)`, which `log_b` of the odds needs, named in the header |
| `theories/StatsBook/FstatRsqInv.v` | differs, says so | StatProofBook P442 (fstat-rsq), D/fstat, D/tss, D/rss at `c93146bf`, pages read 2026-11-13 (batch 194) | part 2 as stated, with the positivity the divisions need; the full model's `RSS` a real number, as the header says; remainder the map row F-statistic and R² (b2) |
| `theories/StatsBook/CorrSampZ.v` | matches | StatProofBook P299 (corrsamp-z), D/corr-samp, D/var-samp, D/mean-samp at `c93146bf`, pages read 2026-11-13 (batch 209) | samples `nat -> R`; `1 < n` and non-constant samples, which the page's divisions need, named in the header, as is the page's slip calling `s_x` a variance |
| `theories/StatsBook/WaldMomeEst.v` | differs, says so | StatProofBook P423 (wald-mome), D/mean-samp, D/var-samp at `c93146bf`, pages read 2026-11-13 (batch 209) | the Wald mean and variance (P169, P170) as `WaldMome`'s formulas, the distribution not formalised, as the header says; the converse `wald_mome_solves` added; no remainder, as for `BetaMome` |
| `theories/StatsBook/Anova1OlsUnique.v` | matches | StatProofBook P369 (anova1-ols) at `c93146bf`, page read 2026-11-13 (batch 209) | with `Anova1Ols`, P369's estimates as the minimiser of the RSS over lists of reals, for non-empty groups; uniqueness by the SSE decomposition, not the page's derivatives, as the header says |
| `theories/StatsBook/Anova1FolsRepara.v` | matches | StatProofBook P377 (anova1-fols), part 2, and P375 (anova1-repara) at `c93146bf`, pages read 2026-11-13 (batch 209) | part 2 as stated; the estimates `μ̂ = ȳ`, `δ̂ᵢ = ȳᵢ − ȳ` by P375's formulas, as the page takes them and the header says |
