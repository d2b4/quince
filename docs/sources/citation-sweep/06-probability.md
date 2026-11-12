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
