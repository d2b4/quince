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
