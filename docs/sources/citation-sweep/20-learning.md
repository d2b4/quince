# Citation sweep, section 20: Statistical learning theory

The sweep's verdicts for the files of section 20 of the concept map
([../../concept-map/20-learning.md](../../concept-map/20-learning.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Leighton, "Notes on better master theorems for divide-and-conquer
recurrences", MIT, 1996-10-09 (batch 54):

- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21; the authors' host returns an error page), Theorem 6.8, pp. 72-73: the quantitative fundamental theorem, two-sided sample complexities of uniform convergence, agnostic and PAC learning in `d`, `ε`, `δ`; section 20, VC dimension (b3).
  Sort: row (VC dimension (b5)) added.
- The same, Remark 6.3, p. 73: for other learning tasks, learnability without uniform convergence, and learners other than ERM; section 20, VC dimension (b3).
  Sort: dropped, a remark without proof.
- The same, Lemma 26.7, p. 380: the convex hull of a set of vectors has its Rademacher complexity; section 20, Rademacher complexity (b).
  Sort: in row (Generalisation of norm-bounded networks (a1b)).
- The same, Lemma 26.9, p. 381: contraction, `R(φ ∘ A) ≤ ρ R(A)` for `ρ`-Lipschitz coordinates; section 20, Rademacher complexity (b).
  Sort: present, Learning/RademacherContract (`urad_contract`).
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), Theorem 26.3, pp. 377-378: ERM in expectation, `E [L_D(ERM(S)) - L_S(ERM(S))] ≤ 2 E R(ℓ ∘ H ∘ S)`, and against `h*`; section 20, Rademacher complexity (a2b).
  Sort: row (Rademacher complexity (a2b2)) added.
- The same, Lemma 26.6, p. 379: `R({c a + a₀}) ≤ \|c\| R(A)`; section 20, Rademacher complexity (b).
  Sort: in row (Generalisation of norm-bounded networks (a1b)).
- Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, Lemma 5.4 (a), (c), p. 78: a `σ`-subgaussian variable has mean zero and variance at most `σ²`; sums of independent ones; section 20, Online learning and bandits (b1).
  Sort: row (Online learning and bandits (b1b)) added.
- Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, Lemma 4.6, p. 63: for a measurable action space, `R_n = E Σ_t Δ_{A_t} = ∫ Δ_a dG(a)`, with `G(U) = E Σ_t 1{A_t ∈ U}`; section 20, Online learning and bandits (b4c).
  Sort: row (Online learning and bandits (b4d)) added.
- The same, Proposition 4.8, p. 64: two measures on an outcome space satisfying the conditions (a), (b) of the interaction protocol give the outcome the same law; section 20, Online learning and bandits (b4c).
  Sort: row (Online learning and bandits (b4e)) added.
- The same, (4.7), p. 65: the density of the canonical bandit model's law with respect to the product of counting and a dominating measure; section 20, Online learning and bandits (b4c).
  Sort: row (Online learning and bandits (b4e)) added.
- The same, section 4.6, p. 65: the random table and reward-stack models give the outcome the same law (Exercise 4.4); section 20, Online learning and bandits (b4a), (b4b).
  Sort: row (Online learning and bandits (b4e)) added.
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), Remark 31.1, p. 417: the learning rule returning a posterior minimising `L_S(Q) + √((D(Q‖P) + ln m/δ)/(2(m-1)))`; section 20, PAC-Bayes bounds (c).
  Sort: dropped, a remark without proof: the rule minimising (c)'s bound.
- McAllester, arXiv 1307.2118v1, Theorem 2, (2), p. 5: `L(Q) ≤ (1/(1 - 1/(2λ))) (L̂(Q) + (λ L_max/N)(D(Q, P) + ln 1/δ))` for fixed `λ > 1/2`, and (3), a union over `k` values of `λ`; section 20, PAC-Bayes bounds (a).
  Sort: row (PAC-Bayes bounds (a2)) added.

Batch 167 (2026-11-12):

- Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), Corollary 6.4, p. 69: if `H` shatters a set of size `2m`, every learner on `m` examples has, for some `D` and `h ∈ H` with `L_D(h) = 0`, `L_D(A(S)) ≥ 1/8` with probability at least `1/7`; section 20, VC dimension (b4).
- The same, Lemma 26.11, p. 383: for `S` in `R^n`, `R(H₁ ∘ S) ≤ max_i ‖x_i‖_∞ √(2 log(2n) / m)`, the `ℓ¹` ball by Hölder and Massart; section 20, Rademacher complexity (b).
- Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, Theorem 11.2, p. 156: Exp3 with `η = √(2 log(k) / (nk))` has `R_n ≤ √(2nk log(k))` against any adversarial bandit in `[0, 1]^{n×k}`; section 20, Online learning and bandits (a).
- The same, section 11.5, note 1, p. 157: the random regret of Exp3 exceeds `n/4` with probability above `1/131` for some bandit (Exercise 11.6); section 20, Online learning and bandits (a).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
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
| `theories/Learning/FiniteAgnostic.v` | matches | Shalev-Shwartz and Ben-David, authors' online copy, Definition 4.1, Lemma 4.2 and (4.2) p. 54-55, Corollary 4.6 p. 57, read 2026-11-08 | `uniform_convergence_sample_complexity` and `agnostic_sample_complexity` give Corollary 4.6's two bounds |
| `theories/Combinatorics/PatternCount.v` | differs, says so | Shalev-Shwartz and Ben-David, *Understanding Machine Learning* (2014), authors' online copy (archived snapshot of 2015-09-21), Definition 6.2, p. 69, text, proof of Lemma 6.10, pp. 74-75, text, 2026-11-12 | any set of patterns standing for `H_C`, named; the restriction of a class is `Learning/VcDimension`'s; `npatterns_or_and` is the count `\|H_C\| = \|Y0\| + \|Y1\|` for the last point; no remainder |
| `theories/Combinatorics/SubsetsBySize.v` | differs, says so | the same, proof of Lemma 6.10, p. 74, text | one step of the proof, the count of subsets of size at most `d`, named as such; no remainder |
| `theories/Combinatorics/Shattering.v` | differs, says so | the same, Definition 6.3, p. 69, Lemma 6.10, (6.3) and its proof, pp. 74-75, text | for a set of patterns, named; the split on the last point where the book splits on `c1`, now named in the header; the polynomial bound is `SauerPolynomial`'s; no remainder |
| `theories/Probability/IndependentSample.v` | matches | the same, section 2.3.1, (2.8), p. 40, text | (2.8) for any measurable set in place of the set where `h` and `f` agree, which the docstring says |
| `theories/Learning/FiniteRealizable.v` | differs, says so | the same, section 2.3.1, (2.7)-(2.9), pp. 39-40, Corollary 2.3, pp. 40-41, text | hypotheses as error sets, `n + 1` of them, the event as an explicit exceptional set, `δ > 0` for `δ ∈ (0, 1)`, named; no remainder |
| `theories/Learning/VcDimension.v` | differs, says so | the same, Definitions 6.2, 6.3, p. 69, 6.5, p. 70, 6.9 and Lemma 6.10, p. 74, text | the maxima of Definitions 6.5 and 6.9 as bounds, named; the theorem's docstring narrowed from Lemma 6.10 to its first bound, which the header already said; no remainder |
| `theories/Learning/SauerPolynomial.v` | differs, says so | the same, Lemma A.5, p. 420, Lemma 6.10, p. 74, text | `0 < d <= m` for the book's `d <= m - 2` and `m > d + 1`, a weaker hypothesis, named; no remainder |
| `theories/Learning/RademacherMassart.v` | wrong result or page | the same, (26.4)-(26.5), p. 376, Lemma 26.8, p. 380, rendered | cited (26.4), the complexity of `F ∘ S`, for that of a finite set of vectors, which is (26.5): corrected; the maximum with `0` and no centring, named; remainder in (b1b) |
| `theories/Learning/RademacherLinear.v` | differs, says so | the same, (26.4)-(26.5), p. 376, Lemma 26.10 and its proof, pp. 382-383, rendered | `R^d` for a Hilbert space and a sequence `w_i` for the unit ball, named; remainder (b2) added |
| `theories/Learning/Hedge.v` | differs, says so | Lattimore and Szepesvári, *Bandit Algorithms* (2020), authors' free online edition, (11.7), p. 152, Algorithm 9, p. 153, text, proof of Theorem 11.2, p. 156, text, section 11.5, note 3, pp. 157-158, rendered, 2026-11-12 | the note's bound with its constants worked out, the expected reward `Σ_t Σ_i P_ti x_ti` of an oblivious adversary, `k ≥ 2`, `n ≥ 1`, named; no remainder |
| `theories/Learning/UCBGapFree.v` | differs, says so | the same, Theorem 7.2 and its proof, p. 108, rendered | the pseudo-regret for the regret, `n ≥ 2`, `K = k + 1` arms, named; remainder (b5b) added |
