# Citation sweep, section 15: Markov decision processes and reinforcement learning

The sweep's verdicts for the files of section 15 of the concept map
([../../concept-map/15-mdp.md](../../concept-map/15-mdp.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Batch 99:

- Tsitsiklis, Machine Learning 16, 1994, p. 189: Theorem 2, under the
  monotone Assumption 4 with bounded iterates, `x(t) → x*`; section 15,
  Stochastic approximation (b4). Sort: row (Stochastic approximation (b4d2))
  added.
- Tsitsiklis, the same, pp. 199-201, Theorem 4 and Lemma 9: undiscounted
  Q-learning under Assumption 7; section 15, Q-learning. Sort: row (Q-learning
  (d2)) added.
- Dvoretzky, Third Berkeley Symposium, 1956, p. 53: Result 3, a minimax
  bound for the Robbins-Monro procedure; and p. 47, (5.2), the bound with
  an extra summable `δₙ`; section 15, Stochastic approximation (a3). Sort: row
  (Stochastic approximation (a3c)) added.
- Jaakkola, Jordan and Singh, Neural Computation 6(6), 1994, Theorem 3,
  p. 1194: TD(λ) converges for absorbing Markov chains; section 15,
  Temporal differences. Sort: row (Temporal differences (a2)) added.

Batch 100:

- Azar, Munos and Kappen, Machine Learning 91(3), 2013, authors'
  manuscript hal-00831875v1, Theorem 3, p. 7: the lower bound
  `β³N log(N/δ)/ε²` on the transitions of any `(ε, δ)`-correct algorithm;
  section 15, the sample complexity rows. Sort: in row (Sample complexity
  (b5c3b)).
- Shalev-Shwartz and Ben-David, *Understanding Machine Learning*, authors'
  online copy, Corollary 4.4, p. 55: uniform convergence with sample
  complexity `m^UC` makes `H` agnostically PAC learnable by ERM; section
  20, Learning. Sort: dropped, a trivial restatement of Lemma 4.2,
  Learning/FiniteAgnostic (`erm_of_representative`), on the
  uniform-convergence event.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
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
| `theories/Analysis/InfiniteProduct.v` | matches | FormalML at 8ee433dc, `QLearn/infprod` lines 137-190 read 2026-11-08 | a lemma collection; cites no numbered result |
| `theories/MDP/SampleBudgetPolicyIteration.v` | differs, says so | Azar, Munos and Kappen, Machine Learning 91(3), 2013, manuscript hal-00831875v1, Theorem 1 p. 6, Lemma 1 p. 8, read 2026-11-08 | the header names the proof in values, the bound `2γᵏB` and the sequence of rules as a hypothesis |
| `theories/MDP/RuleSampleBudget.v` | differs, says so | the same, Theorem 2, p. 7, rendered 2026-11-08 | the header names the union over rules, the conditions on `N` left as hypotheses and the bound `2ε` |
