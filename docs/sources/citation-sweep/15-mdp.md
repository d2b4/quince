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

Batch 157:

Dvoretzky, "On stochastic approximation", Proc. Third Berkeley Symposium, vol. 1, 1956 (the scan in FormalML's docs), pp. 40-41, 46-49, 52-54 rendered 2026-11-12:

- p. 47, Generalization 1: the Extended Theorem holds with (2.7) replaced by (5.4), `Σ sup |E{Yₙ | x₁, ..., xₙ}| < ∞`, or by (5.5), through (5.2); extends section 15, Stochastic approximation (a4c).
- pp. 47-48, Generalization 2: (2.9) holds for `Xₙ₊₁ = Tₙ(Xₙ) + Yₙ*` with no condition on `X₁` when `P{Yₙ* ≠ Yₙ infinitely often} = 0` (5.6)-(5.8), in particular when `Σ P{Yₙ* ≠ Yₙ} < ∞`; extends (a4b).
- p. 48, Generalization 3: with `lim sup αₙ = a` in place of (2.1), `lim sup E(Xₙ - θ)² ≤ a²` and `P{lim sup |Xₙ| ≤ a} = 1` (5.9)-(5.12); extends (a4b) and (a3b).
- p. 48, Generalization 4: random `αₙ(X₁, ..., Xₙ)`, non-increasing, `α₁(X₁)` bounded, tending to zero almost surely (5.13), in place of the uniform (2.10); extends (a4c).
- p. 49, section 6: a counterexample: maps `Tₙ` whose deterministic iterates (6.1) all converge to `θ`, with `E X₁² < ∞`, (2.6) and (2.7), for which neither (2.8) nor (2.9) holds and `Xₙ` does not converge in probability; next to (a3b).
- p. 54, section 9: section 8 in a normed space: `‖Tₙ(r) - θ‖ ≤ Fₙ ‖rₙ - θ‖` with (8.2), and (9.1) in place of (2.7), give `E‖Xₙ - θ‖² → 0` and `‖Xₙ - θ‖ → 0` almost surely; extends (a3).

Tsitsiklis, "Asynchronous stochastic approximation and Q-learning", Machine Learning 16, 1994 (journal PDF from the author's site; pp. 187-197 read and rendered 2026-11-12)

- Lemmas 4 and 5, p. 193: under Assumption 4, `Uᵏ⁺¹ = (Uᵏ + F(Uᵏ))/2` from `x* + re` decreases to `x*`, and `Lᵏ` from `x* - re` increases to it; the deterministic core of Theorem 2; section 15, Stochastic approximation (b4d2).
- Lemmas 6 and 7, pp. 194-195: `xᵢ(t) ≤ Xᵢ(t) + Wᵢ(t; t'ₖ)`, and `xᵢ(t) ≤ Uᵢᵏ⁺¹` from some `t''ₖ` on; the induction step of Theorem 2's proof; section 15, Stochastic approximation (b4d2).

Jaakkola, Jordan and Singh, "On the convergence of stochastic iterative dynamic programming algorithms", Neural Computation 6(6), 1994 (authors' copy, 18 pp., no journal pagination; pp. 6-16 read, 6, 8, 9, 14-16 rendered 2026-11-12)

- p. 8, (14): the `n`-step truncated return is a contraction towards `V*`: `maxᵢ |E V⁽ⁿ⁾(i) - V*(i)| ≤ γⁿ maxᵢ Pr{mᵢ ≥ n} maxᵢ |Vₜ(i) - V*(i)|`; section 15, Temporal differences (a2).
- p. 9, (18): the TD(λ) correction as a geometric sum of temporal differences, `V^λₜ(iₜ) - Vₜ(iₜ) = Σₖ (γλ)ᵏ Δₜ(iₜ₊ₖ)`; section 15, Temporal differences (a2).

Tsitsiklis and Van Roy, "An analysis of temporal-difference learning with function approximation", IEEE TAC 42(5), 1997 (MIT open copy), printed pp. 676 and 679-685 read:

- Tsitsiklis and Van Roy, p. 681, lemma 4: `‖T^(λ)J - T^(λ)J̄‖_D ≤ α(1 - λ)/(1 - αλ) ‖J - J̄‖_D`; section 15, Temporal differences (b1).
- Tsitsiklis and Van Roy, p. 680, lemma 2: `J*` lies in `L²(S, D)` and `J* = Σₜ (αP)ᵗ ḡ`, with `‖J*‖_D ≤ ‖ḡ‖_D/(1 - α)`; section 15, Temporal differences (b1).
- Tsitsiklis and Van Roy, p. 681, lemmas 3 and 5: the formula `T^(λ)J = (1 - λ) Σₘ λᵐ (Σ_{t≤m} (αP)ᵗ ḡ + (αP)^{m+1} J)`, and `J*` its unique fixed point; section 15, Temporal differences (b1).
- Tsitsiklis and Van Roy, p. 682, lemma 7 (1)-(2): `E₀[φ(iₜ)φ'(iₜ₊ₘ)] = Φ'DPᵐΦ`, bounded in norm uniformly in `m`; section 15, Temporal differences (c2).
- Tsitsiklis and Van Roy, p. 683, theorem 2: almost sure convergence of `rₜ₊₁ = rₜ + γₜ(A(Xₜ)rₜ + b(Xₜ))` for Markov `Xₜ` with `E₀A` negative definite and summable conditional biases (from Benveniste, Métivier and Priouret, theorem 17, p. 239); section 15, Stochastic approximation.
- Tsitsiklis and Van Roy, p. 685, section VII: an irreducible aperiodic finite chain satisfies their assumption 3, from `|Pr(iₜ = i | i₀) - π(i)| ≤ Cρᵗ`; section 15, Temporal differences (c1).
- Tsitsiklis and Van Roy, p. 679, footnote 1: the sharper error bound `‖Φr* - J*‖_D ≤ (1 - λα)/√((1 - α)(1 + α - 2λα)) ‖ΠJ* - J*‖_D`; section 15, Temporal differences (b1b).

Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd edition (authors' PDF), pp. 2-8 and 52-53 read:

- Levin, Peres and Wilmer, p. 7, lemma 1.6: in an irreducible chain every state has the same period; section 15, Temporal differences (c1b).
- Levin, Peres and Wilmer, p. 53, lemma 4.10: `d(t) ≤ d̄(t) ≤ 2 d(t)` for the distances to stationarity and between rows; section 15, Temporal differences (c1).
- Levin, Peres and Wilmer, p. 53, (4.20): `P^{rk+j} - Π = θᵏ(QᵏPʲ - Π)`, the decomposition of the chain into independent sampling from `π` and another chain; section 15, Temporal differences (c1).

Meyn and Tweedie, *Markov Chains and Stochastic Stability*, 1993 (online edition), chapter 16, pp. 388-389 read:

- Meyn and Tweedie, p. 389, theorem 16.0.2: the equivalence of uniform ergodicity, a uniform geometric rate (16.7), `sup_x ‖Pⁿ(x, ·) - π‖ < 1` for some `n`, Doeblin's condition (iv) with aperiodicity, and (v) the space `ν_m`-small; section 15, Temporal differences (c1).
- Meyn and Tweedie, p. 388, theorem 16.0.1: for ψ-irreducible aperiodic chains, `V`-uniform ergodicity, the rate `‖Pⁿ - π‖_V ≤ Rr⁻ⁿ`, and the drift condition (V4) are equivalent; section 15, Temporal differences (c1).

Azar, Munos and Kappen, "Minimax PAC bounds on the sample complexity of reinforcement learning with a generative model", Machine Learning 91(3), 2013, authors' manuscript hal-00831875v1 (printed pp. 6-24 read, rendered 2026-11-12):

- Lemma 3, p. 10: with probability `1 - δ`, `‖V* - V̂^{π*}‖ ≤ c_v` and `‖V* - V̂*‖ ≤ c_v`, `c_v = γβ²√(2 log(2|X|/δ)/n)`, by Hoeffding and a union over the states; section 15, Sample complexity (a)/(b2b).
- Lemma 9, p. 15: with probability `1 - δ`, `Q* - Q^{π_k} ≤ Q̂^{π_k} - Q^{π_k} + (b + 2γᵏβ²)1`, `b` of (22); section 15, Sample complexity (b4a).
- Lemma 15, p. 20: for `p > 1/2`, the Chernoff-Hoeffding event `pt - k ≤ √(2p(1-p)t log(c'₂/(2θ)))` has probability more than `1 - 2θ/c'₂`; section 15, Sample complexity (b5a).
- Remark after corollary 1, p. 9: for policy iteration, `‖Q̂^{π_k} - Q̂*‖` is of order `γ^{k+1}β`; section 15, Sample complexity (b3d).

Kakade and Langford, "Approximately optimal approximate reinforcement learning", ICML 2002 (8-page PDF, pp. 2, 4, 6, 7 rendered 2026-11-12):

- Theorem 6.2, pp. 6-7: if `OPT(A_{π,μ}) < ε` then `η_μ̃(π*) - η_μ̃(π) ≤ ε/(1 - γ) ‖d_{π*,μ̃}/d_{π,μ}‖_∞ ≤ ε/(1 - γ)² ‖d_{π*,μ̃}/μ‖_∞`; section 15, Performance difference and simulation lemmas.
- Theorem 4.1, p. 4: under the conservative update `π_new = (1 - α)π + απ'`, `η_μ(π_new) - η_μ(π) ≥ α/(1 - γ) (A - 2αγε/(1 - γ(1 - α)))`; section 15, Policy gradient or Performance difference.

Singh and Yee, "An upper bound on the loss from approximate optimal-value functions", Machine Learning 16(3), 1994, pp. 227-233 (pp. 229-231 rendered 2026-11-12):

- Theorem, p. 229: a rule greedy for `Ṽ` with `|V* - Ṽ| ≤ ε` loses at most `2γε/(1 - γ)` at every state; section 15, Sample complexity (b4a).
- Corollary 1, p. 230: with rewards also approximated within `α`, the loss is at most `(2γε + 2α)/(1 - γ)`; section 15, Sample complexity (b4a).

Agarwal, Brantley, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of 2026-06-27 (chapter 1, section 1.5, and chapter 2, section 2.1, read 2026-11-12):

- Proposition 2.1, chapter 2: with `N ≥ c|S| log(c|S||A|/δ)/((1 - γ)⁴ε²)` samples per pair, `max_{s,a} ‖P - P̂‖₁ ≤ (1 - γ)²ε`, and `‖Q^π - Q̂^π‖_∞ ≤ ε` for all stationary policies at once; section 15, Sample complexity (a).

Mei, Xiao, Szepesvári and Schuurmans, "On the global convergence rates of softmax policy gradient methods", arXiv 2005.06392v3 (pages read: 3–6, 11–15, 18–19, 22, 27–28, 30)

- Proposition 1 (p. 3, proved p. 12): the bandit's expected reward `θ ↦ E_{a∼π_θ} r(a)` is not concave on some problems; extends Policy gradient (b2a).
- Remark 1 and eq. (12) (p. 4): for `r = (5, 4, 4)` no Łojasiewicz constant can avoid depending on `π_θ(a*)`; extends Policy gradient (b2a).
- Proposition 2 (p. 4, proved p. 19): from any start `π_t(a*)` is eventually increasing, from `t = 1` for the uniform start; extends Policy gradient (b2a) / (b2c1).
- Lemma 6 (p. 5, proved p. 19): for three arms, `inf_t π_t(1) = min_{t ≤ t₀} π_t(1)` with `t₀` the first time `π_t(1)/π_t(3) ≥ (r(2) - r(3))/(2(r(1) - r(2)))`; extends Policy gradient (b2c1).
- Proposition 3 (p. 5): an MDP and `μ` with `min_s μ(s) = 0` where gradient ascent has a non-optimal attracting stationary point; extends Policy gradient (b2c2b3).
- Lemma 8, second inequality (259) (p. 27): the Łojasiewicz bound with the weight of the greedy action set `Ā^{π_θ}(s)`; extends Policy gradient (b1) / (b2c2c′).

Agarwal, Kakade, Lee and Mahajan, "On the theory of policy gradient methods: optimality, approximation, and distribution shift", arXiv 1908.00261v5 (pages read: 14, 18, 59–68, 70–71, 75)

- Lemma 4.1 (p. 14): gradient domination for the direct parameterization, `V*(ρ) - V^π(ρ) ≤ ‖d^{π*}_ρ / d^π_μ‖_∞ max_π̄ (π̄ - π)ᵀ ∇_π V^π(μ)`; extends Policy gradient (b1).
- Lemma D.1 (pp. 70–71): `θ_s ↦ π_θ(·|s) · c` is `5‖c‖_∞`-smooth; extends Policy gradient (b2b).
- Lemma D.4 (p. 75): the log-barrier regularised softmax objective `L_λ` is `(8/(1 - γ)³ + 2λ/|S|)`-smooth; extends Policy gradient (b2b).

Sutton, McAllester, Singh and Mansour, "Policy gradient methods for reinforcement learning with function approximation", NeurIPS 12 (2000), pp. 1057–1063 (pages read: 1058–1059)

- Theorem 1, average-reward formulation (p. 1059): `∂ρ/∂θ = Σ_s d^π(s) Σ_a ∂π(s, a)/∂θ Q^π(s, a)` with `d^π` the stationary distribution; extends Policy gradient (a) (proposed as an absent row).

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
| `theories/MDP/Pmf.v` | matches | FormalML at 8ee433dc, `CertRL/pmf_monad` lines 106-300 read 2026-11-12 | cites no numbered result; the eleven upstream declarations exist and state what the header says, with the changes it lists |
| `theories/MDP/PmfFunctor.v` | matches | the same, lines 300-450 | cites no numbered result; upstream's `Pmf_bind_comm` is a `Permutation`, as here |
| `theories/MDP/PmfExpectation.v` | matches | the same, lines 451-835 | cites no numbered result; all eighteen cited declarations exist (ledger note 5 omits `expt_value_zero` and `expt_value_expt_value`, which the header names) |
| `theories/MDP/PmfSeries.v` | matches | the same, lines 528-670 and 795-814 | cites no numbered result; upstream's limit is for a zero limit only, as the header says |
| `theories/MDP/PmfVariance.v` | matches | the same, lines 835-909 | cites no numbered result; upstream's total variance zips two lists, as the header says |
| `theories/MDP/PmfFinite.v` | matches | FormalML at 8ee433dc, `CertRL/pmf_prob` lines 1-347 read 2026-11-12 | cites no numbered result; the three declarations exist |
| `theories/MDP/PmfMeasure.v` | matches | the same, lines 348-664 | cites no numbered result; the five declarations exist |
| `theories/MDP/Mdp.v` | matches | FormalML at 8ee433dc, `CertRL/mdp` lines 44-220 and 1087-1209 read 2026-11-12 | cites no numbered result; all fifteen declarations in the cited lines |
| `theories/MDP/BellmanPolicy.v` | matches | the same, lines 1211-1325 | cites no numbered result; the six declarations in the cited lines |
| `theories/Analysis/FiniteMax.v` | matches | none needed | original; cites Mathlib names for statement shapes only, no numbered result |
| `theories/MDP/BellmanOptimal.v` | matches | FormalML `CertRL/mdp` lines 1326-1452 read 2026-11-12 | cites no numbered result; the five declarations in the cited lines |
| `theories/MDP/OptimalPolicy.v` | matches | the same, lines 992-1084 and 1453-1516 | cites no numbered result; the eight declarations in the cited lines |
| `theories/Analysis/FiniteArgmax.v` | matches | none needed | original; cites Mathlib names for statement shapes only, no numbered result |
| `theories/MDP/PolicyImprovement.v` | matches | FormalML `CertRL/mdp` lines 1641-1737 read 2026-11-12 | cites no numbered result; the eight declarations in the cited lines |
| `theories/MDP/QValues.v` | matches | FormalML `CertRL/qvalues` lines 1-288 read 2026-11-12 | cites no numbered result; the thirteen declarations in the cited lines |
| `theories/MDP/FiniteHorizon.v` | matches | FormalML `CertRL/finite_time` lines 194-290 read 2026-11-12 | cites no numbered result; the ten declarations in the cited lines |
| `theories/MDP/BackwardInduction.v` | matches | the same, lines 21-192 and 292-406 | cites no numbered result; the seven declarations in the cited lines |
| `theories/Analysis/ProductLogSum.v` | matches | FormalML `QLearn/infprod` lines 406-480 read 2026-11-12 | cites no numbered result; the seven declarations in the cited lines |
| `theories/Analysis/ProductDivergent.v` | matches | the same, lines 691-722 and 959-1108 | cites no numbered result; the six declarations in the cited lines |
| `theories/Analysis/RecursionBound.v` | matches | the same, lines 724-914 and 1109-1580; Dvoretzky, Third Berkeley Symposium, 1956, (8.1)-(8.6) pp. 52-53, rendered 2026-11-12 | upstream's declarations in the cited lines; the header now names the squared form as Dvoretzky's (8.3)-(8.6) with `Fₙ ≤ 1`, the segment bound he draws from (8.2) a hypothesis here |
| `theories/Analysis/HarmonicSeries.v` | matches | FormalML `QLearn/infprod` section `Generalized_Harmonic_Series`, lines 1582-1911 read 2026-11-12 | cites no numbered result; the twelve declarations in the section |
| `theories/Analysis/RobbinsMonro.v` | matches | the same, lines 1913-2035; Dvoretzky 1956, Result 3 and (8.7)-(8.15) pp. 53-54, rendered 2026-11-12 | upstream's seven lemmas in the cited lines; the header now names them as steps (8.11)-(8.15) of the proof of Result 3, and Result 3 as not stated |
| `theories/Analysis/ProductBounds.v` | matches | FormalML `QLearn/Dvoretzky` lines 197-700 read 2026-11-12 | cites no numbered result; the twelve declarations in the cited lines |
| `theories/Analysis/AbelSummation.v` | source unread | Knopp, *Theory and Application of Infinite Series*, section 43, no edition named; closed, not in the library, 2026-11-12 | original; the `DS_lemma1` it serves exists (FormalML `QLearn/Dvoretzky` line 1283). Backlog line added |
| `theories/Analysis/DermanSacksCore.v` | matches | FormalML `QLearn/Dvoretzky` lines 745-1282 read 2026-11-12 | cites upstream `DS_1_helper`, `DS_1_part1`, `DS_1_part2`, which exist; the attribution to Derman and Sacks, 1959, is unread (backlog line of 2026-11-08) |
| `theories/Analysis/DermanSacks.v` | matches | the same, `DS_lemma1` lines 1283-1521 | the statement is upstream's `DS_lemma1` with `infinite_sum` and `cv_infty`; Derman and Sacks, 1959, unread (backlog line of 2026-11-08) |
| `theories/Analysis/SeriesThresholds.v` | matches | FormalML `utils/Sums` lines 2568-2600 read 2026-11-12 | cites no numbered result; `no_worst_converge_div` concludes `ex_series`, here bounded partial sums, as the header says |
| `theories/Analysis/SignClamp.v` | matches | FormalML `QLearn/Dvoretzky` lines 1835-1904 read 2026-11-12 | cites no numbered result; `Haux` is the assertion at line 1837 inside `Dvoretzky_DS` |
| `theories/Probability/SmallNoise.v` | matches | the same, lines 1522-1615 | cites no numbered result; both declarations in the cited lines |
| `theories/MDP/DvoretzkyAS.v` | differs, says so | Dvoretzky, Third Berkeley Symposium, 1956, Theorem p. 40, rendered 2026-11-12; FormalML `QLearn/Dvoretzky` lines 1616-1904; Derman and Sacks 1959 not read | the almost-sure form only; the header now cites p. 40: conclusion (2.9) at `θ = 0`, not (2.8), no `E X₁² < ∞`, (2.7) given a filtration. (2.8) is in map row (a3b) |
| `theories/Probability/SquareMartingale.v` | source unread | Ash, *Probability and Measure Theory*, Theorem 6.2.1, no edition named; closed, not in the library, 2026-11-12; FormalML `QLearn/slln` line 3084 read | matches upstream `Ash_6_2_1_filter`'s statement (`L²` orthogonality for its `L¹` conditional expectation zero, bounded partial sums for `ex_series`). Backlog line added |
| `theories/Analysis/DivergentScale.v` | matches | FormalML `utils/Sums` lines 2495-2531, `QLearn/Dvoretzky` lines 2296-2361; Dvoretzky 1956, (5.1) pp. 46-47, rendered 2026-11-12 | upstream declarations match; the header now names Dvoretzky's reduction of (5.1) to (2.4), which the file carries out with `ρₙ` explicit |
| `theories/Measure/SequenceSigma.v` | source unread | Folland, *Real Analysis*, Propositions 1.4 and 2.4, no edition named; closed, 2026-11-12 | original; joins the existing backlog lines asking for Folland |
| `theories/MDP/DvoretzkySimple.v` | overstated, reworded | Dvoretzky 1956, Theorem p. 40 and Generalization 5 p. 49, rendered 2026-11-12; FormalML `QLearn/Dvoretzky` lines 2529-3291 | called "Dvoretzky's theorem" without saying almost surely; header now says (2.9) only, not (2.8), the random maps his Generalization 5, the bound on `Tₙ` along the process only. Ledger note 36 extended |
| `theories/Probability/NoiseMoment.v` | matches | FormalML `QLearn/Dvoretzky` lines 3293-3700 read 2026-11-12 | cites no numbered result; the declarations in the cited lines, the bound inside `Dvoretzky_converge_W_alpha_beta_isf_seq_sum` (line 3500) |
| `theories/Probability/BelowLevel.v` | matches | FormalML `QLearn/Tsitsiklis` lines 162-300 read 2026-11-12 | cites no numbered result; `tau_coll`, `tau_int` and `IB` are `pose`s at lines 204-212 inside `lemma1_alpha_beta` |
| `theories/MDP/TsitsiklisTruncation.v` | overstated, reworded | Tsitsiklis, Machine Learning 16, 1994 (journal PDF, author's site), Lemma 1 and proof, p. 190, rendered 2026-11-12 | the lemma has one step `α(t)` and asks no square integrability; the header now cites p. 190 and names the separate step `βₙ` and `wₙ ∈ L²`; ledger note 41, map (b1) reworded, (b1b) added |
| `theories/Measure/UniformAE.v` | matches | FormalML at 8ee433dc, `QLearn/uniform_converge` lines 32-296 read 2026-11-12 | cites no numbered result; the five upstream names at the lines given |
| `theories/MDP/TsitsiklisLemma2.v` | differs, says so | Tsitsiklis 1994, Lemma 2 and proof, p. 192, rendered 2026-11-12 | the run from 0 tending to 0, which the proof takes from lemma 1, is a hypothesis; the header said so in words and now cites p. 192 and says it against the lemma; ledger note 44 |
| `theories/MDP/TsitsiklisSandwich.v` | wrong result or page | the same, Lemma 8 and the bound after it, p. 196, Lemma 3, p. 192, rendered 2026-11-12 | called the sandwich of lemma 3; it is lemma 8 in the proof of Theorem 3 (upstream's `lemma8`). Header, ledger note 46 and map (b3a) corrected; the eventual bound against the paper's lim sup named |
| `theories/MDP/TsitsiklisStarts.v` | matches | the same, p. 192 (Lemma 2, (14), (15)) | the step before lemma 3 that finds `t₀`; the header now cites it |
| `theories/MDP/TsitsiklisLemma3.v` | matches | the same, Lemma 3 and proof, p. 192 | lemma 3 for any start `t₀` with the conditions the paper finds, and the contradiction ending Theorem 1's proof; locator added |
| `theories/MDP/TsitsiklisScale.v` | differs, says so | the same, p. 191, (12)-(14), rendered 2026-11-12 | `G` rising to `M` rather than to `G₀ (1 + ε)ᵏ`, the paper's as upstream's, was named; locator added |
| `theories/MDP/TsitsiklisConstants.v` | differs, says so | the same, p. 191, (11) and `K` | `γ (1 + ε) ≤ 1` rather than `= 1`, the paper's as upstream's, was named; locator added |
| `theories/MDP/TsitsiklisNoise.v` | matches | the same, p. 191 | the paper's `w̃ = w/G` and its two conditional moments, for any bounded factor; locator added |
| `theories/MDP/TsitsiklisNorm.v` | wrong result or page | FormalML at 8ee433dc, `ProbTheory/RealVectorHilbert` line 60 read 2026-11-12 | named `utils/RealVectorHilbert`, which does not exist, and vectors of length `n + 1`; header now names `ProbTheory/RealVectorHilbert`, line 60, `vector R n`; ledger row (1724 lines) and note 55 corrected |
| `theories/MDP/TsitsiklisRuns.v` | matches | Tsitsiklis 1994, p. 192 | the runs `W̃ᵢ(t; t₀)` and `W̃ᵢ(t; 0) → 0` by lemma 1; locator added |
| `theories/MDP/TsitsiklisTheorem1.v` | overstated, reworded | the same, Theorem 1 p. 189, Assumptions 1, 2, 3, 6 pp. 188-189, proof pp. 190-192, rendered 2026-11-12 | no outdated components, unit weights, square-integrable noise not named; header, ledger note 59 and map (b4b) now do; (b4g) exists, (b1b) added |
| `theories/MDP/TsitsiklisContract.v` | differs, says so | the same, proof of Theorem 3, pp. 195-196 | the deterministic core, as it said; the header now names the induction on `Dₖ` with lemma 8 and its pages |
| `theories/MDP/TsitsiklisTheorem3.v` | overstated, reworded | the same, Theorem 3 p. 189, Assumption 5, proof pp. 195-196 | bounded iterates were named, not no outdated components, unit weights, `ρ > 0`, `wₙ ∈ L²`; header, ledger note 63 and map (b4d) now say so |
| `theories/MDP/TsitsiklisMomentBound.v` | differs, says so | the same, Assumption 2(e), p. 188 | "theorem 3 holds" there with the iterates bounded, as it said ("when the iterates are"); header now says so and cites 2(e) |
| `theories/MDP/TsitsiklisCombined.v` | overstated, reworded | the same, Theorem 3 p. 189, Assumptions 2, 3, 5 | no outdated components, unit weights, `wₙ ∈ L²` not named; header, ledger note 68 and map (b4f) now do |
| `theories/MDP/TsitsiklisEventually.v` | overstated, reworded | the same, Theorem 3 p. 189, Assumption 2(e) p. 188 | as `TsitsiklisCombined`, and moments below `A + B ‖xₜ‖²`, stronger than 2(e); header, ledger note 70, map (b4f) |
| `theories/Analysis/AveragingLimit.v` | matches | FormalML at 8ee433dc, `QLearn/jaakkola_vector` lines 728-954 read 2026-11-12 | cites no numbered result; upstream names at the lines given |
| `theories/Analysis/PowerProduct.v` | matches | the same, lines 955-1168 and 1789-1831; `QLearn/lim_add` (343 lines) | cites no numbered result; the Weierstrass product inequality by name |
| `theories/MDP/JaakkolaClip.v` | matches | the same, lines 25-166 and 2236-2363 | cites no numbered result; "the source's definition" is upstream's |
| `theories/MDP/JaakkolaCompare.v` | matches | Jaakkola, Jordan and Singh, Neural Computation 6(6), 1994, authors' copy (18 pp., no journal pagination), proof of Lemma 3, p. 15, rendered 2026-11-12 | a step of the proof, as it said; the header now names the bound and its page |
| `theories/MDP/JaakkolaLemma3.v` | overstated, reworded | the same, Lemma 3 and proof, p. 15 | clipping named, not `βₜ ≤ αₜ ≤ 1` at every point for `E{βₙ\|Pₙ} ≤ E{αₙ\|Pₙ}`; header, ledger note 79, map (c4) now say so; (c8) added |
| `theories/MDP/JaakkolaLemma3Full.v` | overstated, reworded | the same, Lemma 3, p. 15 | the same difference; header and ledger row now say so |
| `theories/MDP/JaakkolaSplit.v` | matches | the same, proof of Theorem 1, (22), p. 16 | the runs (22) and the first bound, in the maximum norm; locator added |
| `theories/MDP/JaakkolaAbsorb.v` | matches | the same, p. 16 | the step with `γ (C + 1)/C < 1`; locator added |
| `theories/MDP/JaakkolaBounded.v` | overstated, reworded | the same, Theorem 1, pp. 6 and 15, proof p. 16 | bounded iterates named, not `βₜ ≤ αₜ ≤ 1` at every point, `Σ βₜ²` below a constant, the maximum norm, `wₙ ∈ L²`; header, ledger note 85 now do; (c8) added |
| `theories/MDP/JaakkolaUnbounded.v` | overstated, reworded | the same | the differences of `JaakkolaBounded` less the bound; header and ledger note 87 |
| `theories/MDP/JaakkolaEventually.v` | overstated, reworded | the same | `βₜ ≤ αₜ` at every point; `αₜ ≤ 1` and tails from a given `N`, or uniform convergence, for `Σ αₙ², Σ βₙ² < ∞`; header and ledger note 89 |
| `theories/MDP/JaakkolaWeighted.v` | overstated, reworded | the same | the paper's weighted norm, with `JaakkolaEventually`'s step-size conditions; header and ledger note 91 |
| `theories/MDP/JaakkolaWeightedAlpha.v` | overstated, reworded | the same | `β = α`; tails from a given `N` or uniform convergence for `Σ αₙ² < ∞`; header and ledger note 92 |
| `theories/MDP/QLearnIterates.v` | matches | FormalML at 8ee433dc, `QLearn/Tsitsiklis` lines 9440-10010 read 2026-11-12 (`qlearn_Qmin` 9465, `rv_qmin1` 9673, `qlearn_Q` 9951, `qlearn_Q_rv` 9960) | cites no numbered result |
| `theories/Measure/MeasurableSelect.v` | matches | the same, `rv_qmin1`, line 9673 | original; upstream for the statement only |
| `theories/MDP/QLearnNoise.v` | matches | FormalML at 8ee433dc, `QLearn/jaakkola_vector` `qlearn_jaakkola` lines 6606-7582, 6855-7098 read 2026-11-12 | cites no numbered result |
| `theories/MDP/PmfSelect.v` | matches | none | original; cites nothing |
| `theories/MDP/QLearnMoment.v` | matches | the same, `qlearn_jaakkola` | cites no numbered result |
| `theories/MDP/QLearnConverge.v` | matches | the same, `qlearn_jaakkola` 6606, `Jaakkola_alpha_uniformly_fintype` 6320 | cites no numbered result; Theorem 2 of Jaakkola, Jordan and Singh is compared in `QLearnOptimal` |
| `theories/Measure/CondExpPosL2.v` | source unread | Williams, *Probability with Martingales*, CUP 1991, section 9.5: closed book, not read | backlog |
| `theories/MDP/TemporalDifference.v` | wrong result or page | Agarwal, Jiang, Kakade and Sun, working drafts of 31 Jan 2022 (V3) and 27 Jun 2026, searched; Jaakkola, Jordan and Singh, authors' copy, p. 8, rendered 2026-11-12 | the book treats neither TD(0) nor Jaakkola, Jordan and Singh; their p. 8 states TD(λ) converges to one-action Q-learning's predictions, the file's reduction. Header, ledger note 17, map TD (a) corrected |
| `theories/MDP/StationaryNorm.v` | differs, says so | Tsitsiklis and Van Roy, IEEE TAC 42(5), 1997, MIT open copy, lemma 1, p. 680, rendered 2026-11-12 | lemma 1 is for a finite or countable space under assumption 1-1; the file has finitely supported mass functions, stationarity only, squared norms; the header now says so, and that `E_d (u · P u) ≤ ‖u‖²_d` is not in the lemma; ledger note 18 likewise |
| `theories/MDP/LinearTDMean.v` | wrong result or page | the same, lemmas 3, 8 and 9, pp. 681-683, theorem 1, p. 679, section VI, p. 684, rendered 2026-11-12 | lemma 3 (`T^(λ)` maps `L²(S, D)` into itself) was cited for the monotonicity, which is the last inequality of lemma 9's proof at λ = 0; the update is lemma 8's; only the uniqueness of theorem 1 (3); header, ledger note 20, map row (b1) corrected; absent row (b1b) |
| `theories/MDP/FiniteSelect.v` | matches | none cited | "Original."; names only Quince modules |
| `theories/MDP/LinearTDSample.v` | overstated, reworded | the same, section II, p. 676, lemma 9, p. 683, rendered 2026-11-12 | the header cites the paper for the update only; ledger note 22 said "statements from" the paper, which has the update (section II) and the drift (lemma 9's proof) but not the bound on `\|G\|²`; note 22 reworded |
| `theories/MDP/LinearTDIterates.v` | matches | the same, section II, p. 676, rendered 2026-11-12 | cited for the update, section II's `r_{t+1} = r_t + γ_t d_t z_t` at λ = 0 |
| `theories/MDP/LinearTDNoise.v` | source unread | Williams, *Probability with Martingales*, section 9.7, closed | the only work cited |
| `theories/MDP/LinearTDConverge.v` | differs, says so | Tsitsiklis and Van Roy, the same, theorem 1, p. 679, rendered 2026-11-12; Robbins and Siegmund (1971), cited for the method only, not read | the header named i.i.d. sampling and the step-size bound; it now also names theorem 1, part 2, λ = 0, a finite space with state rewards and the fixed point assumed; ledger note 25 likewise; λ > 0 as absent row (c4d) |
| `theories/MDP/ChainMixing.v` | differs, says so | Levin, Peres and Wilmer, 2nd edition, authors' PDF, theorem 4.9, pp. 52-53, proposition 1.7, p. 7; Meyn and Tweedie (1993), online edition, theorem 16.0.2, p. 389; rendered 2026-11-12 | 4.9 assumes irreducible and aperiodic; the file assumes the minorisation its proof derives from them, which is Meyn and Tweedie's (v); header, ledger note 19 and map row (c1) now say so with editions; absent row (c1b) |
| `theories/MDP/ChainProcess.v` | differs, says so | Levin, Peres and Wilmer, 2nd edition, section 1.1, (1.1), p. 2, (1.10), p. 4, rendered 2026-11-12 | the Markov property is assumed over a filtration in product form; (1.1) conditions on the chain's histories of positive probability; header and ledger note 26 now say so, with locators |
| `theories/MDP/ChainCondExp.v` | source unread | Williams, *Probability with Martingales*, chapter 9, closed | the only work cited |
| `theories/MDP/ChainPoissonBounds.v` | source unread | Benveniste, Métivier and Priouret, *Adaptive Algorithms and Stochastic Approximations*, Springer 1990, part II, chapter 2, closed | the only work cited |
| `theories/MDP/ChainPoisson.v` | source unread | the same, closed | the only work cited |
| `theories/MDP/ChainPoissonFinite.v` | source unread | the same, closed | the only work cited |
| `theories/MDP/LinearTDPoisson.v` | source unread | Benveniste, Métivier and Priouret, closed; Tsitsiklis and Van Roy, section VI, pp. 683-685, rendered 2026-11-12 | section VI writes the step as `A(X)r + b(X)` and bounds `Σₜ ‖E[A(Xₜ) \| X₀] - A‖`, matching the affine form; the Poisson solution is attributed to the closed book |
| `theories/MDP/LinearTDChainStep.v` | source unread | the same | section VI applies theorem 2 (the book's theorem 17, p. 239, as the paper cites it) and has no perturbed Lyapunov function; the header attributes the perturbation to the closed book |
| `theories/MDP/LinearTDChainBound.v` | source unread | the same | as `LinearTDChainStep`: the bounds on the perturbation are not in section VI |
| `theories/MDP/ChainStepNoise.v` | matches | Levin, Peres and Wilmer, 2nd edition, section 1.1, (1.1), p. 2, rendered 2026-11-12 | cited for the Markov property, used through `ChainProcess`'s set form; no numbered result |
| `theories/MDP/LinearTDChainIterates.v` | wrong result or page | Tsitsiklis and Van Roy, the same, section II, p. 676, section VI, pp. 683-685, rendered 2026-11-12 | section VI has no iterates and no measurability; the iterates along the chain are section II's at λ = 0; header and ledger note 35 corrected |
| `theories/MDP/LinearTDChainNoise.v` | source unread | Williams, section 9.7, closed; Tsitsiklis and Van Roy, section VI, rendered 2026-11-12 | section VI has no noise decomposition; taking out what is known is attributed to the closed book |
| `theories/MDP/LinearTDChainSets.v` | source unread | Benveniste, Métivier and Priouret, closed; Tsitsiklis and Van Roy, section VI, rendered 2026-11-12 | the almost-supermartingale inequality is not in section VI, which applies theorem 2 |
| `theories/MDP/LinearTDChainShift.v` | source unread | the same | as `LinearTDChainSets`; ledger note 38 cites section VI alone |
| `theories/MDP/LinearTDChainConverge.v` | overstated, reworded | Tsitsiklis and Van Roy, the same, theorem 1, p. 679, section VI, pp. 683-685, rendered 2026-11-12; Benveniste, Métivier and Priouret closed | cited theorem 1 whole; the file proves part 2 at λ = 0 on a finite chain under Doeblin's condition, with state rewards, `0 < c`, step bounds and `θs` assumed; header, ledger note 39, map row (c4c) reworded; absent row (c4d) |
| `theories/MDP/BellmanResidual.v` | matches | Kakade and Langford, ICML 2002, (2.1) section 2 and lemma 6.1 with its proof, section 6 (pp. 2 and 6 of the 8-page PDF), rendered 2026-11-12; Agarwal et al., *RL: Theory and Algorithms*, draft of 2026-06-27, chapter 1, read | cites no numbered result; the header's "section 6" now names (2.1) and the telescoping proof of lemma 6.1; ledger note 40 likewise |
| `theories/MDP/PerformanceDifference.v` | overstated, reworded | the same, lemma 6.1, p. 6 of the PDF; Agarwal et al., the same draft, lemmas 1.16 and 2.2, read 2026-11-12 | lemma 6.1 is for stochastic policies and a start distribution `μ`, values normalised by `1 - γ`; the file is for deterministic rules from one state. Header, ledger note 41 and map row reworded; row (b) added |
| `theories/Probability/FiniteUnion.v` | matches | none (original) | cites no source |
| `theories/MDP/EmpiricalPmf.v` | matches | none (original) | cites no source |
| `theories/MDP/SampleComplexity.v` | matches | Agarwal et al., the same draft, chapter 2, section 2.1, read 2026-11-12 | cites a chapter only; the header says it is for the value of one rule |
| `theories/MDP/DiscountedTelescope.v` | matches | none (original; docs/hints route) | cites no source |
| `theories/MDP/TotalVariance.v` | differs, says so | Azar, Munos and Kappen, Machine Learning 91(3), 2013, manuscript hal-00831875v1, pp. 7-8, lemma 6 p. 12, lemma 7 pp. 13-14 (printed pages), rendered 2026-11-12 | states not pairs, reward variance, `Σ` as a discounted sum named; "which is `√2 β^{3/2}`" now "at most", since `√((1+γ)β)β ≤ √2 β^{3/2}`; map row (a1) added |
| `theories/MDP/ReturnLaw.v` | differs, says so | the same, pp. 7-8, rendered | the truncation at `n` steps and the states named |
| `theories/MDP/ReturnVariance.v` | differs, says so | the same, lemma 6 and proof, pp. 12-13, rendered | `Σ` as the limit of truncated-return variances, states, the proof not the paper's: all named |
| `theories/MDP/SampleComplexityBernstein.v` | differs, says so | the same, theorem 1 pp. 6-7, lemmas 4, 5, 7 pp. 11-14, rendered | one rule, lemma 4 replaced: named |
| `theories/MDP/SampleComplexityBernsteinUnion.v` | differs, says so | the same, proofs of lemmas 4 (p. 11) and 5 (p. 12), rendered | the events and constants named as the file's |
| `theories/MDP/PluginMean.v` | matches | none (original) | cites no numbered result |
| `theories/MDP/OptimalSimulation.v` | differs, says so | the same, lemma 2, pp. 9-10, rendered | values, not the paper's component-wise Q bounds, named; map row (b2a1) added for the action-value form |
| `theories/MDP/OptimalVarianceBound.v` | differs, says so | the same, lemmas 2 and 5, pp. 9 and 12, rendered | values, lemma 4 replaced, events as hypotheses: named |
| `theories/MDP/PairBernstein.v` | differs, says so | the same, lemma 5 and its proof, p. 12, rendered | the first step of lemma 5's proof (true variance, any bounded `g`); the header now says (11)-(12) in plug-in variances are not proved; map row (b2c) added |
| `theories/MDP/OptimalTarget.v` | differs, says so | the same, lemma 3 and proof, pp. 10-11, rendered | cites lemma 3 for the shape of its deviation; the header now says the lemma's bounds are OptimalSimulation's and OptimalSampleComplexity's, over pairs not states |
| `theories/MDP/OptimalSampleComplexity.v` | differs, says so | the same, lemmas 2, 3, 5, 8, pp. 9-14, rendered | header adds: values not lemma 8's action values, terms not (20)'s `ε'` |
| `theories/MDP/SampleBudgetBound.v` | differs, says so | the same, lemma 8 (20), p. 14, rendered | the leading term quoted correctly; constant 10 and absorbed lower-order terms named |
| `theories/MDP/SampleBudgetLevel.v` | differs, says so | the same, lemma 8, p. 14, rendered | one level `ln(6M/δ)` for the paper's logs named |
| `theories/MDP/OptimalSampleBudget.v` | differs, says so | the same, lemma 8 p. 14, proof of theorem 1 p. 15, rendered | optimal values, `β³L ≤ N` absorbing lower terms: named |
| `theories/MDP/SampleBudgetIterates.v` | differs, says so | the same, lemma 1 p. 8, proof of theorem 1 p. 15, rendered | value iteration from `0`, values, `γᵏB`: named |
| `theories/MDP/SampleBudgetQIterates.v` | differs, says so | the same, theorem 1 pp. 6-7, lemma 1 p. 8, p. 15, rendered | `3ε`, Q-value iteration only, from `0`: named |
| `theories/MDP/GreedyQLoss.v` | differs, says so | the same, corollary 1 p. 9, rendered; Singh and Yee, Machine Learning 16(3), 1994, theorem p. 229, corollary 2 p. 231, rendered 2026-11-12 | Singh and Yee, "not read", now read: their corollary 2 is `greedy_q_value`; header and ledger note 97 updated |
| `theories/MDP/RuleSimulation.v` | differs, says so | Azar et al., lemma 10 and proof, p. 15, rendered | the sign remark corrected: the paper writes `P - P̂` in its proof's first line too; the difference of resolvents gives `P̂ - P`. Header and ledger note 97 reworded |
| `theories/MDP/RuleDevUnion.v` | differs, says so | the same, lemmas 12 and 13, pp. 16-17, rendered | the union over rules replacing lemma 12 named; map row (b4b1) added for lemma 13 through lemma 12 |
| `theories/MDP/RuleLossBound.v` | differs, says so | the same, lemma 11 p. 16, lemma 14 pp. 17-18, rendered | (24) misdescribed: `σ̂_{Q̂*} ≤ σ̂_{Q̂^{π_k}} + γ²‖Q̂^{π_k} - Q̂*‖²`, now so; lemma 14 pages extended to pp. 17-18 (ledger 99) |
| `theories/MDP/PluginRuleLoss.v` | differs, says so | the same, lemma 14, pp. 17-18, rendered | the header now repeats RuleLossBound's differences (values, kernel deviations over rules, constants unset); pages extended (ledger 109) |
| `theories/MDP/RuleBudgetParams.v` | overstated, reworded | the same, (25) p. 17, end of lemma 14's proof and proof of theorem 2, p. 18, rendered | called "the parameters of theorem 2"; the paper's (25) has `\|X\| log(4N/δ)` and assumes `ε ≤ c√(β/(γ\|X\|))`. Header and ledger note 110 now name both |
| `theories/Probability/BernoulliHistory.v` | matches | the same, section 4.2, pp. 18-23, rendered | cites theorem 3 as context only |
| `theories/Probability/TwoPointBound.v` | differs, says so | the same, lemmas 15 and 16, pp. 20-23, rendered | "this is lemma 16" now "the two-point step of lemma 16", with abstract targets `c₀`, `c₁` and its own constants named; ledger note 63 likewise |
| `theories/MDP/HardChain.v` | matches | the same, figure 1, section 4.2, pp. 18-19, `Q*` on p. 19, rendered | the class as figure 1, with `p` per pair where the paper has one per model |
| `theories/MDP/HardChainParams.v` | differs, says so | the same, α p. 21, `c'₁ = 8` p. 22, `p` and `c₁ = 8100`, `γ ≥ 0.4` p. 23, rendered | own constants named |
| `theories/MDP/HardChainRate.v` | wrong result or page | the same, lemma 16 pp. 21-23, rendered | cited pp. 21-22, while `c₁ = 8100` and `γ ≥ 0.4` are on p. 23; now pp. 21-23 with the consequence at `p = (4γ-1)/(3γ)` |
| `theories/Combinatorics/FiniteProduct.v` | matches | Mathlib at 56a0058: `Finset.prod_mul_distrib` (Algebra/BigOperators/Group/Finset/Basic.lean:310), `Finset.prod_univ_sum` (Algebra/BigOperators/Ring/Finset.lean:157), read 2026-11-12 | statement shapes; Quince's law sums over whole finite types where Mathlib's takes `Finset`s `t i` |
| `theories/Probability/PairHistory.v` | differs, says so | Azar et al., lemma 17 and proof, pp. 23-24, rendered | counts in advance, per-pair models named |
| `theories/Probability/PairAverage.v` | differs, says so | the same, pp. 23-24, rendered | per-pair models averaged in place of two models, estimators reading all draws: named |
| `theories/MDP/HardChainPairs.v` | overstated, reworded | the same, lemma 17 (31) p. 23, proof pp. 23-24, rendered | called lemma 17; it proves the bound in its proof, the count `T` of the statement being HardChainBound's. Header, ledger note 103 and map (b5c1) reworded |
| `theories/MDP/HardChainBound.v` | differs, says so | the same, theorem 3 and definition 1 p. 7, end of lemma 17's proof p. 24, rendered | constants, `N`, counts in advance named |
| `theories/Probability/AdaptiveHistory.v` | wrong result or page | the same, footnote 6 p. 7, footnote 8 p. 23, rendered | footnote 8 says only that `T_z` is random; footnote 6 lets samples be drawn arbitrarily; header and ledger note 66 now cite both, the adaptive choice the file's |
| `theories/Probability/MassTwoPoint.v` | matches | the same, lemma 16, pp. 21-23, rendered | a tool "for lemma 16"; claims no numbered result |
| `theories/Probability/AdaptiveTwoPoint.v` | differs, says so | the same, footnotes 6 and 8, lemma 16, pp. 7, 21-23, rendered | now "the two-point step of lemma 16", models of success probabilities; footnote 6 added; ledger note 68 likewise |
| `theories/MDP/HardChainAdaptive.v` | differs, says so | the same, theorem 3, footnotes 6 and 8, lemma 16, proof of lemma 17, pp. 7, 21-24, rendered | the paper's reduction (p. 23) was called one to non-adaptive algorithms; it is to estimates reading each pair's own draws, counts random. Reworded; footnote 6 added |
| `theories/Analysis/LimitFiniteSum.v` | matches | none cited (original) | no numbered result cited |
| `theories/MDP/StochasticPolicy.v` | wrong result or page | Sutton, McAllester, Singh, Mansour, NeurIPS 12 (2000), section 1, p. 1058; Agarwal, Jiang, Kakade, Sun, RL: Theory and Algorithms, draft of Jan. 31, 2022, ch. 1; rendered/read 2026-11-12 | definitions match; the header gave neither the venue nor the book's version; both added with the page |
| `theories/MDP/PolicyGradient.v` | overstated, reworded | Sutton et al., NeurIPS 12 (2000), theorem 1, p. 1059; AJKS draft of Jan. 31, 2022, ch. 11 (theorem 11.4); rendered 2026-11-12 | theorem 1 covers the average-reward and start-state formulations; the file proves the start-state one only, for `γ < 1`, finite states and one real parameter; header now says so, book version added |
| `theories/MDP/SoftmaxPolicy.v` | wrong result or page | Agarwal, Kakade, Lee, Mahajan, arXiv 1908.00261v5, lemma C.1, p. 59; Mei, Xiao, Szepesvári, Schuurmans, arXiv 2005.06392v3, lemma 1, p. 3; rendered 2026-11-12 | cited as "(2021)" and "(2020)" with no arXiv id or page; ids and pages added, and the header now says the gradient is along a direction from a start state |
| `theories/MDP/SoftmaxPartial.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, lemma 1 (p. 3), lemma 8 and eq. (266) (pp. 6, 27–28); Agarwal et al., arXiv 1908.00261v5, lemma C.1 (p. 59); rendered 2026-11-12 | "following lemma 8" for a file proving a step of its proof (lemma 1 at the coordinates `(x, σ x)`, as in (266)); reworded, ids added |
| `theories/MDP/SoftmaxDomination.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, lemma 8, p. 6 (proof p. 28); Agarwal et al., arXiv 1908.00261v5, lemma 4.1, p. 14; rendered 2026-11-12 | header said the ℓ1 form "gives their ℓ2 statement"; it gives it only with `ρ = μ` and `1/((1 - γ) min μ)` in place of their mismatch coefficient, which that only bounds, so not theirs; reworded; lemma 4.1 is the direct parameterization's |
| `theories/MDP/BanditSoftmax.v` | matches | Mei et al., arXiv 2005.06392v3, section 3.2.1, eq. (10), p. 3; rendered 2026-11-12 | `Cov(d, r) = Σ_a g(a) d(a)` with `g(a) = π(a)(r(a) - V)` is (10) along a direction |
| `theories/MDP/BanditSmooth.v` | differs, says so | Mei et al., arXiv 2005.06392v3, lemma 2, p. 4; rendered 2026-11-12 | lemma 2 is two-sided `5/2`-smoothness; the file proves the lower (ascent) half with constant 1, as the header says |
| `theories/MDP/BanditAscent.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, update 1, lemmas 3 and 4, p. 4 (proof pp. 14–15); rendered 2026-11-12 | header called the pseudo-rate "lemma 4"; the file proves its first bound only (for any `η ≤ 2`, `m` for `c_t`); header and docstring now say "first bound", the second being BanditRegret's for `m = 1/K` |
| `theories/MDP/BanditRanked.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, theorem 3 and proposition 2, p. 4 (proofs p. 19); rendered 2026-11-12 | header and two docstrings called `δ_T (T + 1) ≤ 5K²` "theorem 3"; it is theorem 3's first bound (the sum bound is BanditRegret's); reworded |
| `theories/MDP/BanditRegret.v` | differs, says so | Mei et al., arXiv 2005.06392v3, theorem 3 (p. 4, proof p. 19), lemma 4 second part (pp. 14–15); rendered 2026-11-12 | theorem 3's sum bound matches with `t = s + 1`; lemma 4's second part only with `1/K` for `c_T`, words added |
| `theories/MDP/BanditLipschitz.v` | matches | Mei et al., arXiv 2005.06392v3, section 3.2.1, pp. 3–4; rendered 2026-11-12 | cites a section, no numbered result |
| `theories/MDP/SoftmaxDirection.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, lemma 7 and the bound before it, p. 6; rendered 2026-11-12 | cited "lemma 7" for the `Q ∈ [0, 1/(1-γ)]` bounds and a per-state step toward its ascent half (SoftmaxSmooth's); reworded |
| `theories/MDP/SoftmaxSmooth.v` | wrong result or page | Mei et al., arXiv 2005.06392v3, lemma 7, p. 6 (proof pp. 22–27, constant `4/(1-γ)³` in (257)); Agarwal et al., arXiv 1908.00261v5, lemma D.4, p. 75; rendered 2026-11-12 | the lemma 7 part differs and says so (ascent half); the Agarwal citation had no id or result; lemma D.4 at `λ = 0` added |
| `theories/MDP/SoftmaxGradient.v` | wrong result or page | Mei et al., arXiv 2005.06392v3, lemma 1, p. 3 (proof p. 11); rendered 2026-11-12 | lemma 1 is on page 3, not page 6; corrected (ledger 56 too) |
| `theories/MDP/SoftmaxStep.v` | differs, says so | Mei et al., arXiv 2005.06392v3, algorithm 1 (p. 3), theorem 4 (p. 6); rendered 2026-11-12 | step `(1-γ)³/4` for their `(1-γ)³/8`, as said; algorithm 1's page (3) added |
| `theories/MDP/SoftmaxGap.v` | matches | Mei et al., arXiv 2005.06392v3, lemma 8 and theorem 4, p. 6; rendered 2026-11-12 | the gap `V*(ρ) - V_θ(ρ)` with `ρ = μ`, written out in the header's formula |
| `theories/MDP/SoftmaxLojasiewicz.v` | differs, says so | Mei et al., arXiv 2005.06392v3, lemma 8, p. 6; rendered 2026-11-12 | header named the `1/μ(x)` weighting; added that it replaces their mismatch coefficient and that `ρ = μ` |
| `theories/MDP/SoftmaxRate.v` | differs, says so | Mei et al., arXiv 2005.06392v3, theorem 4 and lemma 9, p. 6; rendered 2026-11-12 | lower bound `c` assumed and constants differ, as said; added "their `ρ` is `μ` here" |
| `theories/MDP/BanditLists.v` | matches | none cited (original) | no numbered result cited |
| `theories/MDP/BanditMonotone.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, lemma 5 (p. 4), its proof pp. 15–18, claim c) p. 18; rendered 2026-11-12 | "following lemma 5" for one step of an argument replacing claim c) of its proof; reworded, Agarwal's theorem 5.1 named |
| `theories/MDP/BanditPotential.v` | overstated, reworded | the same | the same rewording: a step in place of claim c) |
| `theories/MDP/BanditTrail.v` | overstated, reworded | the same | the same rewording: a step in place of claim c) |
| `theories/MDP/BanditStall.v` | overstated, reworded | the same | the same rewording: a step in place of claim c) |
| `theories/MDP/BanditEventually.v` | overstated, reworded | the same | the same rewording: the conclusion replacing claim c) |
| `theories/MDP/BanditShare.v` | overstated, reworded | Mei et al., arXiv 2005.06392v3, lemma 5 and theorem 2 (p. 4, proofs pp. 15–19), remark p. 5; rendered 2026-11-12 | cited theorem 2, which BanditLower proves; dropped; lemma 5 (theirs `η = 2/5`, one optimal arm) for the summed weight, any `0 < η < 2` |
| `theories/MDP/BanditLower.v` | differs, says so | Mei et al., arXiv 2005.06392v3, theorem 2 (p. 4), remark (p. 5), eq. (67), p. 13; rendered 2026-11-12 | the `\|l\|` factor and a lower bound in place of their infimum are named |
| `theories/MDP/SoftmaxImprove.v` | wrong result or page | Agarwal et al., arXiv 1908.00261v5, lemma C.2 (pp. 60–61), lemma D.1 (pp. 70–71); rendered 2026-11-12 | header said their step bound came from "a smoothness constant 5/2"; it comes from lemma D.1's `5‖c‖_∞` with `‖c‖_∞ ≤ 1/(1-γ)`; corrected |
| `theories/MDP/SoftmaxLimits.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, lemmas C.3 (p. 61), C.4 (p. 62); rendered 2026-11-12 | pair by pair rather than one `T` and `Δ`, at SoftmaxStep's step, as said |
| `theories/MDP/SoftmaxVanish.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, lemma C.5, pp. 62–63; rendered 2026-11-12 | `μ(x) > 0` at the one state, as said |
| `theories/MDP/SoftmaxScores.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, lemma C.6 (p. 63), proof of C.7 (p. 64); rendered 2026-11-12 | "from some time on" for their `t ≥ T_1`; gradient sum from C.7's proof, as said |
| `theories/MDP/SoftmaxUnbounded.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, lemma C.7, pp. 63–64; rendered 2026-11-12 | eventual bounds in place of limits of max and min, as said |
| `theories/MDP/SoftmaxTrail.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, proof of lemma C.11, pp. 65–66; rendered 2026-11-12 | a bound on every score in place of their sums over times, as said |
| `theories/MDP/SoftmaxDiverge.v` | overstated, reworded | Agarwal et al., arXiv 1908.00261v5, lemma C.11, pp. 65–66; rendered 2026-11-12 | cited lemma C.11 whole; the file proves its second claim (the first is SoftmaxScores' `score_up_from`); reworded |
| `theories/MDP/SoftmaxOrder.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, lemmas C.8 (p. 64), C.10 (p. 65); rendered 2026-11-12 | C.8 for limit advantage `≤ 0`, C.10 one action at a time, as said |
| `theories/MDP/SoftmaxLead.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, lemmas C.9 (pp. 64–65), C.12 (p. 67); rendered 2026-11-12 | `B₀` over all actions, by excluded middle, as said |
| `theories/MDP/SoftmaxRestTerms.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, eqs. (46), (47), pp. 67–68; rendered 2026-11-12 | constants and a non-negative (not positive) conclusion, as said |
| `theories/MDP/SoftmaxNoGain.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, proof of theorem 5.1, pp. 67–68; rendered 2026-11-12 | a non-rising sum in place of a negative one, as said |
| `theories/MDP/SoftmaxOptimal.v` | differs, says so | Agarwal et al., arXiv 1908.00261v5, theorem 5.1, p. 18; rendered 2026-11-12 | theorem 5.1 allows every `η ≤ (1-γ)³/8`; the file uses the one step `(1-γ)³/4`; the header named only "SoftmaxRate's step size", and now says so |
| `theories/MDP/SoftmaxRuleWeight.v` | differs, says so | Mei et al., arXiv 2005.06392v3, lemma 9 and theorem 4 (p. 6), lemma 9's proof p. 30; rendered 2026-11-12 | uniqueness of the optimal action (their `Δ*(s) > 0`) and SoftmaxRate's form of the rate, as said |
| `theories/MDP/SoftmaxOptimalSet.v` | differs, says so | Mei et al., arXiv 2005.06392v3, remark p. 5, eq. (260) p. 27; rendered 2026-11-12 | `c/K` for `c/√(SA)`, no performance difference for stochastic policies, as said |
| `theories/MDP/SoftmaxOptimalWeight.v` | differs, says so | Mei et al., arXiv 2005.06392v3, remark p. 5, lemma 9 (pp. 6, 30), theorem 4 (p. 6); rendered 2026-11-12 | the summed-weight form of lemma 9 and theorem 4 is new, as said |
