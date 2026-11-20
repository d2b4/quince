# FormalML: Markov decision processes

Rows for the files under `theories/MDP/` ported from FormalML. The
source's URL, licence, exclusions and pinned commit are in
`FormalML.md`.

| FormalML module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| CertRL/pmf_monad [1] | `theories/MDP/Pmf.v` | 909 | reproved [2] |
| CertRL/pmf_monad [3] | `theories/MDP/PmfFunctor.v` | 909 | reproved [4] |
| CertRL/pmf_monad [5] | `theories/MDP/PmfExpectation.v` | 909 | reproved [6] |
| CertRL/pmf_monad [7] | `theories/MDP/PmfSeries.v` | 909 | reproved [8] |
| CertRL/pmf_monad [9] | `theories/MDP/PmfVariance.v` | 909 | reproved [10] |
| CertRL/pmf_prob (`pmf_PMF_fun`, `pmf_infinite_sum_finite`, `pmf_PMF`, lines 1-347 read) | `theories/MDP/PmfFinite.v` | 664 | reproved [11] |
| CertRL/pmf_prob [12] | `theories/MDP/PmfMeasure.v` | 664 | reproved [13] |
| CertRL/mdp [14] | `theories/MDP/Mdp.v` | 1737 | reproved [15] |
| CertRL/mdp [16] | `theories/MDP/BellmanPolicy.v` | 1737 | reproved [17] |
| CertRL/mdp [18] | `theories/MDP/BellmanOptimal.v` | 1737 | reproved [19] |
| CertRL/mdp [20] | `theories/MDP/OptimalPolicy.v` | 1737 | reproved [21] |
| CertRL/mdp [22] | `theories/MDP/PolicyImprovement.v` | 1737 | reproved [23] |
| CertRL/qvalues [24] | `theories/MDP/QValues.v` | 905 | reproved [25] |
| CertRL/finite_time [26] | `theories/MDP/FiniteHorizon.v` | 406 | reproved [27] |
| CertRL/finite_time [28] | `theories/MDP/BackwardInduction.v` | 406 | reproved [29] |
| QLearn/Dvoretzky [30] | `theories/MDP/DvoretzkyL2.v` | 4167 | reproved [31] |
| QLearn/Dvoretzky (`IsFiniteExpectation_mult_sign`, `DS_Dvor_ash_6_2_1`, `Dvoretzky_DS`, lines 1616-1904 read) | `theories/MDP/DvoretzkyAS.v` | 4167 | reproved [32] |
| QLearn/Dvoretzky [33] | `theories/MDP/DvoretzkyExtended.v` | 4167 | reproved [34] |
| QLearn/Dvoretzky [35] | `theories/MDP/DvoretzkySimple.v` | 4167 | reproved [36] |
| QLearn/Dvoretzky (`Dvoretzky_converge_W_alpha_beta_isf_seq_sum`, lines 3500-3750 read) | `theories/MDP/DvoretzkyAlphaBeta.v` | 4167 | reproved [37] |
| QLearn/Dvoretzky [38] | `theories/MDP/DvoretzkyAlphaBetaBounds.v` | 4167 | reproved [39] |
| QLearn/Tsitsiklis (`lemma1_bounded_alpha_beta`, `lemma1_bounded_alpha_beta_uniform`, lines 1-161 read) | `theories/MDP/TsitsiklisLemma1.v` | 11973 | reproved [40] |
| QLearn/Tsitsiklis (`lemma1_alpha_beta`, `lemma1_alpha_beta_uniform`, `lemma1_alpha_beta_alt`, lines 162-983 read) | `theories/MDP/TsitsiklisTruncation.v` | 11973 | reproved [41] |
| QLearn/Tsitsiklis (`lemma1_alpha_beta_shift`, lines 984-1108 read) | `theories/MDP/TsitsiklisShift.v` | 11973 | reproved [42] |
| QLearn/Tsitsiklis [43] | `theories/MDP/TsitsiklisLemma2.v` | 11973 | reproved [44] |
| QLearn/Tsitsiklis [45] | `theories/MDP/TsitsiklisSandwich.v` | 11973 | reproved [46] |
| QLearn/Tsitsiklis (`lemma3_pre0`, `lemma3_pre1`, `lemma3_pre1_beta`, lines 2604-2824 read) | `theories/MDP/TsitsiklisStarts.v` | 11973 | reproved [47] |
| QLearn/Tsitsiklis [48] | `theories/MDP/TsitsiklisLemma3.v` | 11973 | reproved [49] |
| QLearn/Tsitsiklis (the sequences `M` and `G` and the assertions on them inside `Tsitsiklis1`, lines 3239-3560 read) | `theories/MDP/TsitsiklisScale.v` | 11973 | reproved [50] |
| QLearn/Tsitsiklis [51] | `theories/MDP/TsitsiklisConstants.v` | 11973 | reproved [52] |
| QLearn/Tsitsiklis [53] | `theories/MDP/TsitsiklisNoise.v` | 11973 | reproved [54] |
| ProbTheory/RealVectorHilbert [55] | `theories/MDP/TsitsiklisNorm.v` | 1724 | reproved [56] |
| QLearn/Tsitsiklis [57] | `theories/MDP/TsitsiklisRuns.v` | 11973 | reproved [58] |
| QLearn/Tsitsiklis (`Tsitsiklis1`, lines 3239-4217 read) | `theories/MDP/TsitsiklisTheorem1.v` | 11973 | reproved [59] |
| QLearn/Tsitsiklis (`Tsitsiklis1_Jaakkola_beta`, `Tsitsiklis1_Jaakkola_beta_uniform`, lines 4218-6254 read) | `theories/MDP/TsitsiklisBeta.v` | 11973 | reproved [60] |
| QLearn/Tsitsiklis [61] | `theories/MDP/TsitsiklisContract.v` | 11973 | reproved [62] |
| QLearn/Tsitsiklis (`Tsitsiklis3_beta_pos`, `Tsitsiklis3_beta_pos_Jaakkola_alpha_beta`, lines 6255-7463 read) | `theories/MDP/TsitsiklisTheorem3.v` | 11973 | reproved [63] |
| QLearn/Tsitsiklis (the bound `BB` and its bound by `D0'` inside `Tsitsiklis3_beta_pos`, lines 6440-6545 read) | `theories/MDP/TsitsiklisMomentBound.v` | 11973 | reproved [64] |
| QLearn/Tsitsiklis [65] | `theories/MDP/TsitsiklisTheorem3Any.v` | 11973 | reproved [66] |
| QLearn/Tsitsiklis [67] | `theories/MDP/TsitsiklisCombined.v` | 11973 | reproved [68] |
| QLearn/Tsitsiklis [69] | `theories/MDP/TsitsiklisEventually.v` | 11973 | reproved [70] |
| QLearn/jaakkola_vector [71] | `theories/MDP/JaakkolaClip.v` | 7583 | reproved [72] |
| QLearn/jaakkola_vector [73] | `theories/MDP/JaakkolaLemma2.v` | 7583 | reproved [74] |
| QLearn/jaakkola_vector [75] | `theories/MDP/JaakkolaCompare.v` | 7583 | reproved [76] |
| QLearn/jaakkola_vector [77] | `theories/MDP/JaakkolaTailProb.v` | 7583 | reproved [78] |
| QLearn/jaakkola_vector (`lemma3_almost`, lines 1832-2235 read) | `theories/MDP/JaakkolaLemma3.v` | 7583 | reproved [79] |
| QLearn/jaakkola_vector (`lemma3_full_almost`, lines 2364-2465 read; the counterexamples of lines 2519-2839 off the path) | `theories/MDP/JaakkolaLemma3Full.v` | 7583 | reproved (the update a definition with its homogeneity one lemma; the clipped run's measurability by `measurable_clip`; against the paper's lemma 3 (p. 15 of the authors' copy): `βₜ ≤ αₜ ≤ 1` at every point in place of `E{βₙ \| Pₙ} ≤ E{αₙ \| Pₙ}`) |
| QLearn/jaakkola_vector [80] | `theories/MDP/JaakkolaSplit.v` | 7583 | reproved [81] |
| QLearn/jaakkola_vector [82] | `theories/MDP/JaakkolaAbsorb.v` | 7583 | reproved [83] |
| QLearn/jaakkola_vector [84] | `theories/MDP/JaakkolaBounded.v` | 7583 | reproved [85] |
| QLearn/jaakkola_vector [86] | `theories/MDP/JaakkolaUnbounded.v` | 7583 | reproved [87] |
| QLearn/jaakkola_vector [88] | `theories/MDP/JaakkolaEventually.v` | 7583 | reproved [89] |
| QLearn/jaakkola_vector [90] | `theories/MDP/JaakkolaWeighted.v` | 7583 | reproved [91] |
| QLearn/jaakkola_vector (`Jaakkola_alpha_unbounded_N`, `Jaakkola_alpha_unbounded_uniformly_N`, lines 5807-5921 read) | `theories/MDP/JaakkolaWeightedAlpha.v` | 7583 | reproved [92] |
| QLearn/Tsitsiklis (`qlearn_Q`, `qlearn_Q_rv`, `qlearn_Qmin`, `rv_qmin1`, lines 9207-9300 and 9440-10010 read) | `theories/MDP/QLearnIterates.v` | 11973 | reproved [93] |
| QLearn/jaakkola_vector (`qlearn_jaakkola`, the conditional expectation of the sampled target, lines 6861-7094 read) | `theories/MDP/QLearnNoise.v` | 7583 | reproved [94] |
| QLearn/jaakkola_vector [95] | `theories/MDP/QLearnConverge.v` | 7583 | reproved [96] |
| QLearn/jaakkola_vector (`qlearn_jaakkola`, the variance bound of the noise, lines 6606-7582 read) | `theories/MDP/QLearnMoment.v` | 7583 | reproved [97] |
| QLearn/jaakkola_vector (`qlearn_jaakkola`, lines 6606-7582 read) | `theories/MDP/QLearnOptimal.v` | 7583 | reproved [98] |

Notes:

1. (`Pmf`, `Pmf_ext`, `Pmf_pure`, `dist_bind_outcomes`, `dist_bind_outcomes_cat`, `list_fst_sum_const_mult`, `dist_bind_sum1`, `Pmf_bind`, `Pmf_ret_of_bind`, `Pmf_bind_of_ret`, `Pmf_bind_of_bind`, lines 1-300 read)
2. (weights reals with one `for_all` non-negativity proof rather than `nonnegreal`s; bind on raw outcome lists, so the monad laws are list equations; equality from the outcome list by `path_ishprop`, no proof irrelevance axiom; no ExtLib `Monad` instance)
3. (`dist_bind_outcomes_alt`, `dist_bind_outcomes_alt_comm`, `Pmf_bind_comm`, `Pmf_map`, `Pmf_map_id`, `Pmf_map_ret`, `Pmf_map_bind`, `Pmf_map_comp`, `Pmf_prod`, lines 300-450 read)
4. (double sums as `flat_map` over Quince's inductive `Permutation`, swapped by induction on the outer list; the outcome list of a map computed; the swapped product a permutation of the reversed product, which upstream does not state)
5. (`expt_value`, `expt_value_const_mul`, `expt_value_add`, `expt_value_sub`, `expt_value_minus`, `expt_value_le`, `expt_value_Rabs_Rle`, `expt_value_Rle`, `expt_value_bdd`, `expt_value_lbdd`, `expt_value_const`, `expt_value_pure`, `expt_value_bind`, `expt_value_bind_ret`, `expt_value_expt_value_pure`, `expt_value_prod_pmf`, lines 451-835 read)
6. (over outcome lists by induction; Fubini for the product in both orders from the permutation of `MDP/PmfFunctor`, which upstream does not state; no `ExcludedMiddle`)
7. (`expt_value_sum_f_R0`, `expt_value_sum_comm`, `expt_val_bdd_aux`, `expt_value_Series`, `expt_value_ex_series`, lines 528-670 and 795-814 read)
8. (restated: limits as `Un_cv` and sums as `infinite_sum` with the value named, rather than Coquelicot's `is_lim_seq` and `Series`; the limit for any pointwise limit, not only zero)
9. (`variance`, `variance_eq`, `variance_le_expt_value_sqr`, `total_variance`, `list_sum_sqr_pos`, `total_variance_eq_sum`, `total_variance_le_expt_sqr`, lines 835-909 read)
10. (restated: the total variance over one list of pairs rather than two zipped lists; the variance under return, a shift and a scaling added, original)
11. (restated: a finite probability space on the positions of the outcome list rather than a mass function on a countable type with decidable equality, so duplicates are not merged and no infinite sum is formed)
12. (`ps_pmf`, `pmf_SimpleExpectation_value`, `pmf_value_SimpleExpectation`, `pmf_value_Expectation`, `pmf_value_FiniteExpectation`, lines 348-664 read)
13. (restated: on the discrete σ-algebra of any type, the image of `Probability/FiniteLebesgue`'s `fin_prob` under the outcome map; the integral by `Measure/ChangeOfVariables` and `expectation_finite` rather than simple functions on a restricted range; the Dirac measure under return added; under `Univalence` and `ExcludedMiddle`)
14. (`MDP`, `dec_rule`, `bind_stoch_iter`, `bind_stoch_iter_1`, `step_expt_reward`, `expt_reward`, `expt_reward0_eq_reward`, `expt_reward_succ`, `expt_reward_le_max_Rabs`, `sum_mult_geom`, `ex_series_ltv`, `ltv`, `Pmf_bind_comm_stoch_bind`, `ltv_corec`, lines 1-220 and 1087-1209 read)
15. (no MDP record: states, actions, transition and reward as section variables, only the value needing finite states; the n-step distribution recursing on the first step; the value the sum named by `sum_cv_compare`)
16. (`bellman_op`, `is_contraction_bellman_op`, `ltv_bellman_eq_ltv`, `ltv_bellman_op_fixpt`, `bellman_op_monotone_le`, `bellman_op_monotone_ge`, lines 1211-1325 read)
17. (section 12's `IsContraction` with the constant `γ`, so no case `γ = 0`; the fixed point `Topology/Contraction`'s `banach_fixed_point` in `Topology/SupMetric`'s metric; the convergence of the iterates stated)
18. (`bellman_max_op`, `bellman_max_op_monotone_le`, `bellman_max_op_monotone_ge`, `bellman_op_bellman_max_le`, `is_contraction_bellman_max_op`, lines 1326-1452 read)
19. (the maximum over actions `Analysis/FiniteArgmax`'s `amax` on a merely inhabited finite type; the contraction from `amax_dist`; the optimal value the Banach fixed point; value iteration stated)
20. (`monotone_le_preserv`, `monotone_ge_preserv`, `contraction_coinduction_Rfct_le`, `contraction_coinduction_Rfct_ge`, `ltv_Rfct_le_fixpt`, `greedy`, `greedy_argmax_is_max`, `exists_fixpt_policy`, lines 992-1084 and 1453-1516 read)
21. (coinduction by `banach_iter_lim` and an ε-argument at each point; greedy rules a predicate `IsGreedy`, one merely existing by the kernel's finite choice, so an optimal rule merely exists)
22. (`policy_improvement_1`, `policy_improvement_2`, `improved`, `improved_is_better_aux`, `improved_is_better`, `improved_tot`, `improved_tot_better`, `improved_has_better_value`, lines 1641-1737 read)
23. (the improved rule any rule greedy for the value, merely existing, rather than an argmax over a chosen list; a rule greedy for its own value optimal, original)
24. (`act_expt_reward`, `Qvalue`, `Qvalue_expt_value`, `ltv_Qvalue`, `bellmanQbar`, `bellmanQbar_expt_value`, `is_contraction_bellmanQbar`, `bellmanQbar_bellman_max_op_fixpt`, `bellmanQbar_bellman_max_op_fixpt'`, `max_ltv_eq_fixpt'`, `greedy'`, `greedy_Qbar`, `exists_fixpt_policy'`, lines 1-288 read)
25. (Q-values `BellmanOptimal`'s `act_value` against the rule's value; the maximum over actions `amax`, so the contraction from `amax_dist` with no case `γ = 0`; the optimal Q-function the Banach fixed point, its maximum the optimal value, a rule maximal for it optimal; the rule's Bellman equation on Q-values, the bound by the optimal Q-function and Q-value iteration added, original)
26. (`kliesli_iter_left`, `kliesli_iter_left_vector`, `ff_left`, `kliesli_iter_left_cons0`, `expt_reward_gen`, `ltv_fin`, `ltv_fin_cons_term1`, `expt_reward_cons4`, `ltv_fin_cons`, `ltv_fin_pure`, lines 194-290 read)
27. (the value of a list of rules defined by its recursion, upstream's sum a theorem over the prefixes of a sequence of rules; the stationary case the partial sums of `Mdp`'s long-term value, converging to it, added, original)
28. (`all_lists_upto`, `all_lists_upto_total`, `all_lists_upto_prod`, `Rmax_list_prod_equivlist_split`, `Rmax_list_dec_rule_split`, `max_ltv_fin`, `max_ltv_corec`, lines 21-192 and 292-406 read)
29. (lists of `n` rules the iterated product `rules n`, finite by HoTT's `finite_prod` and `finite_forall`; the maximum `amax`; backward induction's `opt_fin` bounds every list and is attained, merely, so it is the maximum and the maximum satisfies upstream's recursion; on the cuts under `ExcludedMiddle`)
30. (`ConditionalExpectation_rv`, `FiniteConditionalExpectation_rv`, `Dvoretzky_rel`, `Dvoretzky_8_F_le_1`, lines 1-195 and 701-736 read)
31. (any sub-σ-algebra over which `Tₙ (Xₙ)` is measurable, not only the one generated by `Xₙ`; the conditional expectation the `L²` projection of `Measure/CondExpL2`, so the cross term vanishes by the projection's defining property, not by pulling a factor out of an `L¹` conditional expectation; square integrability as the hypotheses; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`; against Dvoretzky's section 8, (8.1)-(8.3), p. 52: `Fₙ ≤ 1` added, a map of `Xₙ` alone, the conclusion (2.8) only, not the almost-sure (2.9) and not the theorem under (2.4))
32. (the sign of `Tₙ` replaced by the clamp of `Tₙ / αₙ` from `Analysis/SignClamp`; the null set off which the noise is small and the signed noise summable stated once, `noise_pathwise`; the noise orthogonal to the past through the `L²` projection of `Measure/CondExpL2`; the signed noise's series by `Probability/SquareMartingale` rather than Kolmogorov's inequality; of Dvoretzky's Theorem, Third Berkeley Symposium, 1956, p. 40, the conclusion (2.9) at `θ = 0`, not (2.8), without `E X₁² < ∞`, and (2.7) given a filtration)
33. (`Dvoretzky_DS_extended_almost` to `Dvoretzky_DS_extended_theta`, `no_best_diverge_fun`, `no_best_diverge_stochastic`, `Dvoretzky_DS_scale_prop_stochastic`, lines 1905-2295 and 2362-2533 read)
34. (one null set from `noise_pathwise` for every form; the random bounds' hypotheses intersected by `ae_countable`; the scaled factor explicit along each path, so no choice over the sample space; no measurability asked of the random bounds)
35. (`DS_X`, `DS_X1`, `DS_Xn_v`, `DS_Xnd_v`, `DS_Xdn_v_rv`, `DS_Tdn_adapted`, `Dvoretzky_DS_extended_simpl` to `Dvoretzky_DS_extended_simple_vec_theta`, lines 2529-3291 read)
36. (the process built from its recursion, its adaptedness derived from `X₀` over `F₀` and the noise over `Fₙ₊₁`; the history a sequence frozen after `n` under the σ-algebra of `Measure/SequenceSigma` in place of a vector in `Rⁿ⁺¹`; every form θ-centred; the scaled forms are `dvoretzky_scaled_ae` of `MDP/DvoretzkyExtended`; of Dvoretzky's Theorem, Third Berkeley Symposium, 1956, p. 40, the conclusion (2.9), not (2.8); the random maps of `Xₙ` his Generalization 5, p. 49; the bound on `Tₙ` along the process only)
37. (through `dvoretzky_scaled_ae` with `γₙ = αₙ`; `wₙ` square integrable as a hypothesis and the bound on its conditional second moment as a conditional expectation of `Measure/CondExpPos` below `c`; the noise's conditional expectation zero through the clamped factor and `Measure/CondExpTower`; the unused hypothesis `Σ βₙ = ∞` dropped)
38. (`Dvoretzky_converge_W_alpha_beta_uniform`, `Lim_seq_sum_nneg_bounded_ex_series`, `Dvoretzky_converge_W_alpha_beta`, lines 3750-4167 read)
39. (bounds on the partial sums of `Σ βₙ²`, the uniform one on the tails from one `N`; the almost-sure bound derived from the uniform one; the unused hypotheses `Σ βₙ = ∞` and `Σ βₙ² < ∞` dropped)
40. (the adaptedness of the process built from `W₀` by induction; the noise `wₙ βₙ` as in `MDP/DvoretzkyAlphaBeta`; the averaging form `βₙ = αₙ` for bounded conditional second moments; the unused hypothesis `Σ βₙ = ∞` dropped; the case of Tsitsiklis's lemma 1 (Machine Learning 16, 1994, p. 190) with a deterministic constant `c`, the lemma's adapted bound being `MDP/TsitsiklisTruncation`)
41. (the truncated noise drives its own process, equal to `W` where the truncation never acts; the conditional second moment below `Bₙ` as a conditional expectation of `wₙ²` below `Bₙ`; in the form with one bound `b`, `Bₙ` the real part of that conditional expectation; `lemma1_alpha_beta_alt_uniform` and `lemma1_alpha_alpha` instances not stated; the almost-sure bound on `B` merely existing; against the paper's lemma 1 (Machine Learning 16, 1994, p. 190): a separate step `βₙ` on the noise, `wₙ` square integrable)
42. (the shifted filtration an instance; the bound on `Σ βₙ²` on partial sums; the conditional second moment below `Bₙ` with `sup Bₙ` finite almost surely, as in `MDP/TsitsiklisTruncation`; the unused hypothesis `Σ βₙ = ∞` dropped; `N` the sum of the two indices)
43. (`lemma2_part1`, `lemma2_part2`, `lemma2`, `lemma2_alpha_pos`, `lemma2_almost`, `lemma2_almost_alpha_pos` and their `_beta` forms, lines 1110-1491 read)
44. (one statement for the step sizes `α` and `β`, the bounds on `β` being unused; the split at every `t` rather than at successors; the index `T` merely existing at each point rather than a function of the point chosen by `exists_almost`; over any measure; against the paper's lemma 2 (p. 192): the run from 0 tending to 0, which its proof takes from lemma 1, a hypothesis)
45. (`lemma8_part1`, `lemma8_part2`, `lemma8_abs`, `lemma8_abs_part2`, `lemma8_abs_combined`, `Y_prod`, `Y_lim`, `Y_alpha_beta_le`, `Y_lim_beta`, `Y_limsup_beta_const`, their `_beta` and `_almost` forms, lines 1492-2603 read)
46. (the paper's lemma 8 and the bound after it, in the proof of theorem 3 (Machine Learning 16, 1994, p. 196), upstream's `lemma8`, not lemma 3; one statement for `α` and `β`; `|x₀| ≤ D` the only bound on `x` used; the comparison sequence below its closed form directly, not through a second recursion; eventual bounds in place of `LimSup_seq`, the index merely existing at each point; over any measure)
47. (any finite index set in place of vectors; the bound of a finite family, `Combinatorics/Counting`'s `finite_nat_bound` since S4-12, in place of `list_max`; one statement for `α` and `β`; the rising step by the order of the reals, which on the cuts takes `ExcludedMiddle`)
48. (`lemma3`, `lemma3_Jaakkola_beta`, `lemma3_almost`, `lemma3_almost_Jaakkola_beta`, lines 2825-3238 read)
49. (any index set; one statement for `α` and `β`; the drift any sequence below `Gₜ`; the running maximum through the one property used; the late start found rather than assumed, so `G` eventually constant and `M` not divergent)
50. (`G` rises to `M` itself rather than to the least power `G₀ (1 + ε)ᵏ` above it, so it is adapted as a maximum with an indicator; the running maximum by recursion rather than over a list)
51. (the constants `γ`, `G0`, `ε` and the bound on `(A + B M²)/G²` inside `Tsitsiklis1`, lines 3239-3330 and 3700-3740 read)
52. (`ε = (1 - β)/2` with `γ (1 + ε) ≤ 1` rather than `ε = 1/γ - 1`; `G₀ = (D + 1)/ε + 1`; the bound `A + B (1 + ε)²`)
53. (the scaled noise `ww`, its conditional expectation and conditional second moment inside `Tsitsiklis1`, lines 3560-3740 read)
54. (any bounded factor measurable over `G` in place of `1/Gₜ`; the conditional expectation zero by the factor law of the `L²` projection; the conditional second moment through the integral form of the factor law)
55. (`Rvector_max_abs`, line 60 read, as used by QLearn/Tsitsiklis)
56. (coordinates `Fin n`, the maximum norm by recursion on `n`)
57. (the scaled noise `ww`, the runs `WW` and their almost-sure convergence by `lemma1_alpha_alpha`, `lemma1_alpha_beta` and `lemma1_alpha_beta_uniform` inside `Tsitsiklis1`, `Tsitsiklis1_Jaakkola_beta` and `Tsitsiklis1_Jaakkola_beta_uniform`, lines 3560-4000, 4880-5010 and 5894-6030 read)
58. (coordinates `Fin n` in place of vectors; one run for the step sizes `α` and `β`; the scale any adapted map at least 1 and the moment bound any `b` with `b/Gₜ² ≤ K`)
59. (the drift any adapted sequence below `β ‖xₜ‖ + D` rather than a measurable map of `xₜ`; the iterates' adaptedness derived; the moment bound by the square of the running maximum; through lemma 3's running maximum not diverging, a nondecreasing sequence that does not diverge bounded by `ExcludedMiddle`; the bound merely existing at each point rather than a random variable chosen over the sample space; against the paper's Theorem 1 (p. 189): no outdated components, unit weights, the noise square integrable)
60. (the hypotheses on `α`, `β` and the drift almost sure, met together off one null set where lemma 3 applies pointwise; upstream's divergence of `Σ βₜ` and convergence of `Σ αₜ²` dropped, as lemma 1 does not use them; the tails of `Σ βₜ²` bounded from one `N` on; the bound merely existing at each point; against the paper's Theorem 1 (p. 189): no outdated components, unit weights)
61. (the induction on the bounds `D k` inside `Tsitsiklis3_beta_pos` and `Tsitsiklis3_beta_pos_Jaakkola_alpha_beta`, lines 6255-7463 read)
62. (one realization, deterministic, in place of random times; the times merely existing, combined over the coordinates by finite choice; the margin `ε = (1 - ρ)/(4ρ)`, so the factor is `(1 + ρ)/2`)
63. (one statement for `α` and `β` with fixed point 0, the form with `α` and a fixed point `x*` an instance by translation; the drift any sequence below `ρ ‖xₜ‖` almost surely; the moment bound any adapted bound bounded almost surely, through lemma 1 with random bounds; the noise runs unscaled; against the paper's Theorem 3 (p. 189): no outdated components, unit weights, `ρ > 0`, the iterates bounded as a hypothesis, the noise square integrable)
64. (the square of the running maximum of the norms; `0 ≤ A, B` in place of `|A|, |B|`; the bound on the iterates merely existing)
65. (`Tsitsiklis3_beta_0`, `Tsitsiklis3_beta_0_Jaakkola_alpha_beta`, `Tsitsiklis3_max_abs`, `Tsitsiklis3_max_abs_Jaakkola_alpha_beta`, `Tsitsiklis3`, `Tsitsiklis3_Jaakkola_alpha_beta`, lines 7464-8262 read)
66. (`ρ = 0` and any `ρ < 1` by enlarging the factor to `(1 + ρ)/2`, not by lemma 1 applied to the iterates; coordinatewise and maximum-norm convergence over `Fin n` agree, the common index by finite choice; hypotheses those of `MDP/TsitsiklisTheorem3`; against the paper's Theorem 3 (p. 189): no outdated components, unit weights, the iterates bounded as a hypothesis the paper derives from its Theorem 1)
67. (`Tsitsiklis_1_3_max_abs`, `Tsitsiklis_1_3_max_abs_Jaakkola_alpha_beta`, `Tsitsiklis_1_3`, `Tsitsiklis_1_3_Jaakkola_alpha_beta`, `Tsitsiklis_1_3_orig`, lines 8263-8535, 8765-8827 and 9150-9205 read)
68. (theorem 1 bounds the iterates, the moment bound `A + B Mₜ²` then adapted and bounded, theorem 3 for any factor; the form with `α` and `x*` through the drift below `ρ ‖xₜ‖ + (1 + ρ) ‖x*‖`; the drift any sequence measurable over the next step, so `_orig` is an instance; `0 ≤ A, B`; against the paper's Theorem 3 (p. 189): no outdated components, unit weights, the noise square integrable)
69. (`Tsitsiklis_1_3_eventually`, `Tsitsiklis_1_3_Jaakkola_alpha_beta_eventually_almost`, lines 8536-8764 and 8828-9149 read)
70. (the process started at a given `N` over the shifted filtration of `MDP/TsitsiklisShift`; the moment bound `A + B ‖xₜ‖²` below that of the running maximum; `β ≤ 1` from `β ≤ α`; `0 ≤ A, B`; against the paper's Theorem 3 (p. 189): no outdated components, unit weights, the moments below `A + B ‖xₜ‖²`, stronger than Assumption 2(e), the noise square integrable)
71. (`pos_to_nneg`, `Rvector_clip`, `Rvector_clip_le`, `vecrvclip`, `vecrvclip_alt`, `Rvector_clip_scale`, `vecrvclip_not_0`, `vecrvclip_choice`, `vecrvclip_rv`, lines 1-166 and 2236-2363 read)
72. (the clip a scale by `/ max(‖v‖/C, 1)` in place of a case on `‖v‖ > C`, the two cases lemmas, so measurability follows from continuity rather than a measurable choice; coordinates `Fin n`; the norm of a multiple added)
73. (`lemma2_0`, `lemma2_n00`, `lemma2_n000`, `lemma2_n0`, `lemma2`, lines 31-67, 167-282, 399-425, 453-563 and 672-696 read; the `_w` copies and `lemma2_almostG` off the path)
74. (the factors relating the two runs a definition by recursion; positive at every vector, so no hypothesis that no iterate is 0 and no case on it; the pointwise form on the cuts under `ExcludedMiddle`; homogeneity of `G` assumed at every vector)
75. (`lemma3_helper_vector_forall`, `vecrvclip_le`, `lemma3_vector_forall_eventually_almost`, the comparison inside `lemma3_vector_forall_eventually_alt_almost`, lines 773-810 and 1176-1432 read)
76. (pointwise for one outcome, the probability moved to `MDP/JaakkolaTailProb`; the bounding recursion's limit from `Analysis/AveragingLimit`; the eventual bound a tail from some `K` on)
77. (`lemma3_helper_vector_forall_almost_eventually_le`, `rvmaxabs_vecrvclip`, `lemma3_vector_forall_eventually_cond_prob_almost`, `_prob_inter_almost`, `_prob_almost`, `_prob_iter_almost`, `_prob_iter_alt_almost`, lines 811-846 and 1433-1788 read), QLearn/vecslln (`conv_as_prob_1_forall`, `conv_as_prob_1_eps_forall`, lines 58-109 and 304-322 read)
78. (continuity from below on the event in place of the source's probability space restricted to it; the product over `j < k`, so `k = 0` is the sure event; only the start bounded by the clip radius as a hypothesis)
79. (one measurable event of probability at least `1 - δ` per `δ = 1/(m + 1)` and their union, in place of the limit of the products as `ε` tends to 0 and a measurable event of convergence; the products bounded uniformly by `prod_pow_near_one`; `ε` a minimum of three bounds; against the paper's lemma 3 (Neural Computation 6(6), 1994, p. 15 of the authors' copy): `βₜ ≤ αₜ ≤ 1` at every point in place of `E{βₙ | Pₙ} ≤ E{αₙ | Pₙ}`)
80. (the runs `δ` and `w` inside `Jaakkola_alpha_beta_bounded` and their sum, lines 2994-3045 read, and the step bound inside it, lines 3356-3411)
81. (the drift and the noise any sequences, upstream's conditional expectation and its residual instances; pointwise)
82. (the margin `C`, the bound `‖|δ| + ε‖ ≤ (C + 1)/C ‖δ‖` and the case analysis inside `Jaakkola_alpha_beta_bounded`, lines 3306-3355 and 3681-3944 read)
83. (one invariant, below `C e` or dominated by lemma 3's recursion, by the decidable order of the reals; the noise small from some point on for each `e` in place of probability at least `1 - e`)
84. (`Jaakkola_alpha_beta_bounded`, lines 2936-3010, 3046-3305, 3412-3680 and 3945-4137 read; `almost_is_lim_nth_maxabs` and `condexp_condexp_diff_0`, lines 2862-2935, off the path)
85. (the drift and the noise given apart; the noise run's limit and lemma 3's limits from every start as countably many almost-sure events, the drift run's limit pointwise, in place of events of probability at least `1 - ε`; `Σ βₜ²` bounded as a second form beside the uniform tails; against the paper's Theorem 1 (Neural Computation 6(6), 1994, pp. 6 and 15 of the authors' copy): `βₜ ≤ αₜ ≤ 1` at every point, `Σ βₜ²` below a constant, the maximum norm, the noise square integrable)
86. (`jaakkola_tsitsiklis_coefs1`, `Jaakkola_alpha_beta_unbounded`, lines 4593-4602 and 4650-4884 read; `jaakkola_tsitsiklis_coefs2` and its variants, lines 4603-4649, not needed; lines 4138-4592 off the path)
87. (the moment bound `A (1 + y)² ≤ 2A + 2A M²`; the iterates bounded by Tsitsiklis's theorem 1 with step sizes `α` and `β`; `Σ βₜ²` bounded as a second form; against the paper's Theorem 1: as `MDP/JaakkolaBounded` less the bound on the iterates)
88. (`Jaakkola_alpha_beta_unbounded_eventually_almost`, `_uniformly`, lines 4885-5325 read), QLearn/uniform_converge (`uniform_converge_sum_sq`)
89. (the process from a given `N` over the shifted filtration; the tails of `Σ βₜ²` at most `ε` in place of their limits; one index for every coordinate by the sum of their indices; the uniform limits any functions; against the paper's Theorem 1: `βₜ ≤ αₜ` at every point, `αₜ ≤ 1` and the tails of `Σ βₜ²` bounded from a given `N` or the sums converging uniformly, the maximum norm, the noise square integrable)
90. (`Jaakkola_alpha_beta_unbounded_uniformly_W`, `Jaakkola_alpha_beta_unbounded_uniformly_W_final`, lines 5326-5806 and 5922-5996 read)
91. (the process rescaled coordinatewise by the weights, so the plain maximum-norm theorem of `MDP/JaakkolaEventually` applies with variance constant `A (max_j W_j)²`; the contraction for each coordinate of the drift; one statement for every dimension; against the paper's Theorem 1: as `MDP/JaakkolaEventually`, in a weighted norm)
92. (weighted, where upstream's `α = β` forms use the plain maximum norm; a specialisation of `MDP/JaakkolaWeighted` with `β := α`; against the paper's Theorem 1: `αₜ ≤ 1` and the tails of `Σ αₜ²` bounded from a given `N`, or the sums converging uniformly, the noise square integrable)
93. (rewards maximised in place of costs minimised; the reward a function of the sampled next state, so no cost process; the samples measurable through their level sets; the bound `|Qₖ| ≤ B` for `R + γB ≤ B` added)
94. (the next state finitely valued, so the target a sum of indicators with past-measurable bounded factors in place of the freezing lemma on a product space; each event `{s' = x}` independent of the past with probability `t(s, a)(x)`, in place of independent identically distributed next states and costs; the reward a function of the next state, so no cost process)
95. (`qlearn_jaakkola`, lines 6606-7582, and `Jaakkola_alpha_uniformly_fintype`, lines 6320-6556 read)
96. (the bounded form of the theorem of Jaakkola, Jordan and Singh, the iterates being bounded; the state-action pairs equivalent to `Fin n`, given, in place of an isomorphism with vectors; the drift factor `(1 + γ)/2`, so `γ = 0` included; `Σ αₜ²` bounded, its tails bounded, or converging uniformly as upstream)
97. (the conditional second moment of the noise computed exactly, the mean square deviation of the target from the Bellman operator under `t(s, a)`, by the sum over next states of `MDP/QLearnNoise`, in place of a bound through the conditional variance of the cost and the target)
98. (the limit the optimal Q-function of `MDP/QValues` in place of a fixed point taken as a hypothesis; the state-action pairs merely equivalent to `Fin n`, so the conclusion merely)
