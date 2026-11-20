# FormalML

- Upstream: <https://github.com/IBM/FormalML>
- License: Apache-2.0, stated in the README and `LICENSE.txt`, read
  2026-10-18; the text is kept verbatim in
  `docs/sources/licenses/FormalML.md`. FormalML ships no `NOTICE` file.
  Derived files stay under Apache-2.0, each header naming the notice and
  carrying a `Changes:` line (licensing.md).
- Excluded: the files under `rocq/CertRL/LM/` (`hilbert`,
  `linear_map`, `continuous_linear_map`, `fixed_point`, `lax_milgram`
  and their helpers) carry the Elfic library's LGPL-3 headers (Boldo,
  Clément, Faissole, Martin, Mayero). LGPL-3 is not on the allow-list,
  so they are not ported; the concept-map rows that named them are
  original, from textbook statement lists.
- Commit the first port read from: `8ee433dc802fca35f6bceb6dacb69d3c1315e886`
  (2026-09-29).

| FormalML module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| ProbTheory/RealVectorHilbert (`Rvector_PreHilbert`, `Rvector_lim_complete`, `Rvector_Hilbert`, lines 1-1086 read) | `theories/Topology/Hilbert.v` | 1724 | reproved [1] |
| utils/RealAdd (section `power`, lines 1650-2010 read) | `theories/Analysis/RealPower.v` | 7114 | reproved [2] |
| utils/RealAdd (`derivable_pt_lim_power'`, lines 1978-2010 read) | `theories/Analysis/PowerContinuity.v` | 7114 | reproved (continuity from the ε-δ form through `exp` and `ln`, not derivatives; zero included; for a positive exponent only, where upstream's derivative at `0 < x` holds for every exponent; the derivative not proved) |
| utils/RealAdd (`power_convex`, `power_ineq_convex`, `youngs_ineq`, section `power_minkowski`, lines 2078-2700 read) | `theories/Analysis/Young.v` | 7114 | reproved [3] |
| ProbTheory/RandomVariableLpR (`IsLp` and its closure instances, `IsL1_Finite`, lines 1-470 read) | `theories/Measure/LpIntegrable.v` | 4680 | reproved [4] |
| ProbTheory/RandomVariableLpR (`Minkowski_rv` to `Minkowski`, lines 1060-1190 read) | `theories/Measure/Minkowski.v` | 4680 | reproved (the bound at `a`, `b` strictly above the norms, so upstream's three zero-norm cases become one limit) |
| ProbTheory/RandomVariableLpR (`IsLp_down_le`, `IsLp_Finite`, lines 244-435 read) | `theories/Probability/LpRandom.v` | 4680 | reproved (the bound `1 + power (Rabs f) p`; the smaller exponent positive, where `IsLp_down_le` allows `0`; the monotonicity of the norms in the exponent, by Hölder, is original) |
| ProbTheory/RandomVariableLpR [5] | `theories/Measure/LpSpace.v` | 4680 | reproved [6] |
| ProbTheory/RandomVariableLinf [7] | `theories/Measure/EssentialSup.v` | 2634 | reproved [8] |
| ProbTheory/RandomVariableLinf [9] | `theories/Measure/LinfIntegrable.v` | 2634 | reproved (bounds carried by `ae`; the scaling law by dividing by `Rabs c`; of the constants only `0`, where `IsLinfty_const` takes any) |
| ProbTheory/RandomVariableLinf (`LiRRV`, `LiRRV_eq`, `LiRRVq` and its operations and norm laws, lines 1000-1400 read; `LiRRVq` at lines 1424-1650 read in the audit of 2026-11-07) | `theories/Measure/LinfSpace.v` | 2634 | reproved (the kernel's `Colimits.Quotient`; the metric an `IsMetric` of section 12) |
| ProbTheory/RandomVariableLpR (the finite sums inside `islp_Rbar_lim_telescope_abs`, lines 1860-1930 read) | `theories/Measure/LpSums.v` | 4680 | reproved [10] |
| ProbTheory/RandomVariableLpR [11] | `theories/Measure/LpTelescope.v` | 4680 | reproved [12] |
| ProbTheory/RandomVariableLpR [13] | `theories/Measure/LpComplete.v` | 4680 | reproved [14] |
| ProbTheory/RandomVariableLinf (`uniformly_convergent_cauchy_almostR2`, `Linf_sequential_complete`, lines 1790-2110 read) | `theories/Measure/LinfComplete.v` | 2634 | reproved [15] |
| ProbTheory/RandomVariableLpR [16] | `theories/Measure/LpSpaceComplete.v` | 4680 and 2634 | reproved [17] |
| ProbTheory/RandomVariableLpR (`LpRRVq_AbelianGroup`, `LpRRVq_ModuleSpace`, lines 860-950 read) | `theories/Measure/LpModule.v` | 4680 | reproved [18] |
| ProbTheory/RandomVariableL2 [19] | `theories/Measure/L2Inner.v` | 890 | reproved [20] |
| ProbTheory/RandomVariableL2 [21] | `theories/Measure/L2Hilbert.v` | 890 | reproved [22] |
| ProbTheory/OrthoProject (`prob_space_sa_sub`, `prob_space_sa_sub_LpRRV_lift`, lines 1-250 read) | `theories/Measure/SubSigma.v` | 669 | reproved [23] |
| ProbTheory/OrthoProject [24] | `theories/Measure/L2Sub.v` | 669 | reproved [25] |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2q`, `conditional_expectation_L2`, lines 4200-4300 read) | `theories/Measure/CondExpL2.v` | 9121 | reproved [26] |
| ProbTheory/ConditionalExpectation [27] | `theories/Measure/CondExpOrder.v` | 9121 | reproved [28] |
| ProbTheory/ConditionalExpectation [29] | `theories/Measure/CondExpTower.v` | 9121 | reproved [30] |
| ProbTheory/ConditionalExpectation [31] | `theories/Measure/CondExpSets.v` | 9121 | reproved [32] |
| ProbTheory/ConditionalExpectation [33] | `theories/Measure/IntegrableSets.v` | 9121 | reproved [34] |
| ProbTheory/ConditionalExpectation (`IsLp_min_const_nat`, lines 4607-4626 read) | `theories/Measure/IntegrableTruncation.v` | 9121 | reproved [35] |
| ProbTheory/ConditionalExpectation [36] | `theories/Measure/CondExpL1Exists.v` | 9121 | reproved [37] |
| ProbTheory/ConditionalExpectation [38] | `theories/Measure/CondExpL1.v` | 9121 | reproved [39] |
| ProbTheory/ConditionalExpectation [40] | `theories/Measure/CondExpL1Laws.v` | 9121 | reproved [41] |
| ProbTheory/ConditionalExpectation [42] | `theories/Measure/ExtendedSets.v` | 9121 | reproved [43] |
| ProbTheory/ConditionalExpectation [44] | `theories/Measure/CondExpPosExists.v` | 9121 | reproved [45] |
| ProbTheory/ConditionalExpectation [46] | `theories/Measure/CondExpPos.v` | 9121 | reproved [47] |
| ProbTheory/ConditionalExpectation (`NonNegCondexp_factor_out`, lines 6032-6075 read) | `theories/Measure/CondExpPosFactor.v` | 9121 | reproved [48] |
| ProbTheory/VectorConditionalExpectation [49] | `theories/Measure/CondExpVector.v` | 739 | reproved [50] |
| ProbTheory/VectorConditionalExpectation [51] | `theories/Measure/CondExpVectorLaws.v` | 739 | reproved [52] |
| ProbTheory/Martingale [53] | `theories/Probability/Filtration.v` | 2185 | reproved (stopping times with values in `nat`, not `option nat`, defined by `{τ ≤ n}` (upstream's `is_stopping_time_alt`), with only the direction from `{τ ≤ n}` to `{τ = n}` of `is_stopping_time_as_alt`; the filtration a class over families of subsets) |
| ProbTheory/Martingale [54] | `theories/Probability/Martingale.v` | 2185 | reproved [55] |
| ProbTheory/Martingale [56] | `theories/Probability/StoppedProcess.v` | 3708 | reproved (transforms by the indicators of predictable sets only, starting at `Y 0` rather than `0`; the stopped process the transform by `{n < τ}`) |
| ProbTheory/MartingaleStopped [57] | `theories/Probability/OptionalStopping.v` | 1523 | reproved [58] |
| ProbTheory/MartingaleConvergence [59] | `theories/Probability/Upcrossings.v` | 3763 | reproved [60] |
| ProbTheory/MartingaleConvergence [61] | `theories/Probability/UpcrossingStates.v` | 3763 | reproved [62] |
| ProbTheory/MartingaleConvergence [63] | `theories/Probability/UpcrossingInequality.v` | 3763 | reproved [64] |
| ProbTheory/MartingaleConvergence (the pointwise step of `martingale_convergence`, lines 2748-2756 and 2850-2880 read) | `theories/Probability/Oscillation.v` | 3763 | reproved [65] |
| ProbTheory/MartingaleConvergence [66] | `theories/Probability/UpcrossingCount.v` | 3763 | reproved [67] |
| ProbTheory/MartingaleConvergence [68] | `theories/Probability/MartingaleConvergence.v` | 3763 | reproved [69] |
| ProbTheory/Dynkin (`Pi_system`, `Lambda_system`, `lambda_complement_alt`, `Pi_Lambda_sa`, lines 1-353 read) | `theories/Measure/PiLambda.v` | 697 | reproved [70] |
| ProbTheory/Dynkin [71] | `theories/Measure/Dynkin.v` | 697 | reproved [72] |
| ProbTheory/Dynkin (`pi_prob_extension_unique`, lines 544-648 read) | `theories/Measure/MeasureUnique.v` | 697 | reproved [73] |
| QLearn/infprod [74] | `theories/Analysis/InfiniteProduct.v` | 2035 | reproved [75] |
| QLearn/infprod [76] | `theories/Analysis/ProductLogSum.v` | 2035 | reproved [77] |
| QLearn/infprod [78] | `theories/Analysis/ProductDivergent.v` | 2035 | reproved [79] |
| QLearn/infprod [80] | `theories/Analysis/RecursionBound.v` | 2035 | reproved [81] |
| QLearn/infprod (section `Generalized_Harmonic_Series`, lines 1582-1911 read) | `theories/Analysis/HarmonicSeries.v` | 2035 | reproved [82] |
| QLearn/infprod (`Robbins_Monro_0` to `Robbins_Monro_2d`, `is_derive_Rsqr`, lines 1913-2035 read) | `theories/Analysis/RobbinsMonro.v` | 2035 | reproved [83] |
| QLearn/Dvoretzky [84] | `theories/Analysis/ProductBounds.v` | 4167 | reproved [85] |
| QLearn/Dvoretzky (`DS_1_helper`, `DS_1_part1`, `DS_1_part2`, lines 745-1282 read) | `theories/Analysis/DermanSacksCore.v` | 4167 | reproved [86] |
| QLearn/Dvoretzky (`DS_lemma1`, lines 1283-1521 read) | `theories/Analysis/DermanSacks.v` | 4167 | reproved [87] |
| utils/Sums (`no_worst_converge_div`, lines 2568-2600 read) | `theories/Analysis/SeriesThresholds.v` | 2603 | reproved [88] |
| QLearn/Dvoretzky (`DS_Dvor_11_12_Y_fun`, `DS_Dvor_11_12_Y`, lines 1522-1615 read) | `theories/Probability/SmallNoise.v` | 4167 | reproved [89] |
| QLearn/Dvoretzky (the bound `Haux` and the pathwise part of `Dvoretzky_DS`, lines 1835-1904 read) | `theories/Analysis/SignClamp.v` | 4167 | reproved [90] |
| utils/Sums (`no_best_diverge`, lines 2495-2531 read), QLearn/Dvoretzky (`Dvoretzky_DS_scale_prop`, lines 2296-2361 read) | `theories/Analysis/DivergentScale.v` | 4167 | reproved [91] |
| QLearn/Dvoretzky [92] | `theories/Probability/NoiseMoment.v` | 4167 | reproved [93] |
| QLearn/Tsitsiklis [94] | `theories/Probability/BelowLevel.v` | 11973 | reproved [95] |
| QLearn/uniform_converge [96] | `theories/Measure/UniformAE.v` | 424 | reproved [97] |
| QLearn/jaakkola_vector [98] | `theories/Analysis/AveragingLimit.v` | 7583 | reproved [99] |
| QLearn/jaakkola_vector [100] | `theories/Analysis/PowerProduct.v` | 7583 | reproved [101] |

Notes:

1. (over section 9's `fvec` and section 11's `dot`; the limit coordinatewise from a Cauchy sequence rather than a Cauchy filter; the Hilbert space a class over `IsInnerProduct` and `IsComplete`)
2. (over Quince's `Rpower` on the `exp` and `ln` stubs; zero at a non-positive base; monotonicity in the exponent in place of `Rle_power`; upstream's `power_inv_cancel` and `inv_power_cancel`, here `power_cancel_inv` and `power_inv_cancel`, for a positive exponent where upstream allows any non-zero one)
3. (convexity of `exp` and of `x ↦ xᵉ` from tangent lines, `1 + x ≤ exp x` and Bernoulli's inequality, not derivatives, through `Analysis/ConvexTangent`'s `convex_of_supported` since 2026-10-21; Young through the weighted mean inequality; Minkowski's helper stated with the two norms; `power_convex` for `0 ≤ x, y` where upstream's holds on all of `R`; the bound of `(a + b)ᵉ` with the constant `2ᵉ` where upstream's `power_ineq_convex` has `2^(e-1)`)
4. (over any `[0, ∞]`-valued measure and section 13's integral; `IsLp` a class over the integrability of `power (Rabs f) p`; the norm a real number; no quotient yet; closed under sums for `1 ≤ p` only, where `IsLp_plus` takes every `p ≥ 0`; of the constants only `0`, where `IsLp_const` takes any on a probability space)
5. (`LpRRV`, `LpRRV_eq`, `LpRRVq` and its operations, `LpRRVq_norm` and its laws, lines 465-1060 and 1190-1400 read)
6. (over any `[0, ∞]`-valued measure; the kernel's `Colimits.Quotient` for `quot`; the metric an `IsMetric` of section 12, not a Coquelicot uniform space; for `1 ≤ p` only, where `LpRRVq_plus` takes every `p ≥ 0`); classes equal only for almost everywhere equal representatives, added 2026-10-19 for the conditional expectation
7. (`Linfty_term`, `Linfty_norm`, `IsLinfty`, `almostR2_abs_le_Linfty_norm`, `Linfty_norm_almostR2_eq`, `Linfty_norm0`, lines 1-660 read)
8. (over any `[0, ∞]`-valued measure; the infimum over the non-negative essential bounds a real number from the completeness axiom, not `Glb_Rbar`; attained through countable subadditivity)
9. (`IsLinfty_scale`, `IsLinfty_plus`, `Linfty_norm_scale`, `Linfty_norm_minkowski`, lines 650-1000 read)
10. (Minkowski's inequality for `Σ_{j < K} |dⱼ|` as a bound on `∫ |Σ dⱼ|ᵖ` in `[0, ∞]`, carried through the recursion in place of `IsLp`, whose closure lemmas raise its universe)
11. (`islp_Rbar_lim_telescope_abs`, `cauchy_filter_sum_abs`, `cauchy_filter_Rbar_rvlim1`, lines 1540-1930 and 2470-3100 read)
12. (sequences in place of Cauchy filters; the telescoping bound by monotone convergence, not Fatou's lemma; the limit by `Measure/AELimit`)
13. (the completeness of `LpRRVq_UniformSpace` through `cauchy_filter_sum`, lines 2290-2470 and 3330-3500 read; at `8ee433dc` the limit is `LpRRV_lim` (line 3469), its convergence `L2RRV_lim_complete` (line 4343, for every `p` despite its name) and the quotient's `LpRRVq_lim_complete` (line 4470), over a probability space; the statement is Axler, *Measure, Integration & Real Analysis* (2020), 7.20, p. 204)
14. (a Cauchy sequence of functions; indices by bounded search under `ExcludedMiddle`, so no choice; the quotient's completeness blocked, see the backlog)
15. (the pairwise bounds joined by a countable conjunction of almost-everywhere statements; the limit by `Measure/AELimit`; stated for sequences of functions)
16. (`LpRRVq_lim_complete`, lines 4470-4505 read) and ProbTheory/RandomVariableLinf (`LiRRVq_Linf_sequential_complete`, lines 2107-2140 read)
17. (completeness for sequences, not Cauchy filters; `IsLp` and `IsLinf` propositions, so the function types are sets and `HasTrChoice 0 nat`, a section hypothesis, picks representatives; the limit from `LpComplete` and `LinfComplete`)
18. (section 9's `IsLeftModule` on the quotient; the operations named for a given `1 ≤ p`, since that proof is not a class, where `LpRRVq_ModuleSpace` takes every `p ≥ 0`; each law pointwise on representatives)
19. (`isfe_sqr_islp2`, `islp2_isfe_sqr`, `is_L2_mult_finite`, `L2RRVinner` and its laws, lines 1-310 and 560-600 read)
20. (over any `[0, ∞]`-valued measure and section 13's integral; the product dominated by `f² + g²` rather than bounded by Hölder; the indicator of a set of finite measure in `L²`, `islp_rind`, added as original, moved from `CondExpSets` on 2026-10-20 to serve `Probability/SquareMartingale` too)
21. (`L2RRVq_inner` and its laws, `L2RRVq_PreHilbert_mixin`, `L2RRVq_norm_norm`, `L2RRVq_Hilbert_mixin`, lines 700-890 read)
22. (section 12's `IsInnerProduct` and `IsHilbert`; the induced distance shown equal to `lp_dist`, completeness from `LpSpaceComplete` under `HasTrChoice 0 nat`)
23. (over any `[0, ∞]`-valued measure, a function on all subsets, so only the σ-algebra changes; the integral over a sub-σ-algebra equal to the ambient one through the standard approximations)
24. (`ortho_phi`, `ortho_phi_compatible_m`, `ortho_phi_closed`, `ortho_phi_complete`, lines 1-600 read)
25. (closedness from `closed_of_lim` and sequences picked by `HasTrChoice 0 nat` rather than Cauchy filters; the limit over the sub-σ-algebra from `lp_cauchy_limit`; the predicate resized under `ExcludedMiddle` to fit the universe of `L²`'s completeness)
26. (section 12's `ortho_proj` onto `l2_sub`; the characterisation, linearity, idempotence and the norm bound stated on the quotient)
27. (`conditional_expectation_L2fun_nonneg`, `conditional_expectation_L2fun_le`, lines 4596-4740 read)
28. (over any `[0, ∞]`-valued measure, testing against the negative part of a `G`-measurable representative rather than an indicator; `|E u| ≤ E |u|` and self-adjointness added)
29. (`is_conditional_expectation_tower`, `Condexp_factor_out`, lines 4199-4220 and 5978-5995 read)
30. (both from the uniqueness of the orthogonal projection; the factor bounded and `G`-measurable, so multiplication maps `L²` to itself)
31. (`conditional_expectation_L2fun_eq3`, `conditional_expectation_L2fun_unique2`, `conditional_expectation_L2fun_const`, `Condexp_Expectation`, lines 25-48, 4527-4610 and 5718-5728 read)
32. (over a measure with every set of finite measure; uniqueness from the integrals over the sets where the difference is positive and negative; the `L¹` bound from `|E u| ≤ E |u|`)
33. (`is_conditional_expectation_unique`, `is_conditional_expectation_ale`, lines 482-535 and 1459-1470 read)
34. (real-valued integrable functions over any `[0, ∞]`-valued measure; set integrals as integrals against indicators, moving by at most the `L¹` distance; uniqueness from the set where the difference is negative)
35. (the truncation `f 1_{|f| ≤ n}` of a real integrable function, in `L²` on a finite measure, converging in `L¹` by dominated convergence)
36. (`NonNegCondexp`, `ConditionalExpectation`, `Condexp_cond_exp`, lines 5325-5360 and 5492-5570 read)
37. (the `L¹` limit over the sub-σ-algebra of the conditional expectations of the truncations, by `lp_cauchy_limit`, rather than monotone limits of positive and negative parts; mere existence, representatives picked by `HasTrChoice 0 nat`)
38. (`is_conditional_expectation`, `ConditionalExpectation`, `Condexp_id`, `Condexp_L2`, lines 25-48, 5492-5500, 5665-5680 and 6060-6074 read)
39. (on the quotient `L¹`, defined by unique choice from mere existence and uniqueness; agreement with the `L²` conditional expectation)
40. (`Condexp_plus`, `Condexp_scale`, `Condexp_opp`, `Condexp_ale`, `Condexp_Expectation`, `Condexp_const`, `is_conditional_expectation_tower`, lines 5680-5690, 5718-5728, 5806-5900 and 4199-4220 read)
41. (each law from uniqueness and set integrals on the quotient; non-negativity a proposition on classes; the `L¹` bound from the one set where a representative is negative; of `is_cond_rle_abs` only its integral `∫ \|E u\| ≤ ∫ \|u\|`, not the pointwise bound)
42. (`is_conditional_expectation_nneg_le`, `is_conditional_expectation_nneg_unique`, lines 204-501 read)
43. (over any measure with every set of finite measure; the sets `{h ≤ c} ∩ {g > c + 1/(j+1)}` for the grid levels `c`, null since in `G`, cover `{h < g}`)
44. (`NonNegCondexp_direct`, `NonNegCondexp_direct_almost_increasing`, `NonNegCondexp`, `NonNegCondexp_cond_exp`, lines 4845-4867 and 5325-5358 read)
45. (for `[0, ∞]`-valued functions; the integrable conditional expectations of the simple approximations, picked by `HasTrChoice 0 nat`, made increasing everywhere by running maxima; monotone convergence for the set integrals)
46. (`is_conditional_expectation`, `NonNegCondexp_plus`, `NonNegCondexp_ale`, `is_conditional_expectation_tower`, lines 36-60, 5467-5490, 6499-6520 and 4199-4218 read)
47. (a relation with mere existence and uniqueness almost everywhere, not a function by a description axiom; agreement with the `L¹` conditional expectation on non-negative integrable functions)
48. (the integrals against a `G`-measurable `[0, ∞]`-valued factor in place of the equation of conditional expectations, from the defining property through finite combinations of indicators and monotone convergence rather than from uniqueness; the bound `∫ f h ≤ c ∫ h` for a conditional expectation below `c`); `measurable_ennreal_mult`, the product of two measurable maps to `[0, ∞]`, added later as an original lemma; `cond_exp_pos_scale`, a constant factor, added on 2026-10-19 likewise; since 2026-10-20 the factor law first for any two measurable maps with equal integrals over the sets of `G`, `lintegral_factor_of_sets`, an original generalisation)
49. (`vector_FiniteConditionalExpectation`, `vector_FiniteConditionalExpectation_nth`, `vector_FiniteCondexp_rv`, `vector_FiniteCondexp_cond_exp`, `vector_FiniteCondexp_id`, `vector_FiniteCondexp_proper`, lines 1-160 and 175-275 read)
50. (vectors of classes of the quotient `L¹`, componentwise; measurability and integrability componentwise, with no Borel σ-algebra on `Rⁿ`; on functions, representatives by the finite axiom of choice, unique almost everywhere)
51. (`vector_FiniteCondexp_nneg`, `vector_FiniteCondexp_const`, `vector_FiniteCondexp_Expectation`, `vector_FiniteCondexp_ale`, `vector_FiniteCondexp_scale`, `vector_FiniteCondexp_opp`, `vector_FiniteCondexp_plus`, `vector_FiniteCondexp_minus`, `vector_FiniteCondexp_tower`, lines 160-390 and 634-739 read)
52. (each law componentwise from the `L¹` laws; new: `cond_exp1` a module homomorphism, so it commutes with constant matrices, from the universal property of the free module; the factor-out and Jensen laws not ported)
53. (`IsStoppingTime`, `stopping_time_pre_event`, `is_stopping_time_as_alt`, `is_stopping_time_constant`, `is_stopping_time_min`, lines 842-1030 read), ProbTheory/SigmaAlgebras (`IsFiltration`, `is_filtration_le`, lines 2190-2215 read), ProbTheory/RandomVariable (`IsAdapted`, line 840 read)
54. (`IsMartingale`, `is_martingale_sub_super_eq`, `is_martingale_eq_sub`, `is_martingale_eq_super`, `is_sub_martingale_neg`, `is_super_martingale_neg`, `is_sub_martingale_lt`, `is_martingale_lt`, `is_sub_martingale_expectation`, `is_martingale_expectation`, lines 24-560 read)
55. (by integrals over the sets of the filtration, over any measure; agreement with `cond_exp1` on a finite measure proved (both ways for martingales, one way for submartingales), not taken as the definition; the negation lemmas one direction each, not iffs)
56. (`martingale_transform`, `martingale_transform_predictable_martingale`, `martingale_transform_predictable_sub_martingale`, lines 1357-1716 read), ProbTheory/MartingaleStopped (`process_stopped_at`, `process_stopped_at_as_alt`, `process_stopped_at_alt_diff1_eq`, `process_stopped_at_sub_martingale`, `process_stopped_at_super_martingale`, `process_stopped_at_martingale`, lines 1-470 read)
57. (`optional_stopping_time_a_stopped_eq`, `optional_stopping_time_a`, `optional_stopping_time_sub_a`, `optional_stopping_time_super_a`, `process_stopped_at_martingale_expectation_0`, `process_stopped_at_sub_martingale_expectation_0`, lines 470-760 read)
58. (`nat`-valued stopping times bounded everywhere, where upstream asks the bound almost surely; `E Y_τ ≤ E Y_N` for submartingales added, from the transform by `{τ ≤ n}`)
59. (`upcrossing_times`, `upcrossing_var`, `upcrossing_bound`, `upcrossing_bound_transform_ge`, lines 40-160 and 1560-1960 read)
60. (a two-state automaton on a real sequence, whose state is Durrett's betting sequence `H_m` (p. 220, there built from the upcrossing times), rather than the upcrossing times; the bound the step `(b - a) U_n ≤ (H · Y)_n` of the proof of Durrett's Theorem 4.2.10; the count real-valued; the bound by one invariant)
61. (`upcrossing_times_is_stop`, `upcrossing_bound_is_predictable`, lines 61-80 and 169-240 read)
62. (the automaton's states predictable; `(Y - a)⁺` a submartingale by integrals over `A ∩ {Y n > a}`, not by the conditional Jensen inequality)
63. (`upcrossing_var`, `upcrossing_bound_transform_ge`, `upcrossing_inequality`, lines 1932-2460 read)
64. (the gain the transform by the upcrossing states, the complementary transform a submartingale; the count an integrable real function; no hypothesis `a < b`)
65. (no extended lower and upper limits: a sequence infinitely often in `[-M, M]` crossing no interval between grid points of `Measure/RealDense` often converges to the supremum of the reals it is eventually above)
66. (`upcrossing_var_incr`, `upcrossing_times_none_bounds`, lines 2460-2480 and 2748-2756 read)
67. (for the automaton of `Probability/Upcrossings`: the count increasing, raised by each passage from `≤ a` to a later `≥ b`, so a bounded count rules out crossing often)
68. (`upcrossing_var_lim_isfe`, `martingale_convergence`, lines 2517-2530 and 2850-2880 read)
69. (an `L¹`-bounded submartingale on a measure with every set of finite measure converges almost everywhere to an integrable real limit with absolute integral at most the bound; the limit `Measure/AELimit`'s `ae_lim`, not an extended limit; Durrett, Theorem 4.2.11, for the proof shape)
70. (the families predicates in `Type`, membership a proposition as a law; the complement law for any subset with the complement's members; the disjoint sequence by the differences of the finite unions, under `ExcludedMiddle`; Durrett, 5th edition (version of January 11, 2019), pp. 456–457, for the statements, whose λ-systems are closed under proper differences and increasing unions, an equivalent definition)
71. (`generated_lambda`, `pi_generated_lambda_pi`, `pi_generated_lambda_generated_sa`, `Dynkin`, lines 354-543 read)
72. (the generated λ-system an intersection over the universe below; the π-property proved inside each λ-system, so that `{V | A ⊓ V ∈ L}` stays at the level of `L`; `dynkin` under `ExcludedMiddle`; Durrett, 5th edition (version of January 11, 2019), Theorem A.1.4, p. 456, whose λ-systems are closed under proper differences and increasing unions, an equivalent definition)
73. (finite measures, agreement on the whole space a hypothesis; on any σ-algebra containing the π-system; at every universe under `HasTrChoice 0 nat` through `Measure/SigmaTree`; Durrett's Theorem A.1.5, 5th ed., p. 457, for finite measures only, its σ-finite form being `Measure/SigmaFiniteUnique`)
74. (`part_prod_n`, `part_prod`, `pos_part_prod_n`, `pos_part_prod`, `part_prod_n_S`, `ln_part_prod_n`, `ln_part_prod`, `initial_seg_prod`, `initial_seg_prod2`, `part_prod_n_shift`, `pos_sq_fun`, `part_prod_pos_sq_pos`, `inf_prod_sq_0`, `inf_prod_m_0`, `inf_prod_n_m_0`, `exp_sum_prod_f_R0`, `prod_sq_bounded_1`, `exp_sum`, `part_prod_le2`, lines 1-404, 678-690 and 916-1010 read)
75. (one product, `Hierarchy/RangeSum`'s `prod_range` over the first `n` terms, the products from `m` those of the shifted sequence; positivity a hypothesis rather than `posreal` values; limits as `Un_cv`; `prod_sq_bounded_1`, for squares, as `prod_range_le_1` for any factors in `[0, 1]`; the decrease in `n` for factors in `[0, 1]` added, original; the sign from the factors below `n`, linearity in one factor and the limit of products of convergent sequences added 2026-10-21, original; `prod_range_mult`, from which `prod_range_sqr` now follows, and `prod_range_pos_lt` moved in from `Statistics/CramerTilt` and `Differential/BumpSum` by known defect S22-6, 2026-11-11, original)
76. (`series_seq`, `log_product_iff_sum_logs`, `derivable_pt_ln`, `log_product_iff_product`, `is_product_iff_is_log_sum`, `is_lim_seq_pos`, `ex_product_iff_ex_log_sum`, lines 406-480 read)
77. (the log sums over the first `n` terms, matching the products; continuity from `Analysis/Continuity`'s `continuity_seq`, not derivability; existence of a limit a Σ-type)
78. (`l1_divergent`, `a1_pos_pf`, `Fprod_0`, `sum_inf_prod_0_lt1`, `sum_inf_prod_0`, `series_sq_finite_lim_0`, lines 481-722 and 959-1108 read)
79. (divergence `cv_infty`, eventually above every real, rather than a limit in `Rbar`; the products bounded by `exp` of minus the partial sums by `1 + x ≤ exp x`, not through logarithms; one statement for `0 ≤ aₙ ≤ 1`; a term below `ε` from its square below `ε²` by factoring, no square root; upstream's sum-splitting and non-negative series lemmas not needed; `cv_infty_sum_scal`, a divergent sum scaled by a positive constant divergent, original, moved from `Optimization/StochasticAlmostSure`)
80. (`Dvoretzky4_0`, `sum_bound_prod_A`, `sum_bound_prod_A_sigma1`, `Dvoretzky4_A`, `Dvoretzky4_A_Vpos`, `Dvoretzky4B`, `Dvoretzky4B_Vpos`, lines 724-914 and 1109-1580 read)
81. (the recursion unrolled from every start, the tail of the sum and the product from that start made small in turn, so `max_prod_fun` and the `Dvoretzky4_8_5` bounds through it are not needed; the weighted noise a recursion on the start; one theorem for a non-negative sequence, the squared form its instance; no case on `Σ σ + V₀ = 0`, so no decidable equality of reals; the squared form with `Fₙ ≤ 1` is Dvoretzky's section 8, (8.3)-(8.6), Third Berkeley Symposium, 1956, pp. 52-53)
82. (the harmonic sums at least `ln (n + 1)`, from `ln x ≤ x - 1`, rather than Cauchy condensation; divergence as `cv_infty`; one statement for `b ≥ 0`; the squared series by comparison with `Analysis/InverseSquares`; the terms tending to zero by squeezing; `ln_succ_lower` and `harmonic_ln_upper`, the bound from above, added 2026-10-28, are original, for `MDP/BanditRegret`)
83. (a factor `q` with `f r = q r` in place of `f u / u` for `u ≠ 0`; the optimal step a minimum of the cost by completing the square rather than a zero of its derivative; the factor below 1 added, original; the steps (8.11)-(8.15) of Dvoretzky's proof of Result 3, Third Berkeley Symposium, 1956, pp. 53-54, Result 3 itself not stated)
84. (`xm1_exp`, `part_prod_n_le_h`, `part_prod_n_le`, `Rmult_le_mult_1`, `prod_bounded_1`, `exp_part_prod`, `exp_part_prod_n`, `Fprod_not_0`, `pos1`, `prod_exp_bound`, `Fprod_B`, `Fprod_B2`, lines 197-700 read)
85. (`exp (-2y) ≤ 1 - y` on `[0, 1/2]` from `1 - 1/x ≤ ln x`, not a derivative; the positive limit of `∏ (1 - aₙ)` merely exists, through the log sums of a tail and `Analysis/ProductLogSum`, not a decreasing sequence; the bound on `∏ (1 + aₙ)` a real rather than a `Lim_seq` in `Rbar`; the monotonicity lemmas are `Analysis/InfiniteProduct`'s)
86. (the recursion without growth factors; one invariant, the larger of a constant and the start minus the sums of `e`, bounds the recursion shifted by the partial sums of `d`, in place of a maximum over a list of restart points; divergence as `cv_infty`; no decidable order of the reals)
87. (the recursion divided by the partial products of `1 + bₙ`; the divided `δ` Cauchy by Abel's inequality; the start index removed by shifting)
88. (the thresholds explicit from the rests, `√(√rₙ + 1/(n + 1))`, rather than chosen; the terms over the squared thresholds telescope against `2 √rₙ`, so the conclusion is partial sums bounded by `2 √l`)
89. (the bound `|Yₙ| ≤ αₙ` with the maximum taken where it is used; the probabilities' partial sums bounded rather than summed; Markov's inequality on `Yₙ²`)
90. (the sign replaced by the clamp of `t / a` to `[-1, 1]` at the noise threshold `a`, `Reals/Clamp`'s `clamp` (since S5-6), agreeing with the sign where `|t| > max (a, al)`; the recursion along one path stated for real sequences)
91. (the factor `1 / (1 + Σ_{k≤n} gₖ)` explicit rather than chosen, its scaled series divergent by blocks on which the partial sums double; divergence as `cv_infty`; Dvoretzky's reduction of (5.1) to (2.4), Third Berkeley Symposium, 1956, pp. 46-47)
92. (`isfe_almost_condexp_sqr_bounded` to `isfe_rvsqr_rvmult_almost_01`, the second-moment bound inside `Dvoretzky_converge_W_alpha_beta_isf_seq_sum`, lines 3293-3700 read)
93. (the finiteness lemmas an integrability instance and `Rabs` bounds; `E (w b)² ≤ c E b²` for `b` in `[-1, 1]` measurable over `G` by `Measure/CondExpPosFactor`; the clamp to `[0, 1]` replacing a factor bounded almost surely)
94. (the events `tau_coll`, `tau_int` and the indicators `IB` inside `lemma1_alpha_beta`, lines 162-300 read)
95. (the event that `B₀, ..., Bₜ` stay at most a level by recursion on `t`, in `Fₜ` for adapted `B`; the indicator of a meet; `≤ k` rather than `< k`)
96. (`is_lim_seq'_uniform_almost`, `is_lim_seq'_uniform_is_lim_almost`, `uniform_converge_sq`, `uniform_converge_sum_sq`, `uniform_converge_sum_sq_le_1`, lines 1-296 read)
97. (over any measure; the index `N` given rather than merely existing, since `ae` carries its null set; the limit of the partial sums any function, not `Lim_seq`; distances by `Rdist`)
98. (`gamma_eps_le`, `lemma3_gamma_eps_le`, `lemma3_helper_iter_conv`, `_conv1`, `_conv2`, `lemma3_lim_eps`, lines 728-772 and 847-954 read)
99. (one statement for `0 ≤ αₙ ≤ 1` through `Analysis/ProductDivergent`, so no case on some `αₙ = 1`; on the cuts under `ExcludedMiddle`; the margin `(1 - γ)/(2γ)` a definition)
100. (`xm1_exp2`, `prod_pow_m1_le`, `_alt`, `lim_seq_prod_pow_m1_le1`, `_alt`, `lemma3_plim_Rabs`, `lemma3_plim0`, `_plim1`, `_plim`, `_plim_pos`, lines 955-1168 and 1789-1831 read), QLearn/lim_add (lines 1-343 read)
101. (bounds uniform in the length of the product by the Weierstrass product inequality, in place of the limit of the infinite product and the limit at 0 of `exp (c y/(1 - y))`; no filters or function limits; the exponential bounds for `y ≤ 1/2`)

The rows for files under `theories/MDP/` are in `FormalML-MDP.md`.
