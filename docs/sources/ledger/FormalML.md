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
| QLearn/jaakkola_vector (`gamma_eps_le`, `lemma3_gamma_eps_le`, `lemma3_helper_iter_conv`, `_conv1`, `_conv2`, `lemma3_lim_eps`, lines 728-772 and 847-954 read) | `theories/Analysis/AveragingLimit.v` | 7583 | reproved |
| QLearn/Dvoretzky (`DS_lemma1`, lines 1283-1521 read) | `theories/Analysis/DermanSacks.v` | 4167 | reproved |
| QLearn/Dvoretzky (`DS_1_helper`, `DS_1_part1`, `DS_1_part2`, lines 745-1282 read) | `theories/Analysis/DermanSacksCore.v` | 4167 | reproved |
| utils/Sums (`no_best_diverge`, lines 2495-2531 read), QLearn/Dvoretzky (`Dvoretzky_DS_scale_prop`, lines 2296-2361 read) | `theories/Analysis/DivergentScale.v` | 4167 | reproved |
| QLearn/infprod (section `Generalized_Harmonic_Series`, lines 1582-1911 read) | `theories/Analysis/HarmonicSeries.v` | 2035 | reproved |
| QLearn/infprod (`part_prod_n`, `part_prod`, `pos_part_prod_n`, `pos_part_prod`, `part_prod_n_S`, `ln_part_prod_n`, `ln_part_prod`, `initial_seg_prod`, `initial_seg_prod2`, `part_prod_n_shift`, `pos_sq_fun`, `part_prod_pos_sq_pos`, `inf_prod_sq_0`, `inf_prod_m_0`, `inf_prod_n_m_0`, `exp_sum_prod_f_R0`, `prod_sq_bounded_1`, `exp_sum`, `part_prod_le2`, lines 1-404, 678-690 and 916-1010 read) | `theories/Analysis/InfiniteProduct.v` | 2035 | reproved |
| utils/RealAdd (`derivable_pt_lim_power'`, lines 1978-2010 read) | `theories/Analysis/PowerContinuity.v` | 7114 | reproved |
| QLearn/jaakkola_vector (`xm1_exp2`, `prod_pow_m1_le`, `_alt`, `lim_seq_prod_pow_m1_le1`, `_alt`, `lemma3_plim_Rabs`, `lemma3_plim0`, `_plim1`, `_plim`, `_plim_pos`, lines 955-1168 and 1789-1831 read), QLearn/lim_add (lines 1-343 read) | `theories/Analysis/PowerProduct.v` | 7583 | reproved |
| QLearn/Dvoretzky (`xm1_exp`, `part_prod_n_le_h`, `part_prod_n_le`, `Rmult_le_mult_1`, `prod_bounded_1`, `exp_part_prod`, `exp_part_prod_n`, `Fprod_not_0`, `pos1`, `prod_exp_bound`, `Fprod_B`, `Fprod_B2`, lines 197-700 read) | `theories/Analysis/ProductBounds.v` | 4167 | reproved |
| QLearn/infprod (`l1_divergent`, `a1_pos_pf`, `Fprod_0`, `sum_inf_prod_0_lt1`, `sum_inf_prod_0`, `series_sq_finite_lim_0`, lines 481-722 and 959-1108 read) | `theories/Analysis/ProductDivergent.v` | 2035 | reproved |
| QLearn/infprod (`series_seq`, `log_product_iff_sum_logs`, `derivable_pt_ln`, `log_product_iff_product`, `is_product_iff_is_log_sum`, `is_lim_seq_pos`, `ex_product_iff_ex_log_sum`, lines 406-480 read) | `theories/Analysis/ProductLogSum.v` | 2035 | reproved |
| utils/RealAdd (section `power`, lines 1650-2010 read) | `theories/Analysis/RealPower.v` | 7114 | reproved |
| QLearn/infprod (`Dvoretzky4_0`, `sum_bound_prod_A`, `sum_bound_prod_A_sigma1`, `Dvoretzky4_A`, `Dvoretzky4_A_Vpos`, `Dvoretzky4B`, `Dvoretzky4B_Vpos`, lines 724-914 and 1109-1580 read) | `theories/Analysis/RecursionBound.v` | 2035 | reproved |
| QLearn/infprod (`Robbins_Monro_0` to `Robbins_Monro_2d`, `is_derive_Rsqr`, lines 1913-2035 read) | `theories/Analysis/RobbinsMonro.v` | 2035 | reproved |
| utils/Sums (`no_worst_converge_div`, lines 2568-2600 read) | `theories/Analysis/SeriesThresholds.v` | 2603 | reproved |
| QLearn/Dvoretzky (the bound `Haux` and the pathwise part of `Dvoretzky_DS`, lines 1835-1904 read) | `theories/Analysis/SignClamp.v` | 4167 | reproved |
| utils/RealAdd (`power_convex`, `power_ineq_convex`, `youngs_ineq`, section `power_minkowski`, lines 2078-2700 read) | `theories/Analysis/Young.v` | 7114 | reproved |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation`, `ConditionalExpectation`, `Condexp_id`, `Condexp_L2`, lines 25-48, 5492-5500, 5665-5680 and 6060-6074 read) | `theories/Measure/CondExpL1.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`NonNegCondexp`, `ConditionalExpectation`, `Condexp_cond_exp`, lines 5325-5360 and 5492-5570 read) | `theories/Measure/CondExpL1Exists.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`Condexp_plus`, `Condexp_scale`, `Condexp_opp`, `Condexp_ale`, `Condexp_Expectation`, `Condexp_const`, `is_conditional_expectation_tower`, lines 5680-5690, 5718-5728, 5806-5900 and 4199-4220 read) | `theories/Measure/CondExpL1Laws.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2q`, `conditional_expectation_L2`, lines 4200-4300 read) | `theories/Measure/CondExpL2.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2fun_nonneg`, `conditional_expectation_L2fun_le`, lines 4596-4740 read) | `theories/Measure/CondExpOrder.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation`, `NonNegCondexp_plus`, `NonNegCondexp_ale`, `is_conditional_expectation_tower`, lines 36-60, 5467-5490, 6499-6520 and 4199-4218 read) | `theories/Measure/CondExpPos.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`NonNegCondexp_direct`, `NonNegCondexp_direct_almost_increasing`, `NonNegCondexp`, `NonNegCondexp_cond_exp`, lines 4845-4867 and 5325-5358 read) | `theories/Measure/CondExpPosExists.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`NonNegCondexp_factor_out`, lines 6032-6075 read) | `theories/Measure/CondExpPosFactor.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2fun_eq3`, `conditional_expectation_L2fun_unique2`, `conditional_expectation_L2fun_const`, `Condexp_Expectation`, lines 25-48, 4527-4610 and 5718-5728 read) | `theories/Measure/CondExpSets.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation_tower`, `Condexp_factor_out`, lines 4199-4220 and 5978-5995 read) | `theories/Measure/CondExpTower.v` | 9121 | reproved |
| ProbTheory/VectorConditionalExpectation (`vector_FiniteConditionalExpectation`, `vector_FiniteConditionalExpectation_nth`, `vector_FiniteCondexp_rv`, `vector_FiniteCondexp_cond_exp`, `vector_FiniteCondexp_id`, `vector_FiniteCondexp_proper`, lines 1-160 and 175-275 read) | `theories/Measure/CondExpVector.v` | 739 | reproved |
| ProbTheory/VectorConditionalExpectation (`vector_FiniteCondexp_nneg`, `vector_FiniteCondexp_const`, `vector_FiniteCondexp_Expectation`, `vector_FiniteCondexp_ale`, `vector_FiniteCondexp_scale`, `vector_FiniteCondexp_opp`, `vector_FiniteCondexp_plus`, `vector_FiniteCondexp_minus`, `vector_FiniteCondexp_tower`, lines 160-390 and 634-739 read) | `theories/Measure/CondExpVectorLaws.v` | 739 | reproved |
| ProbTheory/Dynkin (`generated_lambda`, `pi_generated_lambda_pi`, `pi_generated_lambda_generated_sa`, `Dynkin`, lines 354-543 read) | `theories/Measure/Dynkin.v` | 697 | reproved |
| ProbTheory/RandomVariableLinf (`Linfty_term`, `Linfty_norm`, `IsLinfty`, `almostR2_abs_le_Linfty_norm`, `Linfty_norm_almostR2_eq`, `Linfty_norm0`, lines 1-660 read) | `theories/Measure/EssentialSup.v` | 2634 | reproved |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation_nneg_le`, `is_conditional_expectation_nneg_unique`, lines 204-501 read) | `theories/Measure/ExtendedSets.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation_unique`, `is_conditional_expectation_ale`, lines 482-535 and 1459-1470 read) | `theories/Measure/IntegrableSets.v` | 9121 | reproved |
| ProbTheory/ConditionalExpectation (`IsLp_min_const_nat`, lines 4607-4626 read) | `theories/Measure/IntegrableTruncation.v` | 9121 | reproved |
| ProbTheory/RandomVariableL2 (`L2RRVq_inner` and its laws, `L2RRVq_PreHilbert_mixin`, `L2RRVq_norm_norm`, `L2RRVq_Hilbert_mixin`, lines 700-890 read) | `theories/Measure/L2Hilbert.v` | 890 | reproved |
| ProbTheory/RandomVariableL2 (`isfe_sqr_islp2`, `islp2_isfe_sqr`, `is_L2_mult_finite`, `L2RRVinner` and its laws, lines 1-310 and 560-600 read) | `theories/Measure/L2Inner.v` | 890 | reproved |
| ProbTheory/OrthoProject (`ortho_phi`, `ortho_phi_compatible_m`, `ortho_phi_closed`, `ortho_phi_complete`, lines 1-600 read) | `theories/Measure/L2Sub.v` | 669 | reproved |
| ProbTheory/RandomVariableLinf (`uniformly_convergent_cauchy_almostR2`, `Linf_sequential_complete`, lines 1790-2110 read) | `theories/Measure/LinfComplete.v` | 2634 | reproved |
| ProbTheory/RandomVariableLinf (`IsLinfty_scale`, `IsLinfty_plus`, `Linfty_norm_scale`, `Linfty_norm_minkowski`, lines 650-1000 read) | `theories/Measure/LinfIntegrable.v` | 2634 | reproved |
| ProbTheory/RandomVariableLinf (`LiRRV`, `LiRRV_eq`, `LiRRVq` and its operations and norm laws, lines 1000-1400 read; `LiRRVq` at lines 1424-1650 read in the audit of 2026-11-07) | `theories/Measure/LinfSpace.v` | 2634 | reproved |
| ProbTheory/RandomVariableLpR (the completeness of `LpRRVq_UniformSpace` through `cauchy_filter_sum`, lines 2290-2470 and 3330-3500 read; at `8ee433dc` the limit is `LpRRV_lim` (line 3469), its convergence `L2RRV_lim_complete` (line 4343, for every `p` despite its name) and the quotient's `LpRRVq_lim_complete` (line 4470), over a probability space; the statement is Axler, *Measure, Integration & Real Analysis* (2020), 7.20, p. 204) | `theories/Measure/LpComplete.v` | 4680 | reproved |
| ProbTheory/RandomVariableLpR (`IsLp` and its closure instances, `IsL1_Finite`, lines 1-470 read) | `theories/Measure/LpIntegrable.v` | 4680 | reproved |
| ProbTheory/RandomVariableLpR (`LpRRVq_AbelianGroup`, `LpRRVq_ModuleSpace`, lines 860-950 read) | `theories/Measure/LpModule.v` | 4680 | reproved |
| ProbTheory/RandomVariableLpR (`LpRRV`, `LpRRV_eq`, `LpRRVq` and its operations, `LpRRVq_norm` and its laws, lines 465-1060 and 1190-1400 read) | `theories/Measure/LpSpace.v` | 4680 | reproved |
| ProbTheory/RandomVariableLpR (`LpRRVq_lim_complete`, lines 4470-4505 read) and ProbTheory/RandomVariableLinf (`LiRRVq_Linf_sequential_complete`, lines 2107-2140 read) | `theories/Measure/LpSpaceComplete.v` | 4680 and 2634 | reproved |
| ProbTheory/RandomVariableLpR (the finite sums inside `islp_Rbar_lim_telescope_abs`, lines 1860-1930 read) | `theories/Measure/LpSums.v` | 4680 | reproved |
| ProbTheory/RandomVariableLpR (`islp_Rbar_lim_telescope_abs`, `cauchy_filter_sum_abs`, `cauchy_filter_Rbar_rvlim1`, lines 1540-1930 and 2470-3100 read) | `theories/Measure/LpTelescope.v` | 4680 | reproved |
| ProbTheory/Dynkin (`pi_prob_extension_unique`, lines 544-648 read) | `theories/Measure/MeasureUnique.v` | 697 | reproved |
| ProbTheory/RandomVariableLpR (`Minkowski_rv` to `Minkowski`, lines 1060-1190 read) | `theories/Measure/Minkowski.v` | 4680 | reproved |
| ProbTheory/Dynkin (`Pi_system`, `Lambda_system`, `lambda_complement_alt`, `Pi_Lambda_sa`, lines 1-353 read) | `theories/Measure/PiLambda.v` | 697 | reproved |
| ProbTheory/OrthoProject (`prob_space_sa_sub`, `prob_space_sa_sub_LpRRV_lift`, lines 1-250 read) | `theories/Measure/SubSigma.v` | 669 | reproved |
| QLearn/uniform_converge (`is_lim_seq'_uniform_almost`, `is_lim_seq'_uniform_is_lim_almost`, `uniform_converge_sq`, `uniform_converge_sum_sq`, `uniform_converge_sum_sq_le_1`, lines 1-296 read) | `theories/Measure/UniformAE.v` | 424 | reproved |
| QLearn/Tsitsiklis (the events `tau_coll`, `tau_int` and the indicators `IB` inside `lemma1_alpha_beta`, lines 162-300 read) | `theories/Probability/BelowLevel.v` | 11973 | reproved |
| ProbTheory/Martingale (`IsStoppingTime`, `stopping_time_pre_event`, `is_stopping_time_as_alt`, `is_stopping_time_constant`, `is_stopping_time_min`, lines 842-1030 read), ProbTheory/SigmaAlgebras (`IsFiltration`, `is_filtration_le`, lines 2190-2215 read), ProbTheory/RandomVariable (`IsAdapted`, line 840 read) | `theories/Probability/Filtration.v` | 2185 | reproved |
| ProbTheory/RandomVariableLpR (`IsLp_down_le`, `IsLp_Finite`, lines 244-435 read) | `theories/Probability/LpRandom.v` | 4680 | reproved |
| ProbTheory/Martingale (`IsMartingale`, `is_martingale_sub_super_eq`, `is_martingale_eq_sub`, `is_martingale_eq_super`, `is_sub_martingale_neg`, `is_super_martingale_neg`, `is_sub_martingale_lt`, `is_martingale_lt`, `is_sub_martingale_expectation`, `is_martingale_expectation`, lines 24-560 read) | `theories/Probability/Martingale.v` | 2185 | reproved |
| ProbTheory/MartingaleConvergence (`upcrossing_var_lim_isfe`, `martingale_convergence`, lines 2517-2530 and 2850-2880 read) | `theories/Probability/MartingaleConvergence.v` | 3763 | reproved |
| QLearn/Dvoretzky (`isfe_almost_condexp_sqr_bounded` to `isfe_rvsqr_rvmult_almost_01`, the second-moment bound inside `Dvoretzky_converge_W_alpha_beta_isf_seq_sum`, lines 3293-3700 read) | `theories/Probability/NoiseMoment.v` | 4167 | reproved |
| ProbTheory/MartingaleStopped (`optional_stopping_time_a_stopped_eq`, `optional_stopping_time_a`, `optional_stopping_time_sub_a`, `optional_stopping_time_super_a`, `process_stopped_at_martingale_expectation_0`, `process_stopped_at_sub_martingale_expectation_0`, lines 470-760 read) | `theories/Probability/OptionalStopping.v` | 1523 | reproved |
| ProbTheory/MartingaleConvergence (the pointwise step of `martingale_convergence`, lines 2748-2756 and 2850-2880 read) | `theories/Probability/Oscillation.v` | 3763 | reproved |
| QLearn/Dvoretzky (`DS_Dvor_11_12_Y_fun`, `DS_Dvor_11_12_Y`, lines 1522-1615 read) | `theories/Probability/SmallNoise.v` | 4167 | reproved |
| ProbTheory/Martingale (`martingale_transform`, `martingale_transform_predictable_martingale`, `martingale_transform_predictable_sub_martingale`, lines 1357-1716 read), ProbTheory/MartingaleStopped (`process_stopped_at`, `process_stopped_at_as_alt`, `process_stopped_at_alt_diff1_eq`, `process_stopped_at_sub_martingale`, `process_stopped_at_super_martingale`, `process_stopped_at_martingale`, lines 1-470 read) | `theories/Probability/StoppedProcess.v` | 3708 | reproved |
| ProbTheory/MartingaleConvergence (`upcrossing_var_incr`, `upcrossing_times_none_bounds`, lines 2460-2480 and 2748-2756 read) | `theories/Probability/UpcrossingCount.v` | 3763 | reproved |
| ProbTheory/MartingaleConvergence (`upcrossing_var`, `upcrossing_bound_transform_ge`, `upcrossing_inequality`, lines 1932-2460 read) | `theories/Probability/UpcrossingInequality.v` | 3763 | reproved |
| ProbTheory/MartingaleConvergence (`upcrossing_times_is_stop`, `upcrossing_bound_is_predictable`, lines 61-80 and 169-240 read) | `theories/Probability/UpcrossingStates.v` | 3763 | reproved |
| ProbTheory/MartingaleConvergence (`upcrossing_times`, `upcrossing_var`, `upcrossing_bound`, `upcrossing_bound_transform_ge`, lines 40-160 and 1560-1960 read) | `theories/Probability/Upcrossings.v` | 3763 | reproved |
| ProbTheory/RealVectorHilbert (`Rvector_PreHilbert`, `Rvector_lim_complete`, `Rvector_Hilbert`, lines 1-1086 read) | `theories/Topology/Hilbert.v` | 1724 | reproved |
