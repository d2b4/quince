# StatProofBook

- Upstream: <https://github.com/StatProofBook/StatProofBook.github.io>
- License: CC BY-SA 4.0, stated in the repository README, read 2026-10-16;
  notice in `docs/sources/licenses/StatProofBook.md`. The ports are
  treated as adaptations: `theories/StatsBook/` is CC BY-SA 4.0 with
  its own `LICENSE`, and each file header attributes the page's author,
  date, and URL.
- Commit the first ports read from: `c93146bfb023d90e0f1037d48b88bf354e87494a`
  (the commit the earlier experiment pinned).
- Route: StatProofBook page, then a Rocq Stdlib proof written for the earlier
  experiment and kept outside this repository, then the HoTT port. The
  "upstream lines" column counts that Stdlib proof, which is the file
  the port translated.

| StatProofBook ID | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| P315 (aicc-mll) | `theories/StatsBook/AiccMll.v` | 24 | adapted |
| P370 (anova1-f) | `theories/StatsBook/Anova1F.v` | 58 | reproved (the two-term sum-of-squares partition behind P370, not its F-distribution theorem; the hypothesis that the list of groups is non-empty dropped, that each group is non-empty kept; the per-group decomposition through `list_sum_map_ext`) |
| P377 (anova1-fols) | `theories/StatsBook/Anova1Fols.v` | 79 | adapted |
| P369 (anova1-ols) | `theories/StatsBook/Anova1Ols.v` | 56 | adapted (`rss` over the kernel's `list_map2`; the group step is `MeanMinimizesSse`) |
| P372 (anova2-fme) | `theories/StatsBook/Anova2Fme.v` | 38 | reproved [1] |
| P379 (anova2-pss) | `theories/StatsBook/Anova2Pss.v` | 606 | reproved [2] |
| P316 (aicc-aic) | `theories/StatsBook/AiccAic.v` | 141 | reproved (stated as `Un_cv`; the limit from `Un_cv_inv_INR`, the shift and the limit algebra, no epsilon argument) |
| P12 (bayes-rule) | `theories/StatsBook/BayesRule.v` | 22 | adapted (`cond_prob` is `StatsLibRatios`') |
| P4 (bayes-th) | `theories/StatsBook/BayesTh.v` | 63 | adapted (`joints` and `evidence` over the kernel's `list_map2`; `nth'` with bounds for `nth` with a default) |
| P334 (bern-ent) | `theories/StatsBook/BernEnt.v` | 13 | mechanical |
| P419 (bern-kl) | `theories/StatsBook/BernKl.v` | 18 | mechanical |
| P22 (bern-mean) | `theories/StatsBook/BernMean.v` | 13 | mechanical |
| P96 (bern-pmf) | `theories/StatsBook/BernPmf.v` | 13 | mechanical |
| P301 (bern-var) | `theories/StatsBook/BernVar.v` | 13 | mechanical |
| P303 (bern-varrange) | `theories/StatsBook/BernVarrange.v` | 31 | adapted (stated of `StatsLibBern`'s `Var_bern` through `BernVar`'s `bern_var`, not a separate definition) |
| P28 (beta-mome) | `theories/StatsBook/BetaMome.v` | 59 | adapted (positivity facts as section lets; two theorems for the pair) |
| P23 (bin-mean) | `theories/StatsBook/BinMean.v` | 13 | mechanical |
| P97 (bin-pmf) | `theories/StatsBook/BinPmf.v` | 18 | adapted (the formula is the definition `bin_pmf` and is proved a mass function, not P97's theorem about a variable `Bin(n, p)`; the two bounds on p as separate hypotheses) |
| P302 (bin-var) | `theories/StatsBook/BinVar.v` | 13 | mechanical |
| P304 (bin-varrange) | `theories/StatsBook/BinVarrange.v` | 36 | adapted (stated of `Var_disc` through `bin_var` rather than a separate definition) |
| P163 (bf-trans) | `theories/StatsBook/BfTrans.v` | 21 | adapted (`bayes_factor` is `StatsLibRatios`') |
| P143 (bma-der) | `theories/StatsBook/BmaDer.v` | 15 | adapted |
| P67 (bma-lme) | `theories/StatsBook/BmaLme.v` | 18 | mechanical |
| P484 (bonf-ineq) | `theories/StatsBook/BonfIneq.v` | 16 | adapted |
| P483 (bool-ineq) | `theories/StatsBook/BoolIneq.v` | 16 | adapted |
| P60 (cmi-jcde) | `theories/StatsBook/CmiJcde.v` | 17 | adapted |
| P58 (cmi-mcde) | `theories/StatsBook/CmiMcde.v` | 17 | mechanical |
| P59 (cmi-mjde) | `theories/StatsBook/CmiMjde.v` | 16 | mechanical |
| P119 (cov-corr) | `theories/StatsBook/CovCorr.v` | 19 | mechanical |
| P158 (cov-ind) | `theories/StatsBook/CovInd.v` | 15 | mechanical |
| P118 (cov-mean) | `theories/StatsBook/CovMean.v` | 21 | mechanical |
| P353 (cov-symm) | `theories/StatsBook/CovSymm.v` | 14 | mechanical |
| P293 (cov-tot) | `theories/StatsBook/CovTot.v` | 23 | mechanical |
| P352 (cov-var) | `theories/StatsBook/CovVar.v` | 14 | mechanical |
| P472 (corr-ind) | `theories/StatsBook/CorrInd.v` | 18 | mechanical |
| P300 (corr-range) | `theories/StatsBook/CorrRange.v` | 16 | adapted |
| P299 (corrsamp-z) | `theories/StatsBook/CorrZ.v` | 26 | mechanical |
| P140 (duni-pmf) | `theories/StatsBook/DuniPmf.v` | 15 | adapted [3] |
| P410 (duni-ent) | `theories/StatsBook/DuniEnt.v` | 24 | adapted (`ln_duni_pmf` by `ln_div`; the sum by `sum_cte`) |
| P411 (duni-maxent) | `theories/StatsBook/DuniMaxent.v` | 14 | adapted [4] |
| P57 (ent-nonneg) | `theories/StatsBook/EntNonneg.v` | 14 | mechanical |
| P21 (dmi-jce) | `theories/StatsBook/DmiJce.v` | 17 | adapted (the algebra is `CmiJcde`'s, proved in one line from it) |
| P19 (dmi-mce) | `theories/StatsBook/DmiMce.v` | 17 | adapted (the algebra is `CmiMcde`'s, proved in one line from it) |
| P20 (dmi-mje) | `theories/StatsBook/DmiMje.v` | 16 | adapted (the algebra is `CmiMjde`'s, proved in one line from it) |
| P443 (fstat-mll) | `theories/StatsBook/FstatMll.v` | 17 | adapted (2026-11-12, S6-31: the step `exp(ΔMLL)^(2/n) = RSS₀/RSS`, a hypothesis until then, is `RsqMll`'s `rpower_exp_dmll`; page at `c93146bf` read 2026-11-12) |
| P442 (fstat-rsq) | `theories/StatsBook/FstatRsq.v` | 23 | adapted (`rsq` is `StatsLibRatios`') |
| (original, no page) | `theories/StatsBook/GammaMome.v` | 45 | adapted (the Gamma companion of P28; positivity facts as section lets; two theorems for the pair) |
| P470 (ind-self) | `theories/StatsBook/IndSelf.v` | 23 | adapted |
| P113 (kl-ent) | `theories/StatsBook/KlEnt.v` | 24 | reproved [5] |
| P117 (kl-nonneg) | `theories/StatsBook/KlNonneg.v` | 17 | mechanical |
| P137 (lbf-der) | `theories/StatsBook/LbfDer.v` | 23 | adapted (`ln_div` in place of `ln_mult`, `ln_Rinv` and `ring`; `bayes_factor` is `StatsLibRatios`') |
| P64 (lbf-lme) | `theories/StatsBook/LbfLme.v` | 22 | adapted (`ln_div`) |
| P65 (lfe-lme) | `theories/StatsBook/LfeLme.v` | 15 | mechanical (`ap011` for `subst`) |
| P72 (logreg-lonp) | `theories/StatsBook/LogregLonp.v` | 25 | adapted (a step of P72's proof at base `e`, for one number `p`, not its theorem; two order hypotheses for the conjunction; positivity lemmas before `field_lra`) |
| P105 (logreg-pnlo) | `theories/StatsBook/LogregPnlo.v` | 19 | adapted (positivity lemmas before `field_lra`) |
| P53 (mean-lin) | `theories/StatsBook/MeanLin.v` | 25 | mechanical |
| P54 (mean-mono) | `theories/StatsBook/MeanMono.v` | 15 | adapted |
| (original, no page) | `theories/StatsBook/MeanMinimizesSse.v` | 111 | adapted (the list lemmas moved to `StatsLibList`) |
| P469 (mean-mse) | `theories/StatsBook/MeanMse.v` | 31 | adapted (moments as real numbers, no variable; a minimiser, not the unique one; restated: the unused variance hypothesis dropped; `Rle_0_sqr` and `Rplus_le_compat_l` for `lra`) |
| P55 (mean-mult) | `theories/StatsBook/MeanMult.v` | 26 | mechanical |
| P52 (mean-nonneg) | `theories/StatsBook/MeanNonneg.v` | 15 | mechanical |
| P291 (mean-tot) | `theories/StatsBook/MeanTot.v` | 15 | mechanical |
| P167 (momcent-1st) | `theories/StatsBook/MomcentFirst.v` | 13 | mechanical |
| P173 (momcent-2nd) | `theories/StatsBook/MomcentSecond.v` | 19 | adapted (the centred form is `StatsLibCov`'s `var_centered`, also used by `VarMean`) |
| P171 (momraw-1st) | `theories/StatsBook/MomrawFirst.v` | 17 | mechanical |
| P172 (momraw-2nd) | `theories/StatsBook/MomrawSecond.v` | 14 | mechanical |
| P5 (mse-bnv) | `theories/StatsBook/MseBnv.v` | 21 | mechanical |
| P74 (pmp-bf) | `theories/StatsBook/PmpBf.v` | 18 | mechanical |
| P139 (pmp-der) | `theories/StatsBook/PmpDer.v` | 15 | mechanical |
| P73 (pmp-lbf) | `theories/StatsBook/PmpLbf.v` | 35 | adapted (the two-model odds lemma is `pmp_bf_equal_priors`, proved by path algebra in place of `lra`) |
| P66 (pmp-lme) | `theories/StatsBook/PmpLme.v` | 16 | mechanical (`ap011` for `subst`) |
| P247 (prob-add) | `theories/StatsBook/ProbAdd.v` | 15 | mechanical |
| P245 (prob-comp) | `theories/StatsBook/ProbComp.v` | 13 | adapted |
| P244 (prob-emp) | `theories/StatsBook/ProbEmp.v` | 15 | mechanical |
| P242 (prob-exc) | `theories/StatsBook/ProbExc.v` | 15 | mechanical |
| P249 (prob-exh) | `theories/StatsBook/ProbExh.v` | 21 | mechanical |
| P319 (prob-exh2) | `theories/StatsBook/ProbExh2.v` | 14 | adapted (the statement is `ProbExh`'s, proved in one line from it) |
| P241 (prob-ind) | `theories/StatsBook/ProbInd.v` | 25 | adapted (`cond_prob` is `StatsLibRatios`', in place of a local `cond_prob_ind`) |
| P243 (prob-mon) | `theories/StatsBook/ProbMon.v` | 16 | adapted |
| P246 (prob-range) | `theories/StatsBook/ProbRange.v` | 16 | adapted |
| P248 (prob-tot) | `theories/StatsBook/ProbTot.v` | 14 | mechanical |
| P14 (rsq-mll) | `theories/StatsBook/RsqMll.v` | 16 | adapted (2026-11-12, S6-31: `mll_rss`, the MLL through RSS of P/mlr-mll, a definition whose derivation is not proved; the step `exp(ΔMLL)^(-2/n) = RSS/TSS`, a hypothesis until then, proved with `Rpower`; page at `c93146bf` read 2026-11-12) |
| P440 (rsq-resvar) | `theories/StatsBook/RsqResvar.v` | 25 | adapted (`rsq` is `StatsLibRatios`', in place of a local `rsq_rss`) |
| P407 (skew-mean) | `theories/StatsBook/SkewMean.v` | 23 | mechanical |
| P275 (slr-comp) | `theories/StatsBook/SlrComp.v` | 14 | mechanical |
| P279 (slr-corr) | `theories/StatsBook/SlrCorr.v` | 16 | mechanical |
| P273 (slr-olsvar) | `theories/StatsBook/SlrOlsvar.v` | 190 | adapted (a section of positivity facts; the weight sums as lemmas; `list_map2_snd` for `map2_snd_only`) |
| P444 (snr-mll) | `theories/StatsBook/SnrMll.v` | 17 | adapted (2026-11-12, S6-31: ΔMLL through `RsqMll`'s `mll_rss`, the step a hypothesis until then; `R²/(1 - R²)` as `ESS/RSS`, the signal-mean condition not stated; page at `c93146bf` read 2026-11-12) |
| P63 (snr-rsq) | `theories/StatsBook/SnrRsq.v` | 23 | adapted |
| (shared library) | `theories/StatsBook/StatsLibCov.v` | 16 | adapted (`var_centered`, defined in `VarMean` and `MomcentSecond` upstream, moved here) |
| (shared library) | `theories/StatsBook/StatsLibRatios.v` | 0 | adapted (`cond_prob`, `bayes_factor` and `rsq`, each defined in two page files upstream, defined once) |
| (shared library) | `theories/StatsBook/StatsLibList.v` | 163 | adapted [6] |
| (shared library) | `theories/StatsBook/StatsLibRange.v` | 71 | adapted [7] |
| (shared library) | `theories/StatsBook/Anova2Means.v` | 65 | reproved [8] |
| (shared library) | `theories/StatsBook/StatsLibPMF.v` | 115 | adapted (`E_disc`, `Var_disc` over `Reals/Sum`'s `sum_f_R0`; the variance centred by linearity) |
| (shared library) | `theories/StatsBook/StatsLibBern.v` | 32 | adapted (`bern_pmf` over `Reals/Pow`, `H_bern` over `Analysis/Ln`, computing examples) |
| (shared library) | `theories/StatsBook/StatsLibBin.v` | 147 | reproved [9] |
| (shared library) | `theories/StatsBook/StatsLibEntropy.v` | 131 | adapted [10] |
| P130 (var-add) | `theories/StatsBook/VarAdd.v` | 17 | adapted |
| P124 (var-const) | `theories/StatsBook/VarConst.v` | 14 | mechanical |
| P126 (var-inv) | `theories/StatsBook/VarInv.v` | 14 | mechanical |
| P129 (var-lincomb) | `theories/StatsBook/VarLincomb.v` | 15 | mechanical |
| P104 (var-mean) | `theories/StatsBook/VarMean.v` | 20 | adapted (`var_centered` is `StatsLibCov`'s; the statement is `MomcentSecond`'s, proved in one line from it) |
| P123 (var-nonneg) | `theories/StatsBook/VarNonneg.v` | 17 | adapted |
| P127 (var-scal) | `theories/StatsBook/VarScal.v` | 14 | mechanical |
| P128 (var-sum) | `theories/StatsBook/VarSum.v` | 15 | mechanical |
| P292 (var-tot) | `theories/StatsBook/VarTot.v` | 19 | mechanical |
| P423 (wald-mome) | `theories/StatsBook/WaldMome.v` | 26 | adapted (positivity facts as section lets) |

Notes:

1. (data indexed by `nat -> nat -> nat -> R`; the mean squares and F-statistics defined, the factor sums of squares in their form)
2. (data indexed by `nat -> nat -> nat -> R`, the page's y_ijk; the partition through the deviations and the double-sum laws, no nested lists or default elements)
3. (the shared `duni_mean` and the sum of the first naturals moved here from the Stdlib `StatsLibDUni.v`; `Rlt_0_2` before `field_lra`)
4. (the upstream library's `duni_maxent` moved here over `DuniPmf`, the cross-entropy against the uniform as `H_cross_duni`)
5. (stated of `KL_disc`, `H_cross_disc` and `H_disc` over mass functions, where upstream relates three opaque reals)
6. (`mean`, `sse`, the centred sum, the shift and mean decompositions, the one-way ANOVA sums of squares; sums are `Combinatorics/ListSum`'s `list_sum`)
7. (`range_mean`, `range_sse` as `StatsLibList`'s `mean` and `sse` of the range list, the centred sum, the shift and mean decompositions, the double range-sum laws; for the Stdlib `StatsLibSum.v` and the list lemmas of `StatsLib.v`)
8. (the cell, row, column and grand means of indexed data and the four mean identities; for the Stdlib `StatsLibANOVA.v`)
9. (`C` is `INR` of the kernel's `nat_choose`, not a quotient of factorials; absorption by Pascal's rule and induction; the sum by `Combinatorics/Binomial`'s `binomial_theorem`; mean, factorial moment and variance in the upstream shape without the bound on p)
10. (`H_disc`, `KL_disc`, `H_cross_disc`; Gibbs' inequality through a per-term bound `KL_term_lower`; non-negativity of entropy through `sum_f_R0_nonpos` and `ln_le_0`; `duni_maxent` moved to `DuniMaxent`)

The port-kind column was set by a text heuristic: a proof body that
uses order lemmas, `Req` rewriting, `transport`, or case analysis is
`adapted`; one that closes with `ring_paths`, `field_paths`, or
`field_lra` alone is `mechanical`. Correct a row when you re-read the
file.
