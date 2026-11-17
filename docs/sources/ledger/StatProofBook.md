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
| P377 (anova1-fols) | `theories/StatsBook/Anova1Fols.v` | 79 | adapted (part 1 of P377 only, F in the OLS group means over lists of reals; part 2, the reparametrized form, is `Anova1FolsRepara`) |
| P369 (anova1-ols) | `theories/StatsBook/Anova1Ols.v` | 56 | adapted (`rss` over the kernel's `list_map2`; the group step is `MeanMinimizesSse`; the group means a minimiser for non-empty groups; that they are the only one is `Anova1OlsUnique`) |
| P369 (anova1-ols) | `theories/StatsBook/Anova1OlsUnique.v` | 67 | reproved (2026-11-13: the page's 67 non-blank lines, no Stdlib proof; the uniqueness of the estimates over lists of reals, through `StatsLibList`'s `sse_decomp_mean` in place of the page's derivatives: `anova1_ols_rss_eq`, `anova1_ols_unique`) |
| P377 (anova1-fols), part 2 | `theories/StatsBook/Anova1FolsRepara.v` | 76 | reproved (2026-11-13: the page's 76 non-blank lines, no Stdlib proof; the estimates `μ̂ = ȳ`, `δ̂ᵢ = ȳᵢ - ȳ` defined by P375's formulas, as the page takes them, P375's derivation not formalised: `anova1_f_eq_repara`) |
| P372 (anova2-fme) | `theories/StatsBook/Anova2Fme.v` | 38 | reproved [1] (the statistics for balanced data only, not P372's theorem that `F_A` and `F_B` follow F distributions under `H₀`) |
| P379 (anova2-pss) | `theories/StatsBook/Anova2Pss.v` | 606 | reproved [2] |
| P316 (aicc-aic) | `theories/StatsBook/AiccAic.v` | 141 | reproved (stated as `Un_cv`; the limit from `Un_cv_inv_INR`, the shift and the limit algebra, no epsilon argument) |
| P4 (bayes-th) | `theories/StatsBook/BayesRule.v` | 22 | adapted (`cond_prob` is `StatsLibRatios`'; the probabilities as real numbers; cited P12 (bayes-rule), the odds form, until the citation sweep of 2026-11-12) |
| P4 (bayes-th) | `theories/StatsBook/BayesTh.v` | 63 | adapted (`joints` and `evidence` over the kernel's `list_map2`; `nth'` with bounds for `nth` with a default; P4 states the two-event form, this file the partition form over reals with the evidence defined as the sum, so the law of total probability is not proved) |
| P334 (bern-ent) | `theories/StatsBook/BernEnt.v` | 13 | mechanical (in nats, the entropy the two-term sum over the mass function; P334 states it in bits) |
| P419 (bern-kl) | `theories/StatsBook/BernKl.v` | 18 | mechanical (the first line of P419's (bern-KL-s2), not its final form) |
| P22 (bern-mean) | `theories/StatsBook/BernMean.v` | 13 | mechanical (`E[X]` the two-term sum `StatsLibBern`'s `E_bern`) |
| P96 (bern-pmf) | `theories/StatsBook/BernPmf.v` | 13 | mechanical (proves the two values of `bern_pmf` sum to one; P96's values are `StatsLibBern`'s `bern_pmf_1` and `bern_pmf_0`) |
| P301 (bern-var) | `theories/StatsBook/BernVar.v` | 13 | mechanical (`Var` as `E[X²] - E[X]²` of two-term sums, `StatsLibBern`'s `Var_bern`) |
| P303 (bern-varrange) | `theories/StatsBook/BernVarrange.v` | 31 | adapted (stated of `StatsLibBern`'s `Var_bern` through `BernVar`'s `bern_var`, not a separate definition) |
| P28 (beta-mome) | `theories/StatsBook/BetaMome.v` | 59 | adapted (positivity facts as section lets; two theorems for the pair) |
| P23 (bin-mean) | `theories/StatsBook/BinMean.v` | 13 | mechanical (`E[X]` as `StatsLibPMF`'s `E_disc` over the mass function, not a sum of Bernoulli trials) |
| P97 (bin-pmf) | `theories/StatsBook/BinPmf.v` | 18 | adapted (the formula is the definition `bin_pmf` and is proved a mass function, not P97's theorem about a variable `Bin(n, p)`; the two bounds on p as separate hypotheses) |
| P302 (bin-var) | `theories/StatsBook/BinVar.v` | 13 | mechanical (`Var(X)` as `StatsLibPMF`'s `Var_disc` over the mass function, not a sum of Bernoulli trials) |
| P304 (bin-varrange) | `theories/StatsBook/BinVarrange.v` | 36 | adapted (stated of `Var_disc` through `bin_var` rather than a separate definition) |
| P163 (bf-trans) | `theories/StatsBook/BfTrans.v` | 21 | adapted (`bayes_factor` is `StatsLibRatios`') |
| P143 (bma-der) | `theories/StatsBook/BmaDer.v` | 15 | adapted (two models; P143's sum is a hypothesis; proves only the substitution `p(m₂\|y) = 1 - p(m₁\|y)`) |
| P67 (bma-lme) | `theories/StatsBook/BmaLme.v` | 18 | mechanical (two models; the right-hand side over its common denominator, an identity of reals) |
| P484 (bonf-ineq) | `theories/StatsBook/BonfIneq.v` | 16 | adapted (probabilities as reals; the addition law and `P(A ∪ B) ≤ 1` hypotheses) |
| P483 (bool-ineq) | `theories/StatsBook/BoolIneq.v` | 16 | adapted (two events only, the inductive step of P483's proof, for reals with the addition law and `P(A ∩ B) ≥ 0` hypotheses) |
| P60 (cmi-jcde) | `theories/StatsBook/CmiJcde.v` | 17 | adapted (the last step of P60's proof for reals; P59's relation and the chain rules hypotheses) |
| P58 (cmi-mcde) | `theories/StatsBook/CmiMcde.v` | 17 | mechanical (from P59's relation and the chain rules as hypotheses over reals, not P58's integral proof) |
| P59 (cmi-mjde) | `theories/StatsBook/CmiMjde.v` | 16 | mechanical (from P58's first relation and a chain rule as hypotheses over reals, not P59's integral proof) |
| P119 (cov-corr) | `theories/StatsBook/CovCorr.v` | 19 | mechanical (covariance and standard deviations as reals) |
| P158 (cov-ind) | `theories/StatsBook/CovInd.v` | 15 | mechanical (moments as reals; `E[XY] = E[X]E[Y]` a hypothesis) |
| P118 (cov-mean) | `theories/StatsBook/CovMean.v` | 21 | mechanical (the last step of P118's proof for real moments; the expansion by linearity taken as given) |
| P353 (cov-symm) | `theories/StatsBook/CovSymm.v` | 14 | mechanical (moments as reals, Cov in its partition form) |
| P293 (cov-tot) | `theories/StatsBook/CovTot.v` | 23 | mechanical (the last steps of P293's proof for reals; total expectation and the conditional covariance partition hypotheses) |
| P352 (cov-var) | `theories/StatsBook/CovVar.v` | 14 | mechanical (moments as reals, Cov and Var in their partition forms) |
| P472 (corr-ind) | `theories/StatsBook/CorrInd.v` | 18 | mechanical (moments as reals; `E[XY] = E[X]E[Y]` a hypothesis in place of independence) |
| P300 (corr-range) | `theories/StatsBook/CorrRange.v` | 16 | adapted (the last step of P300's proof: from `0 ≤ 2 ± 2ρ` for a real `ρ`) |
| P299 (corrsamp-z) | `theories/StatsBook/CorrZ.v` | 26 | mechanical (the population analogue of P299, moments as reals; the sample statement is `CorrSampZ`) |
| P299 (corrsamp-z), with D/corr-samp, D/var-samp, D/mean-samp | `theories/StatsBook/CorrSampZ.v` | 21 | reproved (2026-11-13: the page's 21 non-blank lines, no Stdlib proof; samples `nat -> R` of size `n` summed by `sum_range`; `s_x` the square root of the unbiased variance, which the page calls the variance; `1 < n` and non-constant samples assumed) |
| P140 (duni-pmf) | `theories/StatsBook/DuniPmf.v` | 15 | adapted [3] (the formula, at a = 0 and b = n, is the definition `duni_pmf` and is proved a mass function, not P140's theorem about a variable `U(a, b)`) |
| P410 (duni-ent) | `theories/StatsBook/DuniEnt.v` | 24 | adapted (`ln_duni_pmf` by `ln_div`; the sum by `sum_cte`; `H_cross_duni` from `DuniMaxent` since 2026-11-16, fixes S6-37) |
| P411 (duni-maxent) | `theories/StatsBook/DuniMaxent.v` | 14 | adapted [4] |
| P57 (ent-nonneg) | `theories/StatsBook/EntNonneg.v` | 14 | mechanical (since 2026-11-16, fixes S6-37, the positive-mass instance of `EntZero`'s `ent_nonneg0`) |
| P57 (ent-nonneg), P113 (kl-ent), P117 (kl-nonneg), P411 (duni-maxent) | `theories/StatsBook/EntZero.v` | 109 | reproved (2026-11-13: the four pages' 26, 25, 22 and 36 non-blank lines, at `c93146bf`; no Stdlib proof allows a zero mass; masses `≥ 0`, with `q` positive wherever `p` is for the divergence; `0 ln 0 = 0` as `0 * a = 0`; P57 also as a convergent series; P117's equality case term by term through `ln x = x - 1` only at `1`, which the page takes from Gibbs' inequality unproved) |
| P21 (dmi-jce) | `theories/StatsBook/DmiJce.v` | 17 | adapted (P21's last step as real-number algebra from P20's relation and the chain rules as hypotheses, where P21 uses P19; the algebra is `CmiJcde`'s, proved in one line from it) |
| P19 (dmi-mce) | `theories/StatsBook/DmiMce.v` | 17 | adapted (P19's identity as real-number algebra from P20's relation and the chain rules as hypotheses, not from the mass function; the algebra is `CmiMcde`'s, proved in one line from it) |
| P20 (dmi-mje) | `theories/StatsBook/DmiMje.v` | 16 | adapted (P20's identity as real-number algebra from P19's first relation and the chain rule as hypotheses, not from the mass function; the algebra is `CmiMjde`'s, proved in one line from it) |
| P443 (fstat-mll) | `theories/StatsBook/FstatMll.v` | 17 | adapted (2026-11-12, S6-31: the step `exp(ΔMLL)^(2/n) = RSS₀/RSS`, a hypothesis until then, is `RsqMll`'s `rpower_exp_dmll`; page at `c93146bf` read 2026-11-12) |
| P442 (fstat-rsq) | `theories/StatsBook/FstatRsq.v` | 23 | adapted (`rsq` is `StatsLibRatios`'; only `F` through `R²`, not the converse, which is `FstatRsqInv`; `F` in its form through real `TSS` and `RSS`, the constant-only model's `RSS₀ = TSS` not modelled) |
| P442 (fstat-rsq), part 2, with D/fstat, D/tss, D/rss | `theories/StatsBook/FstatRsqInv.v` | 23 | reproved (P442's converse `R² = 1 - 1/(F (p-1)/(n-p) + 1)`, by `field` rather than the page's rearrangements; D/fstat's statistic for a null model with `p₀` regressors; the constant-only model's least-squares fit the mean, its unique minimiser, so `RSS₀` is D/tss's `TSS` over a list; the full model's `RSS` a real number, its design matrix and normal noise not modelled; pages at `c93146bf` read 2026-11-13; upstream lines count the Stdlib `fstat_rsq` proof this file extends) |
| (original, no page) | `theories/StatsBook/GammaMome.v` | 45 | adapted (the Gamma companion of P28; positivity facts as section lets; two theorems for the pair) |
| P470 (ind-self) | `theories/StatsBook/IndSelf.v` | 23 | adapted (the forward direction only, for a real `P(E)` in `[0, 1]` with self-independence as `P(E)² = P(E)`; no event) |
| P113 (kl-ent) | `theories/StatsBook/KlEnt.v` | 24 | reproved [5] (since 2026-11-16, fixes S6-37, the positive-mass instance of `EntZero`'s `kl_ent0`) |
| P117 (kl-nonneg) | `theories/StatsBook/KlNonneg.v` | 17 | mechanical (non-negativity only, masses positive; P117's equality case `KL = 0` iff `P = Q` is `EntZero`'s `kl_zero_iff`; since 2026-11-16, fixes S6-37, the positive-mass instance of `EntZero`'s `kl_nonneg0`) |
| P137 (lbf-der) | `theories/StatsBook/LbfDer.v` | 23 | adapted (`ln_div` in place of `ln_mult`, `ln_Rinv` and `ring`; `bayes_factor` is `StatsLibRatios`', the evidence ratio by definition, so P137's derivation from the posterior odds is not proved, only `ln BF = ln p(y\|m₁) - ln p(y\|m₂)`) |
| P64 (lbf-lme) | `theories/StatsBook/LbfLme.v` | 22 | adapted (`ln_div`) |
| P65 (lfe-lme) | `theories/StatsBook/LfeLme.v` | 15 | mechanical (`ap011` for `subst`; two models in one family, the family evidence by marginal probability not proved, only the substitution `p(y\|m) = exp LME`) |
| P72 (logreg-lonp) | `theories/StatsBook/LogregLonp.v` | 25 | adapted (a step of P72's proof at base `e`, for one number `p`, not its theorem; two order hypotheses for the conjunction; positivity lemmas before `field_lra`) |
| P72 (logreg-lonp), its last step | `theories/StatsBook/LogregPnlo.v` | 19 | adapted (positivity lemmas before `field_lra`; cited to P105 (logreg-pnlo) until 2026-11-12, whose theorem it does not prove: it is P72's last step `b^l / (1 + b^l) = 1 / (1 + b^(-l))` at base `e`) |
| P72 (logreg-lonp), the theorem | `theories/StatsBook/LogregProb.v` | 25 | reproved (P72's theorem for D/logreg's model, unbundled: design matrix, weights, noise and base `b > 0`, `b ≠ 1`, with `Pr(y_i = 1)` strictly between `0` and `1`; the proof divides by `ln b` where the page raises `b` to both sides; page and D/logreg at `c93146bf` read 2026-11-13) |
| P54 (mean-mono) | `theories/StatsBook/MeanMono.v` | 15 | adapted (P54's last step only, linearity and non-negativity of `E(Y - X)` as hypotheses on real numbers) |
| (original, no page) | `theories/StatsBook/MeanMinimizesSse.v` | 111 | adapted (the list lemmas moved to `StatsLibList`) |
| P469 (mean-mse) | `theories/StatsBook/MeanMse.v` | 31 | adapted (moments as real numbers, no variable; a minimiser, not the unique one; restated: the unused variance hypothesis dropped; `Rle_0_sqr` and `Rplus_le_compat_l` for `lra`) |
| P55 (mean-mult) | `theories/StatsBook/MeanMult.v` | 26 | mechanical (nothing of part 1, whose statement as its own hypothesis was deleted 2026-11-12, S6-32; of part 2 only the arithmetic `1/2 ≠ 1/4`, the dependent Bernoulli variables not modelled) |
| P167 (momcent-1st) | `theories/StatsBook/MomcentFirst.v` | 13 | mechanical (the last step `E X - E X = 0` only, `E X` a real number; the linearity step not proved) |
| P173 (momcent-2nd) | `theories/StatsBook/MomcentSecond.v` | 19 | adapted (the centred form is `StatsLibCov`'s `var_centered`, also used by `VarMean`; moments as real numbers, the variance as `E X² - (E X)²`, the linearity step not proved) |
| P171 (momraw-1st) | `theories/StatsBook/MomrawFirst.v` | 17 | mechanical (`momraw1 E_X = E_X - 0`, the centring outside the expectation; `E X` a real number) |
| P172 (momraw-2nd) | `theories/StatsBook/MomrawSecond.v` | 14 | mechanical (moments as real numbers, the variance as `E X² - (E X)²`, so the rearrangement only; `σ(X)²` not stated) |
| P5 (mse-bnv) | `theories/StatsBook/MseBnv.v` | 21 | mechanical (the estimator's moments as real numbers, the MSE as its expansion after linearity, the variance as `E θ̂² - (E θ̂)²`; the algebra only) |
| P74 (pmp-bf) | `theories/StatsBook/PmpBf.v` | 18 | mechanical (two models besides `m₀`; the posterior as P139's formula, P74's first step, not proved) |
| P139 (pmp-der) | `theories/StatsBook/PmpDer.v` | 15 | mechanical (two models; the posterior as `p(y\|m₁) p(m₁) / p(y)` with `p(y)` the sum a hypothesis, so the substitution only; Bayes' theorem not proved) |
| P73 (pmp-lbf) | `theories/StatsBook/PmpLbf.v` | 35 | adapted (the two-model odds lemma is `pmp_bf_equal_priors`, proved by path algebra in place of `lra`) |
| P66 (pmp-lme) | `theories/StatsBook/PmpLme.v` | 16 | mechanical (`ap011` for `subst`) |
| P247 (prob-add) | `theories/StatsBook/ProbAdd.v` | 15 | mechanical (probabilities as real numbers, the two instances of the third axiom hypotheses; P247's last step) |
| P245 (prob-comp) | `theories/StatsBook/ProbComp.v` | 13 | adapted (probabilities as real numbers, `P(A) + P(Aᶜ) = 1` a hypothesis; the rearrangement only) |
| P244 (prob-emp) | `theories/StatsBook/ProbEmp.v` | 15 | mechanical (probabilities as real numbers, finite additivity `P(A) = P(A) + P(∅)` a hypothesis, where P244 argues by countable additivity) |
| P242 (prob-exc) | `theories/StatsBook/ProbExc.v` | 15 | adapted (the last step of P242's proof for probabilities as real numbers, the addition law a hypothesis; not its theorem) |
| P241 (prob-ind) | `theories/StatsBook/ProbInd.v` | 25 | adapted (probabilities as real numbers: independence the product hypothesis, `cond_prob` `StatsLibRatios`' ratio, in place of a local `cond_prob_ind`, the denominators non-zero by hypothesis) |
| P243 (prob-mon) | `theories/StatsBook/ProbMon.v` | 16 | adapted (the last step of P243's proof for probabilities as real numbers, `P(B) = P(A) + P(B \ A)` a hypothesis; not its theorem) |
| P246 (prob-range) | `theories/StatsBook/ProbRange.v` | 16 | adapted (the last step of P246's proof for probabilities as real numbers, the first axiom and the complement law hypotheses; not its theorem) |
| P14 (rsq-mll) | `theories/StatsBook/RsqMll.v` | 16 | adapted (2026-11-12, S6-31: `mll_rss`, the MLL through RSS of P/mlr-mll, a definition whose derivation is not proved; the step `exp(ΔMLL)^(-2/n) = RSS/TSS`, a hypothesis until then, proved with `Rpower`; page at `c93146bf` read 2026-11-12) |
| P440 (rsq-resvar) | `theories/StatsBook/RsqResvar.v` | 25 | adapted (`RSS`, `TSS` as real numbers, the page's definitions of `σ̂²` and `s²` hypotheses, no regression; `rsq` is `StatsLibRatios`', in place of a local `rsq_rss`) |
| P407 (skew-mean) | `theories/StatsBook/SkewMean.v` | 23 | adapted (moments as real numbers, no variable; the expansion by linearity the definition `skew_centered`) |
| P271 (slr-ols), with P275 (slr-comp), P279 (slr-corr), D/cov-samp | `theories/StatsBook/SlrOls.v` | 111 | reproved (2026-11-13: P271's 111 non-blank lines, no Stdlib proof; data `nat -> R` of size `n` with `CorrSampZ`'s sample statistics; the estimates shown the unique minimiser of the RSS by its decomposition, not by the page's derivatives; P275 and P279 for these estimates; `1 < n` and `x` not constant assumed; the normal noise unused) |
| P275 (slr-comp) | `theories/StatsBook/SlrComp.v` | 14 | adapted (real numbers, the OLS intercept of P/slr-ols a hypothesis; no data or regression) |
| P279 (slr-corr) | `theories/StatsBook/SlrCorr.v` | 16 | adapted (real numbers, the OLS slope of P/slr-ols and `s_xy = s_x r_xy s_y` hypotheses; no data or regression) |
| P273 (slr-olsvar) | `theories/StatsBook/SlrOlsvar.v` | 190 | adapted (no random variable: the variance of a weighted sum of independent observations the definition `σ² Σ wᵢ²`, the estimates as the proof's weights, `(n-1) s_x²` as `s_xx`; a section of positivity facts; the weight sums as lemmas; `list_map2_snd` for `map2_snd_only`) |
| P444 (snr-mll) | `theories/StatsBook/SnrMll.v` | 17 | adapted (2026-11-12, S6-31: ΔMLL through `RsqMll`'s `mll_rss`, the step a hypothesis until then; `R²/(1 - R²)` as `ESS/RSS`, the signal-mean condition not stated; page at `c93146bf` read 2026-11-12) |
| P63 (snr-rsq) | `theories/StatsBook/SnrRsq.v` | 23 | adapted (the last steps of P63's proof for sums of squares as real numbers: SNR as `ESS/RSS`, the form the signal-mean condition gives, not stated; no regression) |
| (shared library) | `theories/StatsBook/StatsLibCov.v` | 16 | adapted (`var_centered`, defined in `VarMean` and `MomcentSecond` upstream, moved here) |
| (shared library) | `theories/StatsBook/StatsLibRatios.v` | 0 | adapted (`cond_prob`, `bayes_factor` and `rsq`, each defined in two page files upstream, defined once) |
| (shared library) | `theories/StatsBook/StatsLibList.v` | 163 | adapted [6] |
| (shared library) | `theories/StatsBook/StatsLibRange.v` | 71 | adapted [7] |
| (shared library) | `theories/StatsBook/Anova2Means.v` | 65 | reproved [8] |
| (shared library) | `theories/StatsBook/StatsLibPMF.v` | 115 | adapted (`E_disc`, `Var_disc` over `Reals/Sum`'s `sum_f_R0`; the variance centred by linearity) |
| (shared library) | `theories/StatsBook/StatsLibBern.v` | 32 | adapted (`bern_pmf` over `Reals/Pow`, `H_bern` over `Analysis/Ln`, computing examples) |
| (shared library) | `theories/StatsBook/StatsLibBin.v` | 147 | reproved [9] |
| (shared library) | `theories/StatsBook/StatsLibEntropy.v` | 131 | adapted [10] |
| P130 (var-add) | `theories/StatsBook/VarAdd.v` | 17 | adapted (moments as real numbers, no variable; the expansions by linearity in the statement; independence as `E[XY] = E[X] E[Y]`) |
| P124 (var-const) | `theories/StatsBook/VarConst.v` | 14 | adapted (the first part only, `Var(a) = 0`, with `E[a] = a`, `E[a²] = a²` in the statement; `Var(X) = 0 ⇒ X` constant not proved) |
| P126 (var-inv) | `theories/StatsBook/VarInv.v` | 14 | adapted (moments as real numbers, no variable; the expansions by linearity in the statement) |
| P129 (var-lincomb) | `theories/StatsBook/VarLincomb.v` | 15 | adapted (moments as real numbers, no variable; the expansions by linearity in the statement) |
| P104 (var-mean) | `theories/StatsBook/VarMean.v` | 20 | adapted (moments as real numbers, no variable; `var_centered`, the expansion by linearity, is `StatsLibCov`'s; the statement is `MomcentSecond`'s, proved in one line from it) |
| P123 (var-nonneg) | `theories/StatsBook/VarNonneg.v` | 17 | adapted (moments as real numbers, no variable; `E[X]² ≤ E[X²]`, the conclusion rearranged, a hypothesis; P123's argument not formalised) |
| P127 (var-scal) | `theories/StatsBook/VarScal.v` | 14 | adapted (moments as real numbers, no variable; the expansions by linearity in the statement) |
| P128 (var-sum) | `theories/StatsBook/VarSum.v` | 15 | adapted (moments as real numbers, no variable; the expansions by linearity in the statement) |
| P292 (var-tot) | `theories/StatsBook/VarTot.v` | 19 | adapted (the algebra of P292's proof, moments as real numbers; the two uses of the law of total expectation hypotheses; no conditional expectation) |
| P423 (wald-mome) | `theories/StatsBook/WaldMome.v` | 26 | adapted (positivity facts as section lets; 2026-11-13: header's author corrected to the page's, Thomas J. Faulkenberry) |
| P423 (wald-mome), with D/mean-samp, D/var-samp | `theories/StatsBook/WaldMomeEst.v` | 58 | reproved (2026-11-13: the page's 58 non-blank lines, no Stdlib proof; the sample `nat -> R` of size `n` with `CorrSampZ`'s `smean`, `svar_unb`; the Wald mean and variance `WaldMome`'s formulas, the distribution not formalised; the converse `wald_mome_solves` added) |

Notes:

1. (data indexed by `nat -> nat -> nat -> R`; the mean squares and F-statistics defined, the factor sums of squares in their form)
2. (data indexed by `nat -> nat -> nat -> R`, the page's y_ijk; the partition through the deviations and the double-sum laws, no nested lists or default elements)
3. (the shared `duni_mean` and the sum of the first naturals moved here from the Stdlib `StatsLibDUni.v`; `Rlt_0_2` before `field_lra`)
4. (the upstream library's `duni_maxent` moved here over `DuniPmf`, the cross-entropy against the uniform as `H_cross_duni`; since 2026-11-16 (fixes S6-37) the theorem is `EntZero`'s `duni_maxent0` for positive masses, and `H_cross_duni` is in `DuniEnt`)
5. (stated of `KL_disc`, `H_cross_disc` and `H_disc` over mass functions, where upstream relates three opaque reals)
6. (`mean`, `sse`, the centred sum, the shift and mean decompositions, the one-way ANOVA sums of squares; sums are `Combinatorics/ListSum`'s `list_sum`)
7. (`range_mean`, `range_sse` as `StatsLibList`'s `mean` and `sse` of the range list, the centred sum, the shift and mean decompositions, the double range-sum laws; for the Stdlib `StatsLibSum.v` and the list lemmas of `StatsLib.v`)
8. (the cell, row, column and grand means of indexed data and the four mean identities; for the Stdlib `StatsLibANOVA.v`)
9. (`C` is `INR` of the kernel's `nat_choose`, not a quotient of factorials; absorption by Pascal's rule and induction; the sum by `Combinatorics/Binomial`'s `binomial_theorem`; mean, factorial moment and variance in the upstream shape without the bound on p)
10. (`H_disc`, `KL_disc`, `H_cross_disc`; Gibbs' inequality through a per-term bound `KL_term_lower`; non-negativity of entropy through `sum_f_R0_nonpos` and `ln_le_0`; `duni_maxent` moved to `DuniMaxent`. Since 2026-11-16 (fixes S6-37) the file keeps the definitions, `sum_f_R0_nonpos` and `KL_term_lower`; the positive-mass `KL_eq_Hcross_minus_H`, `H_disc_nonneg` and `KL_disc_nonneg` gave way to `EntZero`'s general theorems)

The port-kind column was set by a text heuristic: a proof body that
uses order lemmas, `Req` rewriting, `transport`, or case analysis is
`adapted`; one that closes with `ring_paths`, `field_paths`, or
`field_lra` alone is `mechanical`. Correct a row when you re-read the
file.
