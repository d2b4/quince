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

The port-kind column was set by a text heuristic: a proof body that
uses order lemmas, `Req` rewriting, `transport`, or case analysis is
`adapted`; one that closes with `ring_paths`, `field_paths`, or
`field_lra` alone is `mechanical`. Correct a file's `Provenance:` line
when you re-read the file.

| StatProofBook ID | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| P316 (aicc-aic) | `theories/StatsBook/AiccAic.v` | 141 | reproved |
| P315 (aicc-mll) | `theories/StatsBook/AiccMll.v` | 24 | adapted |
| P370 (anova1-f) | `theories/StatsBook/Anova1F.v` | 58 | reproved |
| P377 (anova1-fols) | `theories/StatsBook/Anova1Fols.v` | 79 | adapted |
| P377 (anova1-fols), part 2 | `theories/StatsBook/Anova1FolsRepara.v` | 76 | reproved |
| P369 (anova1-ols) | `theories/StatsBook/Anova1Ols.v` | 56 | adapted |
| P369 (anova1-ols) | `theories/StatsBook/Anova1OlsUnique.v` | 67 | reproved |
| P372 (anova2-fme) | `theories/StatsBook/Anova2Fme.v` | 38 | reproved |
| (shared library) | `theories/StatsBook/Anova2Means.v` | 65 | reproved |
| P379 (anova2-pss) | `theories/StatsBook/Anova2Pss.v` | 606 | reproved |
| P4 (bayes-th) | `theories/StatsBook/BayesRule.v` | 22 | adapted |
| P4 (bayes-th) | `theories/StatsBook/BayesTh.v` | 63 | adapted |
| P334 (bern-ent) | `theories/StatsBook/BernEnt.v` | 13 | mechanical |
| P419 (bern-kl) | `theories/StatsBook/BernKl.v` | 18 | mechanical |
| P22 (bern-mean) | `theories/StatsBook/BernMean.v` | 13 | mechanical |
| P96 (bern-pmf) | `theories/StatsBook/BernPmf.v` | 13 | mechanical |
| P301 (bern-var) | `theories/StatsBook/BernVar.v` | 13 | mechanical |
| P303 (bern-varrange) | `theories/StatsBook/BernVarrange.v` | 31 | adapted |
| P28 (beta-mome) | `theories/StatsBook/BetaMome.v` | 59 | adapted |
| P163 (bf-trans) | `theories/StatsBook/BfTrans.v` | 21 | adapted |
| P23 (bin-mean) | `theories/StatsBook/BinMean.v` | 13 | mechanical |
| P97 (bin-pmf) | `theories/StatsBook/BinPmf.v` | 18 | adapted |
| P302 (bin-var) | `theories/StatsBook/BinVar.v` | 13 | mechanical |
| P304 (bin-varrange) | `theories/StatsBook/BinVarrange.v` | 36 | adapted |
| P143 (bma-der) | `theories/StatsBook/BmaDer.v` | 15 | adapted |
| P67 (bma-lme) | `theories/StatsBook/BmaLme.v` | 18 | mechanical |
| P484 (bonf-ineq) | `theories/StatsBook/BonfIneq.v` | 16 | adapted |
| P483 (bool-ineq) | `theories/StatsBook/BoolIneq.v` | 16 | adapted |
| P60 (cmi-jcde) | `theories/StatsBook/CmiJcde.v` | 17 | adapted |
| P58 (cmi-mcde) | `theories/StatsBook/CmiMcde.v` | 17 | mechanical |
| P59 (cmi-mjde) | `theories/StatsBook/CmiMjde.v` | 16 | mechanical |
| P472 (corr-ind) | `theories/StatsBook/CorrInd.v` | 18 | mechanical |
| P300 (corr-range) | `theories/StatsBook/CorrRange.v` | 16 | adapted |
| P299 (corrsamp-z), with D/corr-samp, D/var-samp, D/mean-samp | `theories/StatsBook/CorrSampZ.v` | 21 | reproved |
| P299 (corrsamp-z) | `theories/StatsBook/CorrZ.v` | 26 | mechanical |
| P119 (cov-corr) | `theories/StatsBook/CovCorr.v` | 19 | mechanical |
| P158 (cov-ind) | `theories/StatsBook/CovInd.v` | 15 | mechanical |
| P118 (cov-mean) | `theories/StatsBook/CovMean.v` | 21 | mechanical |
| P353 (cov-symm) | `theories/StatsBook/CovSymm.v` | 14 | mechanical |
| P293 (cov-tot) | `theories/StatsBook/CovTot.v` | 23 | mechanical |
| P352 (cov-var) | `theories/StatsBook/CovVar.v` | 14 | mechanical |
| P21 (dmi-jce) | `theories/StatsBook/DmiJce.v` | 17 | adapted |
| P19 (dmi-mce) | `theories/StatsBook/DmiMce.v` | 17 | adapted |
| P20 (dmi-mje) | `theories/StatsBook/DmiMje.v` | 16 | adapted |
| P410 (duni-ent) | `theories/StatsBook/DuniEnt.v` | 24 | adapted |
| P411 (duni-maxent) | `theories/StatsBook/DuniMaxent.v` | 14 | adapted |
| P140 (duni-pmf) | `theories/StatsBook/DuniPmf.v` | 15 | adapted |
| P57 (ent-nonneg) | `theories/StatsBook/EntNonneg.v` | 14 | mechanical |
| P57 (ent-nonneg), P113 (kl-ent), P117 (kl-nonneg), P411 (duni-maxent) | `theories/StatsBook/EntZero.v` | 109 | reproved |
| P443 (fstat-mll) | `theories/StatsBook/FstatMll.v` | 17 | adapted |
| P442 (fstat-rsq) | `theories/StatsBook/FstatRsq.v` | 23 | adapted |
| P442 (fstat-rsq), part 2, with D/fstat, D/tss, D/rss | `theories/StatsBook/FstatRsqInv.v` | 23 | reproved |
| (original, no page) | `theories/StatsBook/GammaMome.v` | 45 | adapted |
| P470 (ind-self) | `theories/StatsBook/IndSelf.v` | 23 | adapted |
| P113 (kl-ent) | `theories/StatsBook/KlEnt.v` | 24 | reproved |
| P117 (kl-nonneg) | `theories/StatsBook/KlNonneg.v` | 17 | mechanical |
| P137 (lbf-der) | `theories/StatsBook/LbfDer.v` | 23 | adapted |
| P64 (lbf-lme) | `theories/StatsBook/LbfLme.v` | 22 | adapted |
| P65 (lfe-lme) | `theories/StatsBook/LfeLme.v` | 15 | mechanical |
| P72 (logreg-lonp) | `theories/StatsBook/LogregLonp.v` | 25 | adapted |
| P72 (logreg-lonp), its last step | `theories/StatsBook/LogregPnlo.v` | 19 | adapted |
| P72 (logreg-lonp), the theorem | `theories/StatsBook/LogregProb.v` | 25 | reproved |
| (original, no page) | `theories/StatsBook/MeanMinimizesSse.v` | 111 | adapted |
| P54 (mean-mono) | `theories/StatsBook/MeanMono.v` | 15 | adapted |
| P469 (mean-mse) | `theories/StatsBook/MeanMse.v` | 31 | adapted |
| P55 (mean-mult) | `theories/StatsBook/MeanMult.v` | 26 | mechanical |
| P167 (momcent-1st) | `theories/StatsBook/MomcentFirst.v` | 13 | mechanical |
| P173 (momcent-2nd) | `theories/StatsBook/MomcentSecond.v` | 19 | adapted |
| P171 (momraw-1st) | `theories/StatsBook/MomrawFirst.v` | 17 | mechanical |
| P172 (momraw-2nd) | `theories/StatsBook/MomrawSecond.v` | 14 | mechanical |
| P5 (mse-bnv) | `theories/StatsBook/MseBnv.v` | 21 | mechanical |
| P74 (pmp-bf) | `theories/StatsBook/PmpBf.v` | 18 | mechanical |
| P139 (pmp-der) | `theories/StatsBook/PmpDer.v` | 15 | mechanical |
| P73 (pmp-lbf) | `theories/StatsBook/PmpLbf.v` | 35 | adapted |
| P66 (pmp-lme) | `theories/StatsBook/PmpLme.v` | 16 | mechanical |
| P247 (prob-add) | `theories/StatsBook/ProbAdd.v` | 15 | mechanical |
| P245 (prob-comp) | `theories/StatsBook/ProbComp.v` | 13 | adapted |
| P244 (prob-emp) | `theories/StatsBook/ProbEmp.v` | 15 | mechanical |
| P242 (prob-exc) | `theories/StatsBook/ProbExc.v` | 15 | adapted |
| P241 (prob-ind) | `theories/StatsBook/ProbInd.v` | 25 | adapted |
| P243 (prob-mon) | `theories/StatsBook/ProbMon.v` | 16 | adapted |
| P246 (prob-range) | `theories/StatsBook/ProbRange.v` | 16 | adapted |
| P14 (rsq-mll) | `theories/StatsBook/RsqMll.v` | 16 | adapted |
| P440 (rsq-resvar) | `theories/StatsBook/RsqResvar.v` | 25 | adapted |
| P407 (skew-mean) | `theories/StatsBook/SkewMean.v` | 23 | adapted |
| P275 (slr-comp) | `theories/StatsBook/SlrComp.v` | 14 | adapted |
| P279 (slr-corr) | `theories/StatsBook/SlrCorr.v` | 16 | adapted |
| P271 (slr-ols), with P275 (slr-comp), P279 (slr-corr), D/cov-samp | `theories/StatsBook/SlrOls.v` | 111 | reproved |
| P273 (slr-olsvar) | `theories/StatsBook/SlrOlsvar.v` | 190 | adapted |
| P444 (snr-mll) | `theories/StatsBook/SnrMll.v` | 17 | adapted |
| P63 (snr-rsq) | `theories/StatsBook/SnrRsq.v` | 23 | adapted |
| (shared library) | `theories/StatsBook/StatsLibBern.v` | 32 | adapted |
| (shared library) | `theories/StatsBook/StatsLibBin.v` | 147 | reproved |
| (shared library) | `theories/StatsBook/StatsLibCov.v` | 16 | adapted |
| (shared library) | `theories/StatsBook/StatsLibEntropy.v` | 131 | adapted |
| (shared library) | `theories/StatsBook/StatsLibList.v` | 163 | adapted |
| (shared library) | `theories/StatsBook/StatsLibPMF.v` | 115 | adapted |
| (shared library) | `theories/StatsBook/StatsLibRange.v` | 71 | adapted |
| (shared library) | `theories/StatsBook/StatsLibRatios.v` | 0 | adapted |
| P130 (var-add) | `theories/StatsBook/VarAdd.v` | 17 | adapted |
| P124 (var-const) | `theories/StatsBook/VarConst.v` | 14 | adapted |
| P126 (var-inv) | `theories/StatsBook/VarInv.v` | 14 | adapted |
| P129 (var-lincomb) | `theories/StatsBook/VarLincomb.v` | 15 | adapted |
| P104 (var-mean) | `theories/StatsBook/VarMean.v` | 20 | adapted |
| P123 (var-nonneg) | `theories/StatsBook/VarNonneg.v` | 17 | adapted |
| P127 (var-scal) | `theories/StatsBook/VarScal.v` | 14 | adapted |
| P128 (var-sum) | `theories/StatsBook/VarSum.v` | 15 | adapted |
| P292 (var-tot) | `theories/StatsBook/VarTot.v` | 19 | adapted |
| P423 (wald-mome) | `theories/StatsBook/WaldMome.v` | 26 | adapted |
| P423 (wald-mome), with D/mean-samp, D/var-samp | `theories/StatsBook/WaldMomeEst.v` | 58 | reproved |
