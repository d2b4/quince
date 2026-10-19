# Source ledger

Where every file in `theories/` came from. One section per source; one
row per file. Line counts are `wc -l` on the day the row was added,
2026-10-16 for the first rows. Port kind:
`mechanical` (imports and tactic names changed only), `adapted` (same
proof shape with new helper lemmas), `reproved` (different proof),
`original` (no upstream proof). The port kind describes the proof, not
the statement. When the statement differs from the source's (a
hypothesis added or dropped, data added, a definition changed), the
note in parentheses begins with `restated:` and says what changed and
why. The marker was introduced on 2026-10-17 and applied to the rows
whose notes already described a change of statement; older rows may
describe one in free text without it.

A row's note says what a reader of the provenance needs: the
`restated:` change, a statement list taken from another source, or a
helper the port added. It does not list the file's declarations; the
file and its header hold them. Sessions read this ledger in ranges and
append to one section at a time, so a row stays on one readable line.

The first 41 files were ported in an earlier, private experiment and
moved here on 2026-10-16 under the `Quince` namespace.

## StatProofBook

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

| StatProofBook ID | Quince file | Upstream lines | Quince lines | Port kind |
| --- | --- | --- | --- | --- |
| P315 (aicc-mll) | `theories/StatsBook/AiccMll.v` | 24 | 34 | adapted |
| P370 (anova1-f) | `theories/StatsBook/Anova1F.v` | 58 | 46 | reproved (restated: the non-empty-groups hypothesis dropped; the per-group decomposition through `list_sum_map_ext`) |
| P377 (anova1-fols) | `theories/StatsBook/Anova1Fols.v` | 79 | 58 | adapted |
| P369 (anova1-ols) | `theories/StatsBook/Anova1Ols.v` | 56 | 46 | adapted (`rss` over the kernel's `list_map2`; the group step is `MeanMinimizesSse`) |
| P372 (anova2-fme) | `theories/StatsBook/Anova2Fme.v` | 38 | 57 | reproved (data indexed by `nat -> nat -> nat -> R`; the mean squares and F-statistics defined, the factor sums of squares in their form) |
| P379 (anova2-pss) | `theories/StatsBook/Anova2Pss.v` | 606 | 173 | reproved (data indexed by `nat -> nat -> nat -> R`, the page's y_ijk; the partition through the deviations and the double-sum laws, no nested lists or default elements) |
| P316 (aicc-aic) | `theories/StatsBook/AiccAic.v` | 141 | 54 | reproved (stated as `Un_cv`; the limit from `Un_cv_inv_INR`, the shift and the limit algebra, no epsilon argument) |
| P12 (bayes-rule) | `theories/StatsBook/BayesRule.v` | 22 | 28 | mechanical |
| P4 (bayes-th) | `theories/StatsBook/BayesTh.v` | 63 | 61 | adapted (`joints` and `evidence` over the kernel's `list_map2`; `nth'` with bounds for `nth` with a default) |
| P334 (bern-ent) | `theories/StatsBook/BernEnt.v` | 13 | 21 | mechanical |
| P419 (bern-kl) | `theories/StatsBook/BernKl.v` | 18 | 31 | mechanical |
| P22 (bern-mean) | `theories/StatsBook/BernMean.v` | 13 | 19 | mechanical |
| P96 (bern-pmf) | `theories/StatsBook/BernPmf.v` | 13 | 20 | mechanical |
| P301 (bern-var) | `theories/StatsBook/BernVar.v` | 13 | 20 | mechanical |
| P303 (bern-varrange) | `theories/StatsBook/BernVarrange.v` | 31 | 113 | adapted |
| P28 (beta-mome) | `theories/StatsBook/BetaMome.v` | 59 | 58 | adapted (positivity facts as section lets; two theorems for the pair) |
| P23 (bin-mean) | `theories/StatsBook/BinMean.v` | 13 | 20 | mechanical |
| P97 (bin-pmf) | `theories/StatsBook/BinPmf.v` | 18 | 24 | adapted (the two bounds on p as separate hypotheses) |
| P302 (bin-var) | `theories/StatsBook/BinVar.v` | 13 | 20 | mechanical |
| P304 (bin-varrange) | `theories/StatsBook/BinVarrange.v` | 36 | 31 | adapted (stated of `Var_disc` through `bin_var` rather than a separate definition) |
| P163 (bf-trans) | `theories/StatsBook/BfTrans.v` | 21 | 27 | mechanical |
| P143 (bma-der) | `theories/StatsBook/BmaDer.v` | 15 | 32 | adapted |
| P67 (bma-lme) | `theories/StatsBook/BmaLme.v` | 18 | 30 | mechanical |
| P484 (bonf-ineq) | `theories/StatsBook/BonfIneq.v` | 16 | 30 | adapted |
| P483 (bool-ineq) | `theories/StatsBook/BoolIneq.v` | 16 | 52 | adapted |
| P60 (cmi-jcde) | `theories/StatsBook/CmiJcde.v` | 17 | 32 | adapted |
| P58 (cmi-mcde) | `theories/StatsBook/CmiMcde.v` | 17 | 28 | mechanical |
| P59 (cmi-mjde) | `theories/StatsBook/CmiMjde.v` | 16 | 25 | mechanical |
| P119 (cov-corr) | `theories/StatsBook/CovCorr.v` | 19 | 24 | mechanical |
| P158 (cov-ind) | `theories/StatsBook/CovInd.v` | 15 | 28 | mechanical |
| P118 (cov-mean) | `theories/StatsBook/CovMean.v` | 21 | 30 | mechanical |
| P353 (cov-symm) | `theories/StatsBook/CovSymm.v` | 14 | 22 | mechanical |
| P293 (cov-tot) | `theories/StatsBook/CovTot.v` | 23 | 31 | mechanical |
| P352 (cov-var) | `theories/StatsBook/CovVar.v` | 14 | 23 | mechanical |
| P472 (corr-ind) | `theories/StatsBook/CorrInd.v` | 18 | 28 | mechanical |
| P300 (corr-range) | `theories/StatsBook/CorrRange.v` | 16 | 66 | adapted |
| P299 (corrsamp-z) | `theories/StatsBook/CorrZ.v` | 26 | 35 | mechanical |
| P140 (duni-pmf) | `theories/StatsBook/DuniPmf.v` | 15 | 54 | adapted (the shared `duni_mean` and the sum of the first naturals moved here from the Stdlib `StatsLibDUni.v`; `Rlt_0_2` before `field_lra`) |
| P410 (duni-ent) | `theories/StatsBook/DuniEnt.v` | 24 | 33 | adapted (`ln_duni_pmf` by `ln_div`; the sum by `sum_cte`) |
| P411 (duni-maxent) | `theories/StatsBook/DuniMaxent.v` | 14 | 43 | adapted (the upstream library's `duni_maxent` moved here over `DuniPmf`, the cross-entropy against the uniform as `H_cross_duni`) |
| P57 (ent-nonneg) | `theories/StatsBook/EntNonneg.v` | 14 | 22 | mechanical |
| P21 (dmi-jce) | `theories/StatsBook/DmiJce.v` | 17 | 31 | adapted |
| P19 (dmi-mce) | `theories/StatsBook/DmiMce.v` | 17 | 27 | mechanical |
| P20 (dmi-mje) | `theories/StatsBook/DmiMje.v` | 16 | 24 | mechanical |
| P443 (fstat-mll) | `theories/StatsBook/FstatMll.v` | 17 | 27 | mechanical |
| P442 (fstat-rsq) | `theories/StatsBook/FstatRsq.v` | 23 | 41 | adapted |
| (original, no page) | `theories/StatsBook/GammaMome.v` | 45 | 50 | adapted (the Gamma companion of P28; positivity facts as section lets; two theorems for the pair) |
| P470 (ind-self) | `theories/StatsBook/IndSelf.v` | 23 | 32 | adapted |
| P113 (kl-ent) | `theories/StatsBook/KlEnt.v` | 24 | 23 | reproved (stated of `KL_disc`, `H_cross_disc` and `H_disc` over mass functions, where upstream relates three opaque reals) |
| P117 (kl-nonneg) | `theories/StatsBook/KlNonneg.v` | 17 | 23 | mechanical |
| P137 (lbf-der) | `theories/StatsBook/LbfDer.v` | 23 | 34 | adapted (`ln_div` in place of `ln_mult`, `ln_Rinv` and `ring`) |
| P64 (lbf-lme) | `theories/StatsBook/LbfLme.v` | 22 | 33 | adapted (`ln_div`) |
| P65 (lfe-lme) | `theories/StatsBook/LfeLme.v` | 15 | 28 | mechanical (`ap011` for `subst`) |
| P72 (logreg-lonp) | `theories/StatsBook/LogregLonp.v` | 25 | 36 | adapted (two order hypotheses for the conjunction; positivity lemmas before `field_lra`) |
| P105 (logreg-pnlo) | `theories/StatsBook/LogregPnlo.v` | 19 | 30 | adapted (positivity lemmas before `field_lra`) |
| P53 (mean-lin) | `theories/StatsBook/MeanLin.v` | 25 | 30 | mechanical |
| P54 (mean-mono) | `theories/StatsBook/MeanMono.v` | 15 | 28 | adapted |
| (original, no page) | `theories/StatsBook/MeanMinimizesSse.v` | 111 | 31 | adapted (the list lemmas moved to `StatsLibList`) |
| P469 (mean-mse) | `theories/StatsBook/MeanMse.v` | 31 | 40 | adapted (restated: the unused variance hypothesis dropped; `Rle_0_sqr` and `Rplus_le_compat_l` for `lra`) |
| P55 (mean-mult) | `theories/StatsBook/MeanMult.v` | 26 | 77 | mechanical |
| P52 (mean-nonneg) | `theories/StatsBook/MeanNonneg.v` | 15 | 24 | mechanical |
| P291 (mean-tot) | `theories/StatsBook/MeanTot.v` | 15 | 24 | mechanical |
| P167 (momcent-1st) | `theories/StatsBook/MomcentFirst.v` | 13 | 22 | mechanical |
| P173 (momcent-2nd) | `theories/StatsBook/MomcentSecond.v` | 19 | 28 | mechanical |
| P171 (momraw-1st) | `theories/StatsBook/MomrawFirst.v` | 17 | 26 | mechanical |
| P172 (momraw-2nd) | `theories/StatsBook/MomrawSecond.v` | 14 | 24 | mechanical |
| P5 (mse-bnv) | `theories/StatsBook/MseBnv.v` | 21 | 30 | mechanical |
| P74 (pmp-bf) | `theories/StatsBook/PmpBf.v` | 18 | 27 | mechanical |
| P139 (pmp-der) | `theories/StatsBook/PmpDer.v` | 15 | 25 | mechanical |
| P73 (pmp-lbf) | `theories/StatsBook/PmpLbf.v` | 35 | 49 | adapted (the two-model odds lemma is `pmp_bf_equal_priors`, proved by path algebra in place of `lra`) |
| P66 (pmp-lme) | `theories/StatsBook/PmpLme.v` | 16 | 30 | mechanical (`ap011` for `subst`) |
| P247 (prob-add) | `theories/StatsBook/ProbAdd.v` | 15 | 41 | mechanical |
| P245 (prob-comp) | `theories/StatsBook/ProbComp.v` | 13 | 41 | adapted |
| P244 (prob-emp) | `theories/StatsBook/ProbEmp.v` | 15 | 34 | mechanical |
| P242 (prob-exc) | `theories/StatsBook/ProbExc.v` | 15 | 34 | mechanical |
| P249 (prob-exh) | `theories/StatsBook/ProbExh.v` | 21 | 30 | mechanical |
| P319 (prob-exh2) | `theories/StatsBook/ProbExh2.v` | 14 | 23 | mechanical |
| P241 (prob-ind) | `theories/StatsBook/ProbInd.v` | 25 | 36 | adapted |
| P243 (prob-mon) | `theories/StatsBook/ProbMon.v` | 16 | 24 | adapted |
| P246 (prob-range) | `theories/StatsBook/ProbRange.v` | 16 | 30 | adapted |
| P248 (prob-tot) | `theories/StatsBook/ProbTot.v` | 14 | 22 | mechanical |
| P14 (rsq-mll) | `theories/StatsBook/RsqMll.v` | 16 | 25 | mechanical |
| P440 (rsq-resvar) | `theories/StatsBook/RsqResvar.v` | 25 | 31 | mechanical |
| P407 (skew-mean) | `theories/StatsBook/SkewMean.v` | 23 | 33 | mechanical |
| P275 (slr-comp) | `theories/StatsBook/SlrComp.v` | 14 | 23 | mechanical |
| P279 (slr-corr) | `theories/StatsBook/SlrCorr.v` | 16 | 25 | mechanical |
| P273 (slr-olsvar) | `theories/StatsBook/SlrOlsvar.v` | 190 | 111 | adapted (a section of positivity facts; the weight sums as lemmas; `list_map2_snd` for `map2_snd_only`) |
| P444 (snr-mll) | `theories/StatsBook/SnrMll.v` | 17 | 27 | mechanical |
| P63 (snr-rsq) | `theories/StatsBook/SnrRsq.v` | 23 | 47 | adapted |
| (shared library) | `theories/StatsBook/StatsLibCov.v` | 16 | 24 | mechanical |
| (shared library) | `theories/StatsBook/StatsLibList.v` | 163 | 104 | adapted (`mean`, `sse`, the centred sum, the shift and mean decompositions, the one-way ANOVA sums of squares; sums are `Combinatorics/ListSum`'s `list_sum`) |
| (shared library) | `theories/StatsBook/StatsLibRange.v` | 71 | 125 | adapted (`range_mean`, `range_sse`, the centred sum, the shift and mean decompositions, the double range-sum laws; for the Stdlib `StatsLibSum.v` and the list lemmas of `StatsLib.v`) |
| (shared library) | `theories/StatsBook/Anova2Means.v` | 65 | 94 | reproved (the cell, row, column and grand means of indexed data and the four mean identities; for the Stdlib `StatsLibANOVA.v`) |
| (shared library) | `theories/StatsBook/StatsLibPMF.v` | 115 | 114 | adapted (`E_disc`, `Var_disc` over `Reals/Sum`'s `sum_f_R0`; the variance centred by linearity) |
| (shared library) | `theories/StatsBook/StatsLibBern.v` | 32 | 46 | adapted (`bern_pmf` over `Reals/Pow`, `H_bern` over `Analysis/Ln`, computing examples) |
| (shared library) | `theories/StatsBook/StatsLibBin.v` | 147 | 154 | reproved (`C` is `INR` of the kernel's `nat_choose`, not a quotient of factorials; absorption by Pascal's rule and induction; the sum by `Combinatorics/Binomial`'s `binomial_theorem`; mean, factorial moment and variance in the upstream shape without the bound on p) |
| (shared library) | `theories/StatsBook/StatsLibEntropy.v` | 131 | 89 | adapted (`H_disc`, `KL_disc`, `H_cross_disc`; Gibbs' inequality through a per-term bound `KL_term_lower`; non-negativity of entropy through `sum_f_R0_nonpos` and `ln_le_0`; `duni_maxent` moved to `DuniMaxent`) |
| P130 (var-add) | `theories/StatsBook/VarAdd.v` | 17 | 26 | adapted |
| P124 (var-const) | `theories/StatsBook/VarConst.v` | 14 | 23 | mechanical |
| P126 (var-inv) | `theories/StatsBook/VarInv.v` | 14 | 23 | mechanical |
| P129 (var-lincomb) | `theories/StatsBook/VarLincomb.v` | 15 | 24 | mechanical |
| P104 (var-mean) | `theories/StatsBook/VarMean.v` | 20 | 31 | mechanical |
| P123 (var-nonneg) | `theories/StatsBook/VarNonneg.v` | 17 | 32 | adapted |
| P127 (var-scal) | `theories/StatsBook/VarScal.v` | 14 | 22 | mechanical |
| P128 (var-sum) | `theories/StatsBook/VarSum.v` | 15 | 24 | mechanical |
| P292 (var-tot) | `theories/StatsBook/VarTot.v` | 19 | 27 | mechanical |
| P423 (wald-mome) | `theories/StatsBook/WaldMome.v` | 26 | 46 | adapted (positivity facts as section lets) |

The port-kind column was set by a text heuristic: a proof body that
uses order lemmas, `Req` rewriting, `transport`, or case analysis is
`adapted`; one that closes with `ring_paths`, `field_paths`, or
`field_lra` alone is `mechanical`. Correct a row when you re-read the
file.

## UniMath

- Upstream: <https://github.com/UniMath/UniMath>
- License: the UniMath license (MIT-style: free use and redistribution
  with the notice kept), `LICENSE.md` in the repository, read 2026-10-16;
  kept verbatim in `docs/sources/licenses/UniMath.md`.
- Commit the ports read from: `5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94`
  (the commit the earlier experiment pinned).
- Route: translated by hand from UniMath's Coq into Coq-HoTT vocabulary;
  the header of each file names the UniMath module and author.

| UniMath module | Quince file | Upstream lines | Quince lines | Port kind |
| --- | --- | --- | --- | --- |
| UniMath.Combinatorics.Equivalence_Relations | `theories/Combinatorics/EquivRelClosure.v` | 35 | 72 | reproved (the closure is an `IsEquivRel` of `Hierarchy/Orders`) |
| UniMath.Combinatorics.GraphPaths | `theories/Combinatorics/GraphPaths.v` | 79 | 112 | reproved |
| UniMath.Combinatorics.Graph | `theories/Combinatorics/Graph.v` | 143 | 118 | adapted (restated: pregraphs and morphisms as records with named projections, set-ness as the class `IsGraph` over an explicit edge family; the unit and associativity laws are `idpath` by eta, where upstream uses function extensionality; examples on `Bool`) |
| UniMath.Combinatorics.MetricTree (Tree, tree_deceq, tree_isaset, tree_induction) | `theories/Combinatorics/MetricTree.v` | 102 | 121 | adapted (restated: the distance and the step are explicit arguments of the property class `IsMetricTree`, the step's existence field split into an operation and two laws, the record `MetricTree` bundles them; the class a proposition under Funext; the one-point tree as example) |
| UniMath.Combinatorics.MetricTree (nat_tree) | `theories/Numbers/NatTree.v` | 102 | 133 | reproved (over `Numbers/Nat`'s `nat_distance` instead of `MoreFoundations.Nat`'s `nat_dist`; the triangle inequality through `n ≤ m + d n m`, the step by the kernel's `leq_dichotomy`; in `Numbers/` because `Combinatorics/` may not import it) |
| UniMath.Combinatorics.KFiniteTypes (kfinstruct, iskfinite and their closure) | `theories/Combinatorics/KFiniteTypes.v` | 331 | 196 | adapted (restated: the structure as the record `KFinStruct` with named projections, surjections as the kernel's `IsSurjection` with composition, sums, products and sigmas proved here; the counting equivalences from `FinArith.v`; from the kernel's `Finite`; Unit, Bool and Fin examples) |
| UniMath.Combinatorics.KFiniteTypes (kfinstruct_dec_finstruct, iskfinite_dec_to_isfinite) | `theories/Combinatorics/KFiniteDecidable.v` | 331 | 158 | reproved (the complement of a point cut out by a Boolean so that its paths are decidable without Funext; the search over `Fin n` by `decidable_sigma_fin`; the result is the kernel's `Finite`, whose cardinality computes) |
| UniMath.Combinatorics.KFiniteSubtypes | `theories/Combinatorics/KFiniteSubtypes.v` | 206 | 196 | adapted (restated: subtypes as predicates `X -> HProp` with the sigma as carrier, since Combinatorics may not import OrderTheory's `hsubtype`; unions are `sup` and `⊔` of `Hierarchy/Subsets` since 2026-10-18; finite choice over `Fin n` proved here; the bundled subtype as the record `KFiniteSubtype`) |
| UniMath.Topology.Topology (sections Open, Topology_pty, Neighborhood) | `theories/Topology/Space.v` | 1317 | 215 | reproved (the operation class `Open` and the property class `IsTopology` over the pointwise operations of `Hierarchy/Subsets`; unions over type-indexed families instead of a predicate on subsets, so no resizing, and upstream's `neighborhood_isOpen` replaced by `open_of_cover`; continuity by preimages, not by filters; the discrete and indiscrete topologies added; `IsTopology` a proposition under Funext) |
| UniMath.Topology.Filters (sections Filter_def to filterim and the filter version of limits) | `theories/Topology/Filter.v` | 1540 | 217 | adapted (prefilters and filters as the property classes `IsPreFilter`, `IsFilter` over an explicit predicate on subsets; the binary meet a field and finite meets over `Fin n` derived, where upstream takes sequences; the order is `subset` of `Hierarchy/Subsets` reversed and the image is `preimage (preimage f)`; `filter_const` concludes the proposition, not its double negation) |
| UniMath.Topology.Filters (sections filterdirprod, filternat, filtertop, filterintersection) | `theories/Topology/FilterConstructions.v` | 1540 | 230 | adapted (`filtertop` as the principal filter of `⊤`; the intersection binary, as the meet of `Hierarchy/Subsets`, since a family indexed by filters is one universe up; principal and point filters added) |
| UniMath.Topology.Topology (`locally`, `is_filter_lim`, `is_lim`, `continuous_at`, `continuous_comp`) | `theories/Topology/FilterLimit.v` | 1317 | 228 | reproved (the neighbourhood filter over `Topology/Space`'s `neighborhood`; continuity at a point from continuity by preimages, the converse needing resizing; the characterisation by opens, sequences along `eventually` and the uniqueness of limits in Hausdorff spaces original, Bourbaki, *General Topology*, I.7 and I.8)
| UniMath.Topology.CategoryTop (the morphisms of `top_disp_cat_ob_mor`, `continuous_funcomp`, `isaprop_continuous`) | `theories/Topology/ContinuousMap.v` | 40 | 148 | reproved (continuous maps as the record `ContinuousMap` over `Topology/Space`'s `IsContinuous`, equal when their functions are under Funext; homeomorphisms as a record of continuous maps both ways, original, Munkres, *Topology*, section 18) |
| UniMath.Topology.CategoryTop (`top_disp_cat_data`, `top_disp_cat_axioms`, `disp_top`) | `theories/Topology/CategoryTop.v` | 40 | 126 | reproved (no displayed categories: the precategory of the record `SetSpace`, topological spaces on sets, built directly onto Categories/Category's classes, with the faithful forgetful functor to `hset_precategory` stated on its own; isomorphisms are homeomorphisms, original) |
| UniMath.Combinatorics.Maybe | `theories/Combinatorics/Maybe.v` | 43 | 73 | mechanical |
| UniMath.Combinatorics.DecSet | `theories/Combinatorics/DecSet.v` | 18 | 41 | adapted (record over DecidablePaths; Bool instance added) |
| UniMath.Combinatorics.BoundedSearch | `theories/Combinatorics/BoundedSearch.v` | 124 | 108 | adapted (minimality truncated, no Funext; Coq-HoTT has its own port, HoTT.Misc.BoundedSearch) |
| UniMath.OrderTheory.DCPOs.Core.Basics | `theories/OrderTheory/DCPOs.v` | 413 | 250 | reproved (the type of lubs is a record, not a sigma type; the DCPO record carries `Hierarchy/Orders`'s `IsPartialOrder`, its laws one field) |
| UniMath.OrderTheory.DCPOs.Core.DirectedSets | `theories/OrderTheory/DirectedSets.v` | 310 | 200 | reproved (directed sets are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.WayBelow | `theories/OrderTheory/WayBelow.v` | 194 | 129 | mechanical |
| UniMath.OrderTheory.Lattice.CompleteHeyting (the derived top, bottom and lub) | `theories/Hierarchy/CompleteLattice.v` | 756 | 140 | reproved (`IsCompleteLattice` over `Meet`, `Join` and the operation class `Sup`, refining `IsLattice`; `inf` derived as the supremum of the lower bounds; `HProp` the example under Univalence) |
| UniMath.OrderTheory.Lattice.Lattice (lattice axioms) | `theories/Hierarchy/Lattice.v` | 1612 | 157 | reproved (partial: `IsMeetSemiLattice`, `IsJoinSemiLattice`, `IsLattice` classes in the shape of Coq-HoTT abstract_algebra; idempotence from absorption kept as a constructor; duality as a named instance) |
| UniMath.OrderTheory.Lattice.Lattice (the `Lle` sections) | `theories/Hierarchy/LatticeOrder.v` | 1612 | 170 | reproved (the order is a low-priority `Le` instance and an `IsPartialOrder`) |
| UniMath.OrderTheory.Lattice.Bounded | `theories/Hierarchy/BoundedLattice.v` | 55 | 109 | reproved (`IsBoundedLattice` class; Bool instance added) |
| UniMath.OrderTheory.Lattice.Lattice and Lattice.Bounded | `theories/Hierarchy/HPropLattice.v` | 55 | 139 | reproved (under Univalence; instances of the lattice classes) |
| UniMath.OrderTheory.Lattice.Complement | `theories/Hierarchy/Complement.v` | 35 | 72 | adapted (over `IsBoundedLattice`; the choice of complements moved into `IsBooleanAlgebra`) |
| UniMath.OrderTheory.Lattice.Distributive | `theories/Hierarchy/DistributiveLattice.v` | 109 | 131 | reproved (`IsDistributiveLattice` class; dual laws proved directly; duality as a named instance) |
| UniMath.OrderTheory.Lattice.Boolean | `theories/Hierarchy/BooleanAlgebra.v` | 83 | 85 | reproved (`IsBooleanAlgebra` class, a proposition carrying the choice of complement; `compl` derived; double complement added; the aborted Heyting lemma is proved in Heyting.v) |
| UniMath.OrderTheory.Preorders | `theories/OrderTheory/Preorders.v` | 132 | 136 | reproved (downward closed subtypes are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 1-3) | `theories/OrderTheory/ScottContinuous.v` | 619 | 188 | adapted (is_monotone defined here; structure-identity, Scott-topology and apartness sections not ported) |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 5-7) | `theories/OrderTheory/ScottContinuousMaps.v` | 619 | 172 | adapted (record instead of sigma) |
| UniMath.OrderTheory.DCPOs.Examples.Unit | `theories/OrderTheory/UnitDCPO.v` | 149 | 127 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.Propositions | `theories/OrderTheory/HPropDCPO.v` | 82 | 92 | mechanical (under Univalence) |
| UniMath.OrderTheory.DCPOs.Examples.SubDCPO | `theories/OrderTheory/SubDCPO.v` | 132 | 159 | adapted (reuses sub_rel from Preorders; section 3, the DCPO transported along an equivalence of carriers, is original) |
| UniMath.OrderTheory.DCPOs.Examples.Fixpoints | `theories/OrderTheory/FixpointDCPO.v` | 60 | 55 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (sections 1-2) | `theories/OrderTheory/LeastFixpoint.v` | 251 | 88 | mechanical (section 3 needs the unported exponentials of DCPOs) |
| UniMath.OrderTheory.Lattice.Heyting (the exponential structure) | `theories/Hierarchy/Exponential.v` | 30 | 92 | adapted (`Exponential` record over `IsLattice`; uniqueness added) |
| UniMath.OrderTheory.Lattice.Heyting (as a class) | `theories/Hierarchy/Heyting.v` | 30 | 135 | reproved (`IsHeytingAlgebra` class with derived `himp`; Bool and Boolean-algebra instances original) |
| UniMath.OrderTheory.DCPOs.Examples.Discrete | `theories/OrderTheory/DiscreteDCPO.v` | 323 | 153 | adapted |
| UniMath.OrderTheory.DCPOs.Examples.Equalizers | `theories/OrderTheory/EqualizerDCPO.v` | 216 | 114 | reproved (as a sub-DCPO) |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (sections 1-7) | `theories/OrderTheory/ProductDCPO.v` | 939 | 220 | adapted (sections 8, 9, 10 are in ProductDCPOBasis.v, ProductScottOpen.v, ProductMaximal.v) |
| UniMath.OrderTheory.DCPOs.Examples.Products | `theories/OrderTheory/DepProductDCPO.v` | 252 | 209 | adapted (cofinality lemma replaces pointwise lub rewriting; monotone maps are a record carrying the sub-DCPO structure through [equiv_dcpo]) |
| UniMath.OrderTheory.DCPOs.Core.FubiniTheorem | `theories/OrderTheory/Fubini.v` | 240 | 155 | reproved (swap for a pair of directed sets proved directly) |
| UniMath.OrderTheory.DCPOs.Core.CoordinateContinuity | `theories/OrderTheory/CoordinateContinuity.v` | 93 | 79 | reproved (by antisymmetry, not through Fubini) |
| UniMath.OrderTheory.DCPOs.Core.ScottTopology (sections 1-8) and ScottContinuous (section 8) | `theories/OrderTheory/ScottTopology.v` | 491 | 227 | adapted |
| UniMath.OrderTheory.DCPOs.Core.ScottTopology (section 9) | `theories/OrderTheory/ScottOpenSets.v` | 491 | 113 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.Exponentials | `theories/OrderTheory/ExponentialDCPO.v` | 356 | 208 | adapted (constant-directed-set lemmas replaced by the cofinality lemma) |
| UniMath.OrderTheory.DCPOs.Core.IntrinsicApartness and ScottContinuous (section 9) | `theories/OrderTheory/IntrinsicApartness.v` | 254 | 172 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (section 3) | `theories/OrderTheory/LeastFixpointMap.v` | 251 | 104 | adapted (cofinality lemma instead of pointwise rewriting) |
| UniMath.OrderTheory.DCPOs.Basis.Continuous (sections 1-4, 8) | `theories/OrderTheory/ContinuousDCPO.v` | 541 | 187 | adapted (structure from the property keeps the way-below family one universe up instead of taking its supremum) |
| UniMath.OrderTheory.DCPOs.Basis.Continuous (sections 5-7) | `theories/OrderTheory/ContinuousInterpolation.v` | 541 | 112 | mechanical |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 1-5) | `theories/OrderTheory/DCPOBasis.v` | 620 | 232 | adapted (restated: the basis data carries a small copy of way-below, after de Jong, because upstream's statement needs unchecked universes) |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 6-8) | `theories/OrderTheory/DCPOBasisMaps.v` | 620 | 153 | adapted (transitivity chains replace rewriting along suprema) |
| UniMath.OrderTheory.DCPOs.Basis.Algebraic | `theories/OrderTheory/AlgebraicDCPO.v` | 250 | 165 | adapted (as ContinuousDCPO: the compact family one universe up) |
| UniMath.OrderTheory.DCPOs.Basis.CompactBasis | `theories/OrderTheory/CompactBasis.v` | 420 | 205 | adapted (restated: the order is the small copy of way-below; record) |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 8) | `theories/OrderTheory/ProductDCPOBasis.v` | 939 | 181 | reproved (way-below characterisation without bases via constant directed sets; continuity structure from the product of approximating families) |
| UniMath.OrderTheory.DCPOs.Elements.Sharp | `theories/OrderTheory/SharpElements.v` | 227 | 115 | mechanical |
| UniMath.OrderTheory.DCPOs.Elements.Maximal (sections 2-4) | `theories/OrderTheory/HausdorffSeparated.v` | 467 | 131 | adapted (bundled Scott opens; transport replaces rewriting with the basis supremum) |
| UniMath.OrderTheory.DCPOs.Elements.Maximal (sections 1, 5-10) | `theories/OrderTheory/MaximalElements.v` | 467 | 162 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 9) | `theories/OrderTheory/ProductScottOpen.v` | 939 | 108 | adapted (upward closure replaces rewriting with the constant supremum) |
| UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (section 10) | `theories/OrderTheory/ProductMaximal.v` | 939 | 101 | adapted (componentwise way-below needs no bases) |
| UniMath.OrderTheory.Posets.PosetSum | `theories/OrderTheory/SumPreorder.v` | 225 | 149 | adapted (relations on preorders with antisymmetry separate, as DCPOs.v expects) |
| UniMath.OrderTheory.DCPOs.Examples.BinarySums (section 1) | `theories/OrderTheory/BinarySumDirected.v` | 755 | 221 | reproved (summand located through [is_inl]/[un_inl], the decision is a proposition) |
| UniMath.OrderTheory.DCPOs.Examples.BinarySums (sections 2-4) | `theories/OrderTheory/BinarySumDCPO.v` | 755 | 133 | reproved (cofinality lemma replaces rewriting along suprema) |
| UniMath.OrderTheory.DCPOs.Examples.Sums | `theories/OrderTheory/SumDCPO.v` | 442 | 205 | reproved (the common index is a proposition; fibres by transport; one transport lemma replaces the rewriting) |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.Pataraia | `theories/OrderTheory/Pataraia.v` | 295 | 180 | mechanical (progressive maps are a record, not a sigma type) |
| UniMath.CategoryTheory.Core.Categories, opp_precat, Categories.HSET.Core, Core.PosetCat | `theories/Categories/Category.v` | 1319 | 173 | reproved (partial: operation classes `Hom`, `CatId`, `CatComp`, the property class `IsPreCategory` with hom-sets a field, the record `PreCategory`; the opposite, preorders, sets and the unit as examples) |
| UniMath.CategoryTheory.Core.Functors (identity, composite), opp_precat | `theories/Categories/Functor.v` | 2000 | 83 | reproved (partial: a record with named projections) |
| UniMath.CategoryTheory.Core.NaturalTransformations, whiskering | `theories/Categories/NaturalTransformation.v` | 1016 | 116 | reproved (partial: a record, `issig_nattrans` to the sigma type, `path_nattrans` under Funext, identity, vertical composition, whiskering) |
| UniMath.CategoryTheory.FunctorCategory | `theories/Categories/FunctorCategory.v` | 626 | 53 | reproved (partial: local named instances, the record the interface) |
| UniMath.CategoryTheory.Core.Isos (identity, composite, inverse), Core.Univalence | `theories/Categories/Iso.v` | 977 | 120 | reproved (partial: records `IsIso` and `Iso` with named projections; `IsIso` a proposition by uniqueness of inverses) |
| UniMath.CategoryTheory.Core.Univalence, Core.PosetCat, Categories.HSET.Univalence | `theories/Categories/Univalent.v` | 680 | 127 | reproved (partial: posets univalent by `isequiv_iff_hprop`; sets univalent under Univalence through the kernel's `equiv_path_trunctype` and isomorphisms as equivalences) |
| UniMath.CategoryTheory.yoneda | `theories/Categories/Yoneda.v` | 411 | 85 | reproved (partial: presheaves as functors from the opposite into `hset_precategory`; the lemma as an equivalence by `equiv_adjointify`; full faithfulness from it) |
| UniMath.CategoryTheory.Adjunctions.Core (unit, counit, triangle identities) | `theories/Categories/Adjunction.v` | 1008 | 97 | reproved (partial: a record of unit, counit and triangle identities; the hom-set equivalence; the identity adjunction) |
| UniMath.CategoryTheory.Limits.Terminal, Initial | `theories/Categories/Terminal.v` | 540 | 70 | reproved (partial: universal properties as the kernel's `Contr` on hom-types; uniqueness up to isomorphism; the unit and empty sets) |
| UniMath.CategoryTheory.Limits.BinProducts, BinCoproducts, Categories.HSET.Limits, Colimits (products and sums of sets) | `theories/Categories/BinProduct.v` | 4324 | 154 | reproved (partial: universal properties as `Contr` of the factorisations; pairing, uniqueness, products unique up to isomorphism; sets through the kernel's `isequiv_prod_coind` and `isequiv_sum_ind`) |
| UniMath.CategoryTheory.Limits.Graphs.Diagrams, Graphs.Limits, Graphs.Colimits | `theories/Categories/Diagram.v` | 2260 | 143 | reproved (partial: records for graphs, diagrams, cones, cocones, limits, colimits; limits unique up to isomorphism) |
| UniMath.CategoryTheory.Limits.Equalizers, Limits.Pullbacks | `theories/Categories/Equalizer.v` | 2716 | 88 | reproved (partial: the universal properties as `Contr`; the subset and fibre product of sets) |
| UniMath.CategoryTheory.Core.Functors | `theories/Categories/FullyFaithful.v` | 2000 | 125 | reproved (partial: the hom action an `IsEquiv`; the inverse's laws by rewriting through `fmor`, not injectivity; reflection as an `Iso`) |
| UniMath.CategoryTheory.Equivalences.Core, Equivalences.FullyFaithful | `theories/Categories/Equivalence.v` | 1025 | 138 | reproved (partial: a record `AdjEquivalence` of a right adjoint with unit and counit isomorphisms; the two inverse laws by the triangle identity and naturality) |
| UniMath.CategoryTheory.Equivalences.Core | `theories/Categories/EquivalenceFromFF.v` | 832 | 152 | reproved (partial: preimages a proposition by `path_sigma` along `isotoid` and a transport lemma; the inverse functor, unit and counit as records) |
| UniMath.CategoryTheory.catiso, Equivalences.Core | `theories/Categories/CategoryIso.v` | 1540 | 94 | reproved (partial: a record `Catiso`; an isomorphism an adjoint equivalence through `rad`; the equivalence on objects of an adjoint equivalence by `isotoid` of unit and counit, not univalence of functor categories) |
| UniMath.CategoryTheory.CategoryEquality, catiso | `theories/Categories/CategoryEquality.v` | 966 | 178 | reproved (contractibility of the total space of isomorphisms as a nested sigma type, then the kernel's `equiv_path_from_contr`; UniMath's chain of path equivalences not followed) |
| UniMath.CategoryTheory.slicecat | `theories/Categories/Slice.v` | 1012 | 131 | reproved (partial: instances on the sigma type of objects; univalence by contracting the total space of isomorphisms, not UniMath's chain of equivalences) |
| UniMath.CategoryTheory.coslicecat | `theories/Categories/Coslice.v` | 225 | 66 | reproved (partial: the precategory and its forgetful functor) |
| UniMath.CategoryTheory.CommaCategories | `theories/Categories/Comma.v` | 647 | 99 | reproved (partial: directly on the operation classes, not as a displayed category's total category; the arrow category as an example) |
| UniMath.CategoryTheory.Monads.Monads | `theories/Categories/Monad.v` | 664 | 133 | reproved (partial: a record with the laws as fields, not a displayed category; the monad of an adjunction and the identity monad) |
| UniMath.CategoryTheory.Monads.MonadAlgebras | `theories/Categories/MonadAlgebra.v` | 416 | 125 | reproved (partial: algebras as a record, morphisms as a sigma; the adjunction by unit and counit) |
| UniMath.CategoryTheory.Monads.KleisliCategory | `theories/Categories/Kleisli.v` | 441 | 142 | reproved (partial: the adjunction by unit and counit; the comparison of monads componentwise) |
| UniMath.CategoryTheory.Exponentials | `theories/Categories/Exponential.v`, `theories/Categories/CartesianClosed.v` | 1207 | 324 | reproved (partial: the exponential by its universal property, the adjunction with the product functor built from it and back; preservation, transport along equivalences and exponents not ported) |
| UniMath.CategoryTheory.Categories.HSET.Structures | `theories/Categories/CartesianClosed.v` | 636 | 154 | reproved (partial: function sets as exponentials; natural numbers object, kernel pairs, epis and the topos structure not ported) |
| UniMath.CategoryTheory.Presheaf, with UniMath.CategoryTheory.FunctorCategory | `theories/Categories/Presheaf.v` | 429 | 139 | reproved (partial: the terminal object and binary products directly, not from pointwise limits; general limits and colimits, exponentials, sieves and the subobject classifier not ported) |
| UniMath.CategoryTheory.Elements | `theories/Categories/Elements.v` | 706 | 102 | reproved (partial: instances on the sigma type of objects, not a displayed category; pointed sets, univalence and opfibration structure not ported) |
| UniMath.CategoryTheory.RepresentableFunctors.Representation | `theories/Categories/Representable.v` | 1064 | 128 | reproved (partial: universality as initiality in the category of elements and uniqueness of representations through it; the represented-functor categories and the limit and adjoint representations not ported) |
| UniMath.CategoryTheory.Adjunctions.Reflections | `theories/Categories/Reflection.v` | 689 | 166 | reproved (partial: the universal property as `Contr`; the equivalence of the two data and transport along isomorphisms not ported) |
| UniMath.CategoryTheory.Adjunctions.Coreflections | `theories/Categories/Coreflection.v` | 689 | 171 | reproved (partial: as for Reflections, dually) |
| UniMath.CategoryTheory.LeftKanExtension | `theories/Categories/KanExtension.v`, `theories/Categories/LanSets.v` | 668 | 285 | reproved (partial: Kan extensions as reflections along precomposition; the pointwise formula for set-valued functors as a set quotient, not from colimits in a general target) |
| UniMath.CategoryTheory.RightKanExtension | `theories/Categories/KanExtension.v`, `theories/Categories/RanSets.v` | 226 | 274 | reproved (partial: right Kan extensions as coreflections along precomposition; the pointwise formula for set-valued functors as compatible families, not from limits in a general target) |
| UniMath.CategoryTheory.Monoidal.Categories, with Monoidal.WhiskeredBifunctors | `theories/Categories/Monoidal.v` | 2796 | 192 | reproved (partial: one record in place of the displayed sigma types; the opposite structure and the derived laws of sections 2 to 6 left to node (c)) |
| UniMath.CategoryTheory.Monoidal.Examples.CartesianMonoidal, Monoidal.Examples.SetCartesianMonoidal | `theories/Categories/CartesianMonoidal.v` | 705 | 106 | reproved (partial: the laws by splitting into projections; the properties and closed structure of sections 2 and 3 not ported) |
| UniMath.CategoryTheory.Monoidal.Functors | `theories/Categories/MonoidalFunctor.v`, `theories/Categories/MonoidalNat.v` | 1959 | 274 | reproved (partial: records in place of sigma types; strict and symmetric functors, whiskering of monoidal transformations and the bundled versions not ported) |
| UniMath.CategoryTheory.Monoidal.Categories, sections 3, 4 and 6 | `theories/Categories/MonoidalCoherence.v` | 2048 | 196 | reproved (partial: by cancelling isomorphisms; the second triangle directly, not through the swapped structure; the opposite structure and the bundled accessors not ported) |
| UniMath.Algebra.GroupAction | `theories/Algebra/GroupAction.v` | 750 | 129 | reproved (a class over an explicit action map on a set, not a record of a set with a structure; the action on left cosets after Coq-HoTT `Algebra.Groups.QuotientGroup`) |
| UniMath.Algebra.Free_Monoids_and_Groups (Floris van Doorn) | `theories/Algebra/FreeMonoid.v` | 773 | 139 | reproved (lists of the kernel's `Spaces.List` with `IsMonoidHom` over explicit operations; abelian free monoids and groups and presented monoids left out) |
| UniMath.CategoryTheory.Limits.Zero | `theories/Categories/ZeroObject.v` | 200 | 102 | reproved (a zero object as initial and terminal over Terminal's predicates; the record named `ZeroObject`, apart from Hierarchy's `Zero`) |
| UniMath.CategoryTheory.Monics, Epis, Categories.HSET.MonoEpiIso | `theories/Categories/MonicEpi.v` | 694 | 123 | reproved (predicates on morphisms; the subcategory of monics and the functor-category monics left out) |
| UniMath.CategoryTheory.Limits.Kernels | `theories/Categories/Kernel.v` | 579 | 122 | reproved (the universal property as `Contr` of the factorisations; equalizer correspondence and transport lemmas left out; the kernel of the identity added) |
| UniMath.CategoryTheory.Limits.Cokernels | `theories/Categories/Cokernel.v` | 555 | 130 | reproved (the dual of Kernel.v) |
| UniMath.CategoryTheory.PrecategoriesWithAbgrops, PreAdditive | `theories/Categories/Preadditive.v` | 1355 | 134 | reproved (a class over explicit hom-set operation families with Hierarchy's `IsAbGroup`; the quotient of a preadditive category left out) |
| UniMath.CategoryTheory.PreAdditive (the monics and epis section) | `theories/Categories/PreadditiveKernel.v` | 1100 | 113 | reproved (monics and epis characterised by vanishing composites in both directions) |
| UniMath.CategoryTheory.Limits.BinDirectSums | `theories/Categories/DirectSum.v` | 902 | 184 | reproved (over the Preadditive class; maps into and out of a direct sum by the sum formulas from the start) |
| UniMath.CategoryTheory.Additive, Limits.BinDirectSums | `theories/Categories/Additive.v` | 1518 | 127 | reproved (chosen zero object and direct sums; quotients and the kernel-equalizer correspondence left out) |
| UniMath.CategoryTheory.Abelian | `theories/Categories/Abelian.v` | 1492 | 161 | reproved (an additive precategory with chosen kernels and cokernels, not UniMath's zero object with products and coproducts; pullbacks, equalizers and the image factorisation left out) |
| UniMath.CategoryTheory.Abelian | `theories/Categories/AbelianKernel.v` | 1492 | 150 | reproved (zero kernels detect monics through the groups of morphisms rather than coequalizers) |
| UniMath.CategoryTheory.AbelianPushoutPullback, PseudoElements | `theories/Categories/AbelianPullback.v` | 373 | 167 | reproved (pullbacks as kernels of a difference out of the direct sum, not from equalizers; covers in place of pseudo-elements up to equivalence) |
| UniMath.CategoryTheory.ShortExactSequences, PseudoElements | `theories/Categories/Exact.v` | 1056 | 124 | reproved (exactness as an epi factorisation through the kernel rather than the image a kernel; one direction of `PEq_isExact` as covers) |
| UniMath.CategoryTheory.ShortExactSequences | `theories/Categories/ShortExact.v` | 1056 | 128 | reproved (over the exactness of `Exact`; the opposite and the pullback and pushout correspondences left out) |
| UniMath.CategoryTheory.FiveLemma | `theories/Categories/FourLemma.v` | 639 | 138 | reproved (diagram chases with explicit covers rather than pseudo-elements) |
| UniMath.CategoryTheory.FiveLemma | `theories/Categories/FiveLemma.v` | 639 | 95 | reproved (over the four lemmas; rows as explicit morphisms rather than a record of five-row data) |
| UniMath.OrderTheory.Posets.Basics | `theories/OrderTheory/PartialOrder.v` | 203 | 176 | adapted (record on any type over `Hierarchy/Orders`'s `IsPartialOrder`, the laws one field; set-ness derived) |
| UniMath.OrderTheory.Posets.MonotoneFunctions (sections 1-3) | `theories/OrderTheory/MonotoneMaps.v` | 355 | 183 | adapted (record; preorder structures shown to be propositions for the equality of orders) |
| UniMath.OrderTheory.Posets.MonotoneFunctions (section 4) | `theories/OrderTheory/MonotoneMapOrder.v` | 355 | 80 | mechanical |
| UniMath.OrderTheory.Posets.PointedPosets (sections 1-5) | `theories/OrderTheory/PointedPartialOrder.v` | 529 | 192 | adapted (records) |
| UniMath.OrderTheory.Posets.PointedPosets (sections 6-8) | `theories/OrderTheory/PointedPartialOrderMaps.v` | 529 | 99 | mechanical |
| UniMath.OrderTheory.Posets.LiftPoset | `theories/OrderTheory/LiftPartialOrder.v` | 169 | 103 | mechanical |
| UniMath.OrderTheory.Posets.QuotientPoset (sections 1, 2, 4) | `theories/OrderTheory/QuotientPartialOrder.v` | 534 | 190 | reproved (one general quotient through Coq-HoTT's set quotient, the canonical one as an instance; univalence for the order) |
| UniMath.OrderTheory.Posets.QuotientPoset (section 3) | `theories/OrderTheory/SmashLowerSet.v` | 534 | 58 | adapted (the smash product named as the quotient) |
| UniMath.Algebra.GaussianElimination.RowOps (Add_Row, Mult_Row) | `theories/LinearAlgebra/RowOps.v` | 465 | 205 | adapted (over section 9's `matrix` and section 11's `matrix_inverse`; the operations entrywise by the kernel's `dec_paths` on `Fin m`, the elementary matrices as the operations on the identity rather than from basis vectors; scaling over `IsDecField`) |
| UniMath.Algebra.GaussianElimination.RowOps (Switch_Row) | `theories/LinearAlgebra/RowSwitch.v` | 465 | 122 | adapted (as `RowOps.v`; `matrix_inverse_solutions` added) |
| UniMath.Algebra.GaussianElimination.Elimination (Echelon_Form) | `theories/LinearAlgebra/Echelon.v` | 1383 | 165 | adapted (the order on `Fin` through the kernel's `fin_to_nat`; the invariant `IsPivoted` and its extension lemmas original) |
| UniMath.Algebra.GaussianElimination.Elimination | `theories/LinearAlgebra/Elimination.v` | 1383 | 248 | reproved (by induction on columns peeling the last one, each step interchanging and clearing a column by one matrix, the multiplier computed; upstream clears column by column with partial echelon predicates) |
| UniMath.Algebra.GaussianElimination.Corollaries (BackSub) | `theories/LinearAlgebra/BackSubstitution.v` | 744 | 159 | reproved (back substitution by recursion on the size peeling the last row and column; the inverse two-sided at once through `matrix_inverse_of_equiv`) |
| UniMath.Algebra.GaussianElimination.Corollaries (Inverse, Misc) | `theories/LinearAlgebra/Invertible.v` | 744 | 213 | reproved (full pivots give an upper triangular matrix by comparing pivot columns with row indices from both ends; the decision computes, checked over the two-element field; one-sided inverses are two-sided) |

Upstream line counts are `wc -l` of the module at the pinned commit;
the hProp row counts the Bounded module it completes, and a row naming
sections counts the whole module. The 2026-10-16
batch (BoundedSearch, WayBelow, Bounded, Complement, Distributive,
Boolean) ported without any stuck proof; Complement and WayBelow were
mechanical, the rest needed small helper lemmas or a record in place
of an upstream sigma type. The second 2026-10-16 batch (ScottContinuous
split in two, Unit, Propositions, SubDCPO, Fixpoints, LeastFixpoint,
Heyting) also had no stuck proof; it added `nat_directed_set` to
DirectedSets.v and the set-ness lemma, the `⊑` notation, and lub
accessors to DCPOs.v, which WayBelow.v now uses. The third 2026-10-16
batch (Discrete, Equalizers, BinaryProducts, Products, Fubini,
CoordinateContinuity, ScottTopology split in two) had no stuck proof;
it added the product order and `prod_directed_set` to DirectedSets.v
and the lub-is-a-proposition and cofinality lemmas to DCPOs.v. The
fourth 2026-10-16 batch (Exponentials, IntrinsicApartness, LeastFixpoint
section 3, Maybe, DecSet) had no stuck proof and no helper changes. The
fifth 2026-10-16 batch (Continuous split in two, Basis split in two,
Algebraic, CompactBasis, BinaryProducts section 8, and the basis or
continuity sections of ScottTopology, IntrinsicApartness, Unit, Discrete)
had no stuck proof and no helper changes; its universe handling follows
de Jong's thesis rather than upstream's unchecked universes. The sixth
2026-10-16 batch (Sharp, Maximal split in two, BinaryProducts sections 9
and 10, PosetSum, BinarySums split in two, Sums, Pataraia) had no stuck
proof and no helper changes; the two sum modules were reproved around
propositions ([is_inl], the common index) in place of upstream's
rewriting, which roughly halved their length. The seventh 2026-10-16
batch (the Posets directory: Basics, MonotoneFunctions and
PointedPosets each split in two, LiftPoset, QuotientPoset split in two)
had no stuck proof and no helper changes; Subposets was left out
because its one theorem is aborted upstream.
On 2026-10-16 the sigma types that the OrderTheory files exposed as
interfaces (directed sets, lubs, downward closed subtypes, the
monotone-map DCPO's carrier, progressive maps) were replaced by records
with named projections, per the hierarchy standard; the line counts
above are from after that change. The subtype carriers `carrier P`,
`{x : X & is_strongly_maximal x}`, `complement x`,
`way_below_principal x` and the sigma carrier of the sum DCPO remain
sigma types, which the standard allows for a subobject formed once.
On 2026-10-17 the seven lattice files were refounded as `IsX` classes
over the `Hierarchy` operation classes and moved to `theories/Hierarchy/`
(concept-map defect 1), Lattice and Heyting each split in two; the Bool
instances live in the file of each class.

## Coq-HoTT

- Upstream: <https://github.com/HoTT/Coq-HoTT>
- License: BSD 2-clause, `LICENSE.txt` in the repository, read 2026-10-16;
  kept verbatim in `docs/sources/licenses/Coq-HoTT.md`. The kernel
  directories of `docs/standards/kernel.md` are a build dependency,
  imported and not copied. Files re-proved from the directories above
  the kernel line are derived work: they stay under BSD 2-clause, carry
  the notice, and name the module in their header.
- Commit the ports read from: `fd312335d7949eb2b29aa33ad8552d5f49018a32`
  (the `coq-hott` 9.1 pin in `quince.opam`).
- Route: translated onto the Quince tower per `docs/standards/hierarchy.md`;
  `reproved` when the shape changed, `adapted` when only names and scope
  handling changed.

| Coq-HoTT module | Quince file | Upstream lines | Quince lines | Port kind |
| --- | --- | --- | --- | --- |
| HoTT.Classes.interfaces.canonical_names (operation classes) | `theories/Hierarchy/Operations.v` | 513 | 95 | reproved (the thirteen classes the map names and, since 2026-10-17, `Sup` for indexed suprema, of the module's operation, law and comparison classes; `Bot`, `Neg`, `Inv` after Mathlib; no coercions between operation kinds) |
| HoTT.Classes.interfaces.canonical_names (`mc_scope` notations) | `theories/Hierarchy/Notations.v` | 513 | 90 | adapted (`hierarchy_scope`, never opened globally; chained inequalities, operator sections, numerals above 4 and the order hints dropped) |
| HoTT.Classes.interfaces.orders and canonical_names | `theories/Hierarchy/Orders.v` | 199 | 222 | reproved (`IsEquivRel`, `IsPreOrder`, `IsPartialOrder`, `IsTotalOrder`, `IsStrictOrder` as propositions over `Le`/`Lt`; totality merely, where upstream's `TotalRelation` is a sum; set-ness of a partial order derived, not assumed; asymmetry of a strict order derived) |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Apartness.v` | 463 | 128 | reproved (`IsApart` and `IsTightApart` as propositions over `Apart`; set-ness derived under Funext; the tight apartness of decidable paths original) |
| HoTT.Classes.interfaces.abstract_algebra (`IsSemiGroup` through `IsAbGroup`) | `theories/Hierarchy/Monoid.v` | 463 | 239 | reproved (the operation, unit and inverse are explicit arguments, not the `SgOp`, `MonUnit`, `Inverse` classes; laws stated directly; cancellation and inverse lemmas from `Classes.theory.groups` in the form Ring.v needs) |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Ring.v` | 463 | 231 | reproved (semiring and ring noncommutative with both distributive laws, after Mathlib; commutative ring a refinement of ring; zero-product law in Mathlib's positive form; left cancellation in an integral domain, from `Classes.theory.integral_domains`, added 2026-10-17 for the rationals; the two-element ring as example) |
| HoTT.Classes.interfaces.abstract_algebra | `theories/Hierarchy/Field.v` | 463 | 129 | reproved (inverse is the total `Inv`, constrained on elements apart from zero, not `Recip` on a subtype; strong extensionality through the parent `IsApartRing` since 2026-10-18, stated directly before; a decidable field with decidable paths is a field and an integral domain, original; the two-element field as example) |
| HoTT.Classes.theory.apartness, Classes.theory.fields; also UniMath Algebra.Apartness, Algebra.ConstructiveStructures | `theories/Hierarchy/ApartRing.v` | 548 | 183 | reproved (a property class `IsApartRing` over `IsRing` and `IsApart`, taking the two extensionality fields out of `IsField`; translation, negation and differences for any apartness ring rather than a field; the decidable case moved from `Field.v`) |
| HoTT.Classes.theory.fields; also UniMath Algebra.ConstructiveStructures | `theories/Hierarchy/ConstructiveField.v` | 318 | 143 | reproved (restated: the total `Inv` with apartness hypotheses rather than `Recip` on the subtype of elements apart from zero; cancellation by an element apart from zero added) |
| HoTT.Classes.interfaces.orders, Classes.orders.orders | `theories/Hierarchy/PseudoOrder.v` | 762 | 192 | reproved (property classes over Quince's `IsTightApart`, `IsStrictOrder` and `IsPartialOrder`; mixed transitivity stated for pseudo-orders; an example on `Unit` added) |
| HoTT.Classes.interfaces.orders, Classes.orders.rings, Classes.orders.semirings | `theories/Hierarchy/PseudoOrderedRing.v` | 1540 | 179 | reproved (restated: for rings over `IsApartRing`, so the partial subtraction field is dropped and strong extensionality of multiplication comes from the apartness ring) |
| HoTT.Classes.interfaces.orders, Classes.orders.lattices | `theories/Hierarchy/LatticeOfOrder.v` | 855 | 152 | reproved (one class `IsLatticeOrder` on `IsPartialOrder`; the algebraic `IsLattice` through `islattice_of_absorb`, as a definition) |
| HoTT.Classes.interfaces.orders, Classes.orders.fields; HoTT Book section 11.2 | `theories/Hierarchy/ConstructiveOrderedField.v` | 295 | 114 | reproved (restated: the total `Inv` with apartness hypotheses rather than `Recip` on the subtype; over `IsField`, `IsPseudoOrderedRing` and `IsLatticeOrder`) |
| HoTT.Classes.orders.orders, Classes.orders.lattices | `theories/Hierarchy/DecidablePseudoOrder.v` | 1219 | 129 | reproved (restated: from Quince's `IsOrderedField` with decidable trichotomy rather than a decidable strict order; minimum and maximum by cases on the trichotomy) |
| HoTT.Classes.interfaces.orders | `theories/Hierarchy/OrderedRing.v` | 199 | 239 | reproved (`IsOrderedRing`, `IsStrictOrderedRing`, `IsOrderedField`, `IsArchimedeanField` in the shape of Mathlib's `IsOrderedRing`, `IsStrictOrderedRing`, `LinearOrderedField`: a partial order and a strict order coupled by x < y iff x ≤ y and not y ≤ x, decidable trichotomy; the Archimedean property through `of_nat` original; the laws of `of_nat` into a semiring moved here from `Numbers/Nat` on 2026-10-17) |
| HoTT.Classes.implementations.peano_naturals (semiring, order, distance) and Classes.theory.naturals (initiality) | `theories/Numbers/Nat.v` | 960 | 195 | reproved (instances on the kernel's `nat` proved by its `Spaces.Nat.Core` lemmas; initiality as preservation and uniqueness for `of_nat`, not a `NaturalsToSemiRing` class; distance as the sum of truncated differences with upstream's specification as a lemma) |
| HoTT.Classes.implementations.natpair_integers (ring, integral domain) | `theories/Numbers/Int.v` | 1116 | 154 | reproved (on the kernel's `Spaces.Int`, not a quotient of pairs; the zero-product law by signs) |
| HoTT.Classes.implementations.natpair_integers (the semiring orders) | `theories/Numbers/IntOrder.v` | 1116 | 226 | reproved (order by the sign of the difference, decidable by computation; `IsStrictOrderedRing`, `IsTotalOrder`, trichotomy, tight apartness) |
| HoTT.Classes.implementations.field_of_fractions (module Frac: the fraction record, its equivalence, the operations and their respect proofs) | `theories/Numbers/Rationals.v` | 560 | 166 | reproved (over `Numbers/Int` with a positive denominator, not an arbitrary integral domain with a nonzero one; `Q` the kernel's `Colimits.Quotient`, operations by `Quotient_rec2`; respect proofs one cancellation and `int_ring`) |
| HoTT.Classes.implementations.field_of_fractions (module Frac ring laws, FracField `F_ring`) | `theories/Numbers/RationalsRing.v` | 560 | 118 | reproved (each law one `int_ring` call after quotient induction into an hProp; no Funext) |
| HoTT.Classes.implementations.field_of_fractions (FracField) | `theories/Numbers/RationalsField.v` | 560 | 216 | reproved (decidable paths by a Boolean test descended to the quotient, no univalence; the inverse by the sign of the numerator keeps the denominator positive; `IsDecField` with no axiom, `IsField` and `IsIntegralDomain` under Funext by Hierarchy/Field) |
| HoTT.Sets.Ordinals (Accessible, WellFounded, irreflexive_ordinal_relation) | `theories/OrderTheory/WellFounded.v` | 840 | 219 | reproved (`IsWellFounded R` over a relation like `IsEquivRel`; well-founded induction and recursion with its computation rule, asymmetry, pullback along a map, subrelations and the well-foundedness of `<` on `nat` original, with the statements of HoTT Book 10.3 and UniMath Combinatorics.WellFoundedRelations) |
| HoTT.Sets.Ordinals (Extensional, IsOrdinal, Ordinal, Isomorphism and its groupoid laws, equiv_path_Ordinal, path_Ordinal) | `theories/OrderTheory/Ordinal.v` | 840 | 231 | reproved (`IsOrdinal A` over the operation class `Lt`, a strict order by Hierarchy/Orders; `OrderIso` over `Lt` instead of a sigma of types with relations; paths characterised first for variable carriers, then transported to the record; `Empty`, `Unit`, `nat` as examples) |
| HoTT.Sets.Ordinals (IsSimulation, isinjective_simulation, simulation_is_minimal, path_simulation, is_simulation_isomorphism, ishprop_Isomorphism, ishset_Ordinal, isordinal_simulation, resize_ordinal) | `theories/OrderTheory/Simulation.v` | 840 | 219 | reproved (identity and composition added; well-foundedness along a simulation by the pullback and subrelation lemmas of WellFounded.v, not a fresh induction; `isordinal_equiv` transports along an equivalence without resizing, the relation staying in its universe) |
| HoTT.Sets.Ordinals (initial_segment, in_, out, initial_segment_property, is_simulation_out, isinjective_initial_segment, equiv_initial_segment_simulation, path_initial_segment_simulation) | `theories/OrderTheory/InitialSegment.v` | 840 | 168 | reproved (no `PropResizing`: the segment's carrier lives in the join of the carrier's and the relation's universes; injectivity by transporting a simulation along a path of ordinals; the isomorphism stated from the segment at `a` to the one at `f a`) |
| HoTT.Sets.Ordinals (lt_Ordinal, is_mere_relation_lt_on_Ordinal, bound, bound_property, isembedding_initial_segment, Ordinal_is_ordinal, isomorphism_to_initial_segment, ordinal_initial) | `theories/OrderTheory/OrdinalOfOrdinals.v` | 840 | 155 | reproved (no `PropResizing`: the definition of `<` makes Rocq infer that an ordinal's relation shares its carrier's universe, `lt_Ordinal@{u u0} : Lt@{u u} Ordinal@{u0 u0}` with `u0 < u`; otherwise the upstream proofs) |
| HoTT.Sets.Ordinals (successor, lt_successor) | `theories/OrderTheory/OrdinalSuccessor.v` | 840 | 112 | adapted (the order on `A + Unit` an instance; `PropResizing` dropped) |
| HoTT.Sets.Ordinals (Section Image, limit, le_on_Ordinal, limit_is_upper_bound) | `theories/OrderTheory/OrdinalLimit.v` | 840 | 153 | reproved (no `PropResizing`: the carrier is the kernel's `Colimits.Quotient` of the index type by "the two initial segments are order isomorphic", small and equal to the path relation under Univalence, in place of the resized image; the order stated with `OrderIso` for the same reason; `le_Ordinal` an instance, a proposition under Funext) |
| HoTT.Algebra.Groups.Group | `theories/Algebra/GroupHom.v` | 1311 | 94 | reproved (a class over a map between carriers with explicit operations, after Hierarchy/Monoid, not a wild-category morphism of bundled groups) |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/Subgroup.v` | 1382 | 139 | reproved (a class over a predicate with explicit operations; the group of a subgroup as Hierarchy's `Group` record) |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/KernelImage.v` | 1382 | 87 | reproved (kernel and image as predicates with subgroup instances; injectivity iff trivial kernel as one equivalence of statements) |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/SubgroupGenerated.v` | 1382 | 85 | adapted (the words over explicit operations; the subgroup through the one-step criterion) |
| HoTT.Algebra.Groups.Subgroup | `theories/Algebra/NormalSubgroup.v` | 1382 | 174 | reproved (normality a class over a subgroup predicate; the coset relation with relation instances; a normalising tactic for group words, original) |
| HoTT.Algebra.Groups.QuotientGroup | `theories/Algebra/QuotientGroup.v` | 414 | 139 | reproved (the kernel's set quotient by the coset relation with explicit operations; the universal property as a map, a homomorphism instance and uniqueness; effectiveness under Univalence) |
| HoTT.Algebra.Groups.QuotientGroup, Classes.theory.ua_first_isomorphism | `theories/Algebra/FirstIsomorphism.v` | 687 | 106 | reproved (injectivity by gluing classes, Funext only; equivalences by surjective embedding) |
| HoTT.Classes.theory.ua_second_isomorphism, Algebra.Groups.Subgroup | `theories/Algebra/SecondIsomorphism.v` | 1610 | 126 | reproved (the group form H/(H∩N) ≃ HN/N of the universal-algebra statement; products described explicitly; injectivity by effectiveness under Univalence) |
| HoTT.Classes.theory.ua_third_isomorphism | `theories/Algebra/ThirdIsomorphism.v` | 195 | 106 | reproved (the group form (G/N)/(M/N) ≃ G/M; M/N as the image predicate of a homomorphism into G/N) |
| HoTT.Algebra.Groups.QuotientGroup, Algebra.Groups.Subgroup | `theories/Algebra/LeftCoset.v` | 1796 | 96 | reproved (the coset space of a subgroup predicate over explicit operations; each class equivalent to the subgroup by left translation; finite under Univalence by the kernel's `finite_quotient`) |
| HoTT.Algebra.Groups.Finite | `theories/Algebra/Lagrange.v` | 64 | 70 | reproved (`fcard_quotient` and `finadd_const` over the coset space; the order of a quotient group as the index, with the product form instead of division) |
| HoTT.Algebra.AbGroups.AbHom (the functoriality of `ab_hom`) | `theories/Algebra/AbHom.v` | 143 | 136 | reproved (homomorphisms as maps with an `IsGroupHom` instance; pointwise operations directly, not through biproducts) |
| HoTT.Algebra.AbGroups.Biproduct (injections, projections, its beta and eta laws) | `theories/Algebra/Biproduct.v` | 338 | 172 | reproved (a product of carriers with componentwise explicit operations; the bifunctor and twist lemmas left out) |
| HoTT.Algebra.Groups.Group, Algebra.AbGroups.Z, Algebra.AbGroups.FiniteSum | `theories/Algebra/IntPower.v` | 1440 | 129 | reproved (powers by the kernel's `int_iter` of left multiplication; uniqueness of the homomorphism from the integers added; finite sums as `sum_fin`) |
| HoTT.Algebra.AbGroups.Cyclic, Algebra.AbGroups.Z | `theories/Algebra/Cyclic.v` | 69 | 118 | reproved (the quotient by the image of multiplication by `n`, not a cokernel; generation by the class of 1 and the maps out added) |
| HoTT.Algebra.Groups.FreeGroup | `theories/Algebra/FreeGroupWords.v` | 582 | 132 | reproved (the kernel's `Quotient` of an inductive one-step reduction instead of a truncated coequalizer; the inverse of a word by recursion) |
| HoTT.Algebra.Groups.FreeGroup | `theories/Algebra/FreeGroup.v` | 582 | 147 | reproved (the extension to words as the free-monoid fold; the free group on any type; generation, functoriality and `IsFreeGroup` left out) |
| HoTT.Algebra.Groups.Presentation, UniMath Algebra.Free_Monoids_and_Groups | `theories/Algebra/Presentation.v` | 165 | 120 | reproved (the quotient of the free group by the normal closure of the relators, not a coequalizer of groups; finite presentations left out) |
| HoTT.Algebra.Rings.Ring | `theories/Algebra/RingHom.v` | 913 | 97 | reproved (a class over the operation classes rather than a record of bundled rings; isomorphisms as equivalences with the class) |
| HoTT.Algebra.Rings.Ideal | `theories/Algebra/Ideal.v` | 1253 | 161 | reproved (ideals as predicates with instances; preimages, the commutative case and the multiples of an integer added; products, quotients of ideals and annihilators left out) |
| HoTT.Algebra.Rings.Ideal | `theories/Algebra/IdealGenerated.v` | 1253 | 133 | reproved (over the words of `SubgroupGenerated`; principal ideals of a commutative ring as multiples added) |
| HoTT.Algebra.Rings.QuotientRing | `theories/Algebra/QuotientRing.v` | 184 | 130 | reproved (over the quotient group with operation-class instances; the kernel of the projection under Univalence and the commutative case added) |
| HoTT.Algebra.Rings.QuotientRing | `theories/Algebra/RingFirstIsomorphism.v` | 184 | 81 | reproved (injectivity of the induced map and the surjective case, not the isomorphism onto the image subring) |
| HoTT.Algebra.Rings.Ring | `theories/Algebra/ProductRing.v` | 913 | 93 | reproved (operation-class instances on the product type over the biproduct of the additive groups; the commutative case and uniqueness of the pairing added) |
| HoTT.Algebra.Rings.ChineseRemainder | `theories/Algebra/ChineseRemainder.v` | 153 | 145 | reproved (coprime as one in the sum of the ideals; injectivity on the quotient by the intersection directly under Univalence, not through the first isomorphism theorem; `chinese_remainder_prod` left out) |
| HoTT.Algebra.Rings.Localization (the operation instances) | `theories/Algebra/Localization.v` | 548 | 155 | reproved (a class over the operation classes; well-definedness in both arguments at once by `cring_paths`; powers left out) |
| HoTT.Algebra.Rings.Localization (with `rng_localization_ind`) | `theories/Algebra/LocalizationRing.v` | 548 | 99 | reproved (every ring law by `cring_paths` on representatives; invertibility as an explicit inverse `1 / s`) |
| HoTT.Algebra.Rings.Localization | `theories/Algebra/LocalizationRec.v` | 548 | 118 | reproved (inverses given as a function, made multiplicative by uniqueness of inverses; uniqueness of the induced map against any homomorphism agreeing on the ring) |
| HoTT.Algebra.Rings.Module | `theories/Algebra/Module.v` | 718 | 105 | reproved (a class over the operation classes with a `Scalar` action class, not a record over bundled abelian groups; scalars over finite sums added; right modules left out) |
| HoTT.Algebra.Rings.Module | `theories/Algebra/ModuleHom.v` | 718 | 92 | reproved (a class on maps; scalar multiplication over a commutative ring as a homomorphism added; the wild category of modules left out) |
| HoTT.Algebra.Rings.Module | `theories/Algebra/Submodule.v` | 718 | 141 | reproved (predicates with instances; the zero and whole submodules, intersections, sums and preimages added) |
| HoTT.Algebra.Rings.Module | `theories/Algebra/QuotientModule.v` | 718 | 151 | reproved (over the quotient group with operation-class instances; the kernel of the projection under Univalence and the universal property added; the first isomorphism theorem as injectivity and the surjective case) |
| HoTT.Algebra.Rings.Vector, Algebra.Rings.KroneckerDelta | `theories/Algebra/FreeModule.v` | 365 | 125 | reproved (vectors as functions on `Fin n` under Funext rather than lists of length `n`; sums with one nonzero term over `sum_fin`; the decomposition in the basis added) |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/Matrix.v` | 1049 | 150 | reproved (matrices as functions on `Fin m` and `Fin n` under Funext rather than vectors of vectors; sums as `sum_fin`, associativity by `sum_fin_swap`) |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/MatrixRing.v` | 1049 | 146 | reproved (the ring of square matrices as an instance; the action on vectors, its laws, and the correspondence with homomorphisms of free modules over a commutative ring original, after Mathlib `Matrix.toLin'`, `LinearMap.toMatrix'`) |
| HoTT.Algebra.Rings.Matrix | `theories/Algebra/MatrixTranspose.v` | 1049 | 159 | reproved (most laws hold by `idpath` on functions; the trace of a product of rectangular matrices; triangular matrices and minors left out) |
| HoTT.Algebra.Universal.Algebra | `theories/Algebra/UAlgebra.v` | 153 | 130 | adapted (restated: a symbol has a finite arity `n` with arguments indexed by `Fin n`, as in Coq-HoTT's `Classes.interfaces.ua_algebra`, rather than an arbitrary type of positions, so that quotient algebras exist without choice; the signature of pointed magmas and the algebra of natural numbers added as examples) |
| HoTT.Algebra.Universal.Homomorphism, Classes.theory.ua_homomorphism | `theories/Algebra/UAHom.v` | 560 | 138 | adapted (restated: finite arities; the wild-category instances left out; the inverse of a homomorphism whose maps are equivalences proved by `equiv_inj`) |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATerm.v` | 392 | 149 | adapted (restated: finite arities; the equivalence relation as Hierarchy's `IsEquivRel`, which includes being a family of propositions) |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATermSet.v` | 392 | 112 | adapted (restated: finite arities) |
| HoTT.Algebra.Universal.TermAlgebra | `theories/Algebra/UATermRec.v` | 392 | 102 | adapted (restated: finite arities; agreement of homomorphisms on variables as a lemma and uniqueness of the extension added) |
| HoTT.Algebra.Universal.Congruence, Classes.theory.ua_first_isomorphism, Algebra.Universal.TermAlgebra | `theories/Algebra/UACongruence.v` | 748 | 124 | adapted (restated: finite arities, uncurried; equivalence relations as Hierarchy's `IsEquivRel`; compatibility of the kernel by function extensionality rather than induction on curried arguments; equality as a congruence added) |
| HoTT.Classes.theory.ua_quotient_algebra | `theories/Algebra/UAQuotient.v` | 359 | 133 | reproved (operations by `fin_quotient_rec` rather than recursion on a list of sorts; the isomorphism when related elements are equal by an explicit inverse, without Univalence; uniqueness of the descended homomorphism added) |
| HoTT.Classes.theory.ua_subalgebra, ua_first_isomorphism, ua_homomorphism | `theories/Algebra/UASubalgebra.v` | 834 | 150 | reproved (restated: finite arities, uncurried; closure of the image by `fin_merely_choice`; isomorphisms as a class bundling the homomorphism property; paths of subalgebras under Univalence left out) |
| HoTT.Classes.theory.ua_first_isomorphism | `theories/Algebra/UAFirstIso.v` | 273 | 121 | reproved (restated: isomorphisms as `IsUAIso` under Funext, the paths of algebras under Univalence left out; the homomorphism property on classes of representatives by `fin_quotient_ind_hprop`, so no step needs Univalence) |
| HoTT.Classes.theory.ua_second_isomorphism | `theories/Algebra/UASecondIso.v` | 228 | 132 | reproved (restated: the classes meeting the subalgebra as the image of the homomorphism from the subalgebra to the quotient rather than through `in_class`; Univalence only for injectivity; stated as `IsUAIso`) |
| HoTT.Classes.theory.ua_third_isomorphism | `theories/Algebra/UAThirdIso.v` | 195 | 98 | reproved (restated: the congruence on the finer quotient as the kernel of the surjection, shown under Univalence to relate classes of related elements, so the theorem is the surjective first isomorphism theorem without transport along a path of algebras; stated as `IsUAIso`) |

On 2026-10-17 the thirty-one files that imported `canonical_names` only
for its classes and notations (the `StatsBook/` directory, `Reals/Axioms`,
`Ring`, `Order`, `Experiments/SpecEquiv`) switched to these two files,
each gaining a `Local Open Scope hierarchy_scope` line; `Reals/Axioms`
states its eight ring laws as plain universal statements instead of
Coq-HoTT's law classes. The line counts below are from after that change.

## FormalML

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

| FormalML module | Quince file | Upstream lines | Quince lines | Port kind |
| --- | --- | --- | --- | --- |
| ProbTheory/RealVectorHilbert (`Rvector_PreHilbert`, `Rvector_lim_complete`, `Rvector_Hilbert`, lines 1-1086 read) | `theories/Topology/Hilbert.v` | 1724 | 138 | reproved (over section 9's `fvec` and section 11's `dot`; the limit coordinatewise from a Cauchy sequence rather than a Cauchy filter; the Hilbert space a class over `IsInnerProduct` and `IsComplete`) |
| utils/RealAdd (section `power`, lines 1650-2010 read) | `theories/Analysis/RealPower.v` | 7114 | 233 | reproved (over Quince's `Rpower` on the `exp` and `ln` stubs; zero at a non-positive base; monotonicity in the exponent in place of `Rle_power`) |
| utils/RealAdd (`derivable_pt_lim_power'`, lines 1978-2010 read) | `theories/Analysis/PowerContinuity.v` | 7114 | 66 | reproved (continuity from the ε-δ form through `exp` and `ln`, not derivatives; zero included) |
| utils/RealAdd (`power_convex`, `power_ineq_convex`, `youngs_ineq`, section `power_minkowski`, lines 2078-2700 read) | `theories/Analysis/Young.v` | 7114 | 202 | reproved (convexity of `exp` and of `x ↦ xᵉ` from tangent lines, `1 + x ≤ exp x` and Bernoulli's inequality, not derivatives; Young through the weighted mean inequality; Minkowski's helper stated with the two norms) |
| ProbTheory/RandomVariableLpR (`IsLp` and its closure instances, `IsL1_Finite`, lines 1-470 read) | `theories/Measure/LpIntegrable.v` | 4680 | 219 | reproved (over any `[0, ∞]`-valued measure and section 13's integral; `IsLp` a class over the integrability of `power (Rabs f) p`; the norm a real number; no quotient yet) |
| ProbTheory/RandomVariableLpR (`Minkowski_rv` to `Minkowski`, lines 1060-1190 read) | `theories/Measure/Minkowski.v` | 4680 | 130 | reproved (the bound at `a`, `b` strictly above the norms, so upstream's three zero-norm cases become one limit) |
| ProbTheory/RandomVariableLpR (`IsLp_down_le`, `IsLp_Finite`, lines 244-435 read) | `theories/Probability/LpRandom.v` | 4680 | 146 | reproved (the bound `1 + power (Rabs f) p`; the monotonicity of the norms in the exponent, by Hölder, is original) |
| ProbTheory/RandomVariableLpR (`LpRRV`, `LpRRV_eq`, `LpRRVq` and its operations, `LpRRVq_norm` and its laws, lines 465-1060 and 1190-1400 read) | `theories/Measure/LpSpace.v` | 4680 | 177 | reproved (over any `[0, ∞]`-valued measure; the kernel's `Colimits.Quotient` for `quot`; the metric an `IsMetric` of section 12, not a Coquelicot uniform space); classes equal only for almost everywhere equal representatives, added 2026-10-19 for the conditional expectation |
| ProbTheory/RandomVariableLinf (`Linfty_term`, `Linfty_norm`, `IsLinfty`, `almostR2_abs_le_Linfty_norm`, `Linfty_norm_almostR2_eq`, `Linfty_norm0`, lines 1-660 read) | `theories/Measure/EssentialSup.v` | 2634 | 222 | reproved (over any `[0, ∞]`-valued measure; the infimum over the non-negative essential bounds a real number from the completeness axiom, not `Glb_Rbar`; attained through countable subadditivity) |
| ProbTheory/RandomVariableLinf (`IsLinfty_scale`, `IsLinfty_plus`, `Linfty_norm_scale`, `Linfty_norm_minkowski`, lines 650-1000 read) | `theories/Measure/LinfIntegrable.v` | 2634 | 165 | reproved (bounds carried by `ae`; the scaling law by dividing by `Rabs c`) |
| ProbTheory/RandomVariableLinf (`LiRRV`, `LiRRV_eq`, `LiRRVq` and its operations and norm laws, lines 1000-1400 read) | `theories/Measure/LinfSpace.v` | 2634 | 153 | reproved (the kernel's `Colimits.Quotient`; the metric an `IsMetric` of section 12) |
| ProbTheory/RandomVariableLpR (the finite sums inside `islp_Rbar_lim_telescope_abs`, lines 1860-1930 read) | `theories/Measure/LpSums.v` | 4680 | 154 | reproved (Minkowski's inequality for `Σ_{j < K} |dⱼ|` as a bound on `∫ |Σ dⱼ|ᵖ` in `[0, ∞]`, carried through the recursion in place of `IsLp`, whose closure lemmas raise its universe) |
| ProbTheory/RandomVariableLpR (`islp_Rbar_lim_telescope_abs`, `cauchy_filter_sum_abs`, `cauchy_filter_Rbar_rvlim1`, lines 1540-1930 and 2470-3100 read) | `theories/Measure/LpTelescope.v` | 4680 | 243 | reproved (sequences in place of Cauchy filters; the telescoping bound by monotone convergence, not Fatou's lemma; the limit by `Measure/AELimit`) |
| ProbTheory/RandomVariableLpR (the completeness of `LpRRVq_UniformSpace` through `cauchy_filter_sum`, lines 2290-2470 and 3330-3500 read) | `theories/Measure/LpComplete.v` | 4680 | 143 | reproved (a Cauchy sequence of functions; indices by bounded search under `ExcludedMiddle`, so no choice; the quotient's completeness blocked, see the backlog) |
| ProbTheory/RandomVariableLinf (`uniformly_convergent_cauchy_almostR2`, `Linf_sequential_complete`, lines 1790-2110 read) | `theories/Measure/LinfComplete.v` | 2634 | 130 | reproved (the pairwise bounds joined by a countable conjunction of almost-everywhere statements; the limit by `Measure/AELimit`; stated for sequences of functions) |
| ProbTheory/RandomVariableLpR (`LpRRVq_lim_complete`, lines 4470-4505 read) and ProbTheory/RandomVariableLinf (`LiRRVq_Linf_sequential_complete`, lines 2107-2140 read) | `theories/Measure/LpSpaceComplete.v` | 4680 and 2634 | 116 | reproved (completeness for sequences, not Cauchy filters; `IsLp` and `IsLinf` propositions, so the function types are sets and `HasTrChoice 0 nat`, a section hypothesis, picks representatives; the limit from `LpComplete` and `LinfComplete`) |
| ProbTheory/RandomVariableLpR (`LpRRVq_AbelianGroup`, `LpRRVq_ModuleSpace`, lines 860-950 read) | `theories/Measure/LpModule.v` | 4680 | 84 | reproved (section 9's `IsLeftModule` on the quotient; the operations named for a given `1 ≤ p`, since that proof is not a class; each law pointwise on representatives) |
| ProbTheory/RandomVariableL2 (`isfe_sqr_islp2`, `islp2_isfe_sqr`, `is_L2_mult_finite`, `L2RRVinner` and its laws, lines 1-310 and 560-600 read) | `theories/Measure/L2Inner.v` | 890 | 151 | reproved (over any `[0, ∞]`-valued measure and section 13's integral; the product dominated by `f² + g²` rather than bounded by Hölder) |
| ProbTheory/RandomVariableL2 (`L2RRVq_inner` and its laws, `L2RRVq_PreHilbert_mixin`, `L2RRVq_norm_norm`, `L2RRVq_Hilbert_mixin`, lines 700-890 read) | `theories/Measure/L2Hilbert.v` | 890 | 119 | reproved (section 12's `IsInnerProduct` and `IsHilbert`; the induced distance shown equal to `lp_dist`, completeness from `LpSpaceComplete` under `HasTrChoice 0 nat`) |
| ProbTheory/OrthoProject (`prob_space_sa_sub`, `prob_space_sa_sub_LpRRV_lift`, lines 1-250 read) | `theories/Measure/SubSigma.v` | 669 | 139 | reproved (over any `[0, ∞]`-valued measure, a function on all subsets, so only the σ-algebra changes; the integral over a sub-σ-algebra equal to the ambient one through the standard approximations) |
| ProbTheory/OrthoProject (`ortho_phi`, `ortho_phi_compatible_m`, `ortho_phi_closed`, `ortho_phi_complete`, lines 1-600 read) | `theories/Measure/L2Sub.v` | 669 | 138 | reproved (closedness from `closed_of_lim` and sequences picked by `HasTrChoice 0 nat` rather than Cauchy filters; the limit over the sub-σ-algebra from `lp_cauchy_limit`; the predicate resized under `ExcludedMiddle` to fit the universe of `L²`'s completeness) |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2q`, `conditional_expectation_L2`, lines 4200-4300 read) | `theories/Measure/CondExpL2.v` | 9121 | 106 | reproved (section 12's `ortho_proj` onto `l2_sub`; the characterisation, linearity, idempotence and the norm bound stated on the quotient) |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2fun_nonneg`, `conditional_expectation_L2fun_le`, lines 4596-4740 read) | `theories/Measure/CondExpOrder.v` | 9121 | 170 | reproved (over any `[0, ∞]`-valued measure, testing against the negative part of a `G`-measurable representative rather than an indicator; `|E u| ≤ E |u|` and self-adjointness added) |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation_tower`, `Condexp_factor_out`, lines 4199-4220 and 5978-5995 read) | `theories/Measure/CondExpTower.v` | 9121 | 144 | reproved (both from the uniqueness of the orthogonal projection; the factor bounded and `G`-measurable, so multiplication maps `L²` to itself) |
| ProbTheory/ConditionalExpectation (`conditional_expectation_L2fun_eq3`, `conditional_expectation_L2fun_unique2`, `conditional_expectation_L2fun_const`, `Condexp_Expectation`, lines 25-48, 4527-4610 and 5718-5728 read) | `theories/Measure/CondExpSets.v` | 9121 | 201 | reproved (over a measure with every set of finite measure; uniqueness from the integrals over the sets where the difference is positive and negative; the `L¹` bound from `|E u| ≤ E |u|`) |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation_unique`, `is_conditional_expectation_ale`, lines 482-535 and 1459-1470 read) | `theories/Measure/IntegrableSets.v` | 9121 | 148 | reproved (real-valued integrable functions over any `[0, ∞]`-valued measure; set integrals as integrals against indicators, moving by at most the `L¹` distance; uniqueness from the set where the difference is negative) |
| ProbTheory/ConditionalExpectation (`IsLp_min_const_nat`, lines 4607-4626 read) | `theories/Measure/IntegrableTruncation.v` | 9121 | 143 | reproved (the truncation `f 1_{|f| ≤ n}` of a real integrable function, in `L²` on a finite measure, converging in `L¹` by dominated convergence) |
| ProbTheory/ConditionalExpectation (`NonNegCondexp`, `ConditionalExpectation`, `Condexp_cond_exp`, lines 5325-5360 and 5492-5570 read) | `theories/Measure/CondExpL1Exists.v` | 9121 | 149 | reproved (the `L¹` limit over the sub-σ-algebra of the conditional expectations of the truncations, by `lp_cauchy_limit`, rather than monotone limits of positive and negative parts; mere existence, representatives picked by `HasTrChoice 0 nat`) |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation`, `ConditionalExpectation`, `Condexp_id`, `Condexp_L2`, lines 25-48, 5492-5500, 5665-5680 and 6060-6074 read) | `theories/Measure/CondExpL1.v` | 9121 | 144 | reproved (on the quotient `L¹`, defined by unique choice from mere existence and uniqueness; agreement with the `L²` conditional expectation) |
| ProbTheory/ConditionalExpectation (`Condexp_plus`, `Condexp_scale`, `Condexp_opp`, `Condexp_ale`, `Condexp_Expectation`, `Condexp_const`, `is_conditional_expectation_tower`, lines 5680-5690, 5718-5728, 5806-5900 and 4199-4220 read) | `theories/Measure/CondExpL1Laws.v` | 9121 | 238 | reproved (each law from uniqueness and set integrals on the quotient; non-negativity a proposition on classes; the `L¹` bound from the one set where a representative is negative) |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation_nneg_le`, `is_conditional_expectation_nneg_unique`, lines 204-501 read) | `theories/Measure/ExtendedSets.v` | 9121 | 205 | reproved (over any measure with every set of finite measure; the sets `{h ≤ c} ∩ {g > c + 1/(j+1)}` for the grid levels `c`, null since in `G`, cover `{h < g}`) |
| ProbTheory/ConditionalExpectation (`NonNegCondexp_direct`, `NonNegCondexp_direct_almost_increasing`, `NonNegCondexp`, `NonNegCondexp_cond_exp`, lines 4845-4867 and 5325-5358 read) | `theories/Measure/CondExpPosExists.v` | 9121 | 241 | reproved (for `[0, ∞]`-valued functions; the integrable conditional expectations of the simple approximations, picked by `HasTrChoice 0 nat`, made increasing everywhere by running maxima; monotone convergence for the set integrals) |
| ProbTheory/ConditionalExpectation (`is_conditional_expectation`, `NonNegCondexp_plus`, `NonNegCondexp_ale`, `is_conditional_expectation_tower`, lines 36-60, 5467-5490, 6499-6520 and 4199-4218 read) | `theories/Measure/CondExpPos.v` | 9121 | 163 | reproved (a relation with mere existence and uniqueness almost everywhere, not a function by a description axiom; agreement with the `L¹` conditional expectation on non-negative integrable functions) |
| ProbTheory/ConditionalExpectation (`NonNegCondexp_factor_out`, lines 6032-6075 read) | `theories/Measure/CondExpPosFactor.v` | 9121 | 175 | reproved (the integrals against a `G`-measurable `[0, ∞]`-valued factor in place of the equation of conditional expectations, from the defining property through finite combinations of indicators and monotone convergence rather than from uniqueness; the bound `∫ f h ≤ c ∫ h` for a conditional expectation below `c`); `measurable_ennreal_mult`, the product of two measurable maps to `[0, ∞]`, added later as an original lemma) |
| ProbTheory/VectorConditionalExpectation (`vector_FiniteConditionalExpectation`, `vector_FiniteConditionalExpectation_nth`, `vector_FiniteCondexp_rv`, `vector_FiniteCondexp_cond_exp`, `vector_FiniteCondexp_id`, `vector_FiniteCondexp_proper`, lines 1-160 and 175-275 read) | `theories/Measure/CondExpVector.v` | 739 | 183 | reproved (vectors of classes of the quotient `L¹`, componentwise; measurability and integrability componentwise, with no Borel σ-algebra on `Rⁿ`; on functions, representatives by the finite axiom of choice, unique almost everywhere) |
| ProbTheory/VectorConditionalExpectation (`vector_FiniteCondexp_nneg`, `vector_FiniteCondexp_const`, `vector_FiniteCondexp_Expectation`, `vector_FiniteCondexp_ale`, `vector_FiniteCondexp_scale`, `vector_FiniteCondexp_opp`, `vector_FiniteCondexp_plus`, `vector_FiniteCondexp_minus`, `vector_FiniteCondexp_tower`, lines 160-390 and 634-739 read) | `theories/Measure/CondExpVectorLaws.v` | 739 | 230 | reproved (each law componentwise from the `L¹` laws; new: `cond_exp1` a module homomorphism, so it commutes with constant matrices, from the universal property of the free module; the factor-out and Jensen laws not ported) |
| ProbTheory/Martingale (`IsStoppingTime`, `stopping_time_pre_event`, `is_stopping_time_as_alt`, `is_stopping_time_constant`, `is_stopping_time_min`, lines 842-1030 read), ProbTheory/SigmaAlgebras (`IsFiltration`, `is_filtration_le`, lines 2190-2215 read), ProbTheory/RandomVariable (`IsAdapted`, line 840 read) | `theories/Probability/Filtration.v` | 2185 | 136 | reproved (stopping times with values in `nat`, not `option nat`; the filtration a class over families of subsets) |
| ProbTheory/Martingale (`IsMartingale`, `is_martingale_sub_super_eq`, `is_martingale_eq_sub`, `is_martingale_eq_super`, `is_sub_martingale_neg`, `is_super_martingale_neg`, `is_sub_martingale_lt`, `is_martingale_lt`, `is_sub_martingale_expectation`, `is_martingale_expectation`, lines 24-560 read) | `theories/Probability/Martingale.v` | 2185 | 223 | reproved (by integrals over the sets of the filtration, over any measure; agreement with `cond_exp1` on a finite measure proved, not taken as the definition) |
| ProbTheory/Martingale (`martingale_transform`, `martingale_transform_predictable_martingale`, `martingale_transform_predictable_sub_martingale`, lines 1357-1716 read), ProbTheory/MartingaleStopped (`process_stopped_at`, `process_stopped_at_as_alt`, `process_stopped_at_alt_diff1_eq`, `process_stopped_at_sub_martingale`, `process_stopped_at_super_martingale`, `process_stopped_at_martingale`, lines 1-470 read) | `theories/Probability/StoppedProcess.v` | 3708 | 207 | reproved (transforms by the indicators of predictable sets only; the stopped process the transform by `{n < τ}`) |
| ProbTheory/MartingaleStopped (`optional_stopping_time_a_stopped_eq`, `optional_stopping_time_a`, `optional_stopping_time_sub_a`, `optional_stopping_time_super_a`, `process_stopped_at_martingale_expectation_0`, `process_stopped_at_sub_martingale_expectation_0`, lines 470-760 read) | `theories/Probability/OptionalStopping.v` | 1523 | 133 | reproved (bounded `nat`-valued stopping times; `E Y_τ ≤ E Y_N` for submartingales added, from the transform by `{τ ≤ n}`) |
| ProbTheory/MartingaleConvergence (`upcrossing_times`, `upcrossing_var`, `upcrossing_bound`, `upcrossing_bound_transform_ge`, lines 40-160 and 1560-1960 read) | `theories/Probability/Upcrossings.v` | 3763 | 111 | reproved (a two-state automaton on a real sequence, as in Durrett, Theorem 4.2.10, rather than the upcrossing times; the count real-valued; the bound by one invariant) |
| ProbTheory/MartingaleConvergence (`upcrossing_times_is_stop`, `upcrossing_bound_is_predictable`, lines 61-80 and 169-240 read) | `theories/Probability/UpcrossingStates.v` | 3763 | 169 | reproved (the automaton's states predictable; `(Y - a)⁺` a submartingale by integrals over `A ∩ {Y n > a}`, not by the conditional Jensen inequality) |
| ProbTheory/MartingaleConvergence (`upcrossing_var`, `upcrossing_bound_transform_ge`, `upcrossing_inequality`, lines 1932-2460 read) | `theories/Probability/UpcrossingInequality.v` | 3763 | 150 | reproved (the gain the transform by the upcrossing states, the complementary transform a submartingale; the count an integrable real function; no hypothesis `a < b`) |
| ProbTheory/MartingaleConvergence (the pointwise step of `martingale_convergence`, lines 2748-2756 and 2850-2880 read) | `theories/Probability/Oscillation.v` | 3763 | 179 | reproved (no extended lower and upper limits: a sequence infinitely often in `[-M, M]` crossing no interval between grid points of `Measure/RealDense` often converges to the supremum of the reals it is eventually above) |
| ProbTheory/MartingaleConvergence (`upcrossing_var_incr`, `upcrossing_times_none_bounds`, lines 2460-2480 and 2748-2756 read) | `theories/Probability/UpcrossingCount.v` | 3763 | 121 | reproved (for the automaton of `Probability/Upcrossings`: the count increasing, raised by each passage from `≤ a` to a later `≥ b`, so a bounded count rules out crossing often) |
| ProbTheory/MartingaleConvergence (`upcrossing_var_lim_isfe`, `martingale_convergence`, lines 2517-2530 and 2850-2880 read) | `theories/Probability/MartingaleConvergence.v` | 3763 | 244 | reproved (an `L¹`-bounded submartingale on a measure with every set of finite measure converges almost everywhere to an integrable real limit with absolute integral at most the bound; the limit `Measure/AELimit`'s `ae_lim`, not an extended limit; Durrett, Theorem 4.2.11, for the proof shape) |
| ProbTheory/Dynkin (`Pi_system`, `Lambda_system`, `lambda_complement_alt`, `Pi_Lambda_sa`, lines 1-353 read) | `theories/Measure/PiLambda.v` | 697 | 194 | reproved (the families predicates in `Type`, membership a proposition as a law; the complement law for any subset with the complement's members; the disjoint sequence by the differences of the finite unions, under `ExcludedMiddle`) |
| ProbTheory/Dynkin (`generated_lambda`, `pi_generated_lambda_pi`, `pi_generated_lambda_generated_sa`, `Dynkin`, lines 354-543 read) | `theories/Measure/Dynkin.v` | 697 | 147 | reproved (the generated λ-system an intersection over the universe below; the π-property proved inside each λ-system, so that `{V | A ⊓ V ∈ L}` stays at the level of `L`) |
| ProbTheory/Dynkin (`pi_prob_extension_unique`, lines 544-648 read) | `theories/Measure/MeasureUnique.v` | 697 | 127 | reproved (finite measures, agreement on the whole space a hypothesis; on any σ-algebra containing the π-system; at every universe under `HasTrChoice 0 nat` through `Measure/SigmaTree`) |
| CertRL/pmf_monad (`Pmf`, `Pmf_ext`, `Pmf_pure`, `dist_bind_outcomes`, `dist_bind_outcomes_cat`, `list_fst_sum_const_mult`, `dist_bind_sum1`, `Pmf_bind`, `Pmf_ret_of_bind`, `Pmf_bind_of_ret`, `Pmf_bind_of_bind`, lines 1-300 read) | `theories/MDP/Pmf.v` | 909 | 199 | reproved (weights reals with one `for_all` non-negativity proof rather than `nonnegreal`s; bind on raw outcome lists, so the monad laws are list equations; equality from the outcome list by `path_ishprop`, no proof irrelevance axiom; no ExtLib `Monad` instance) |
| CertRL/pmf_monad (`dist_bind_outcomes_alt`, `dist_bind_outcomes_alt_comm`, `Pmf_bind_comm`, `Pmf_map`, `Pmf_map_id`, `Pmf_map_ret`, `Pmf_map_bind`, `Pmf_map_comp`, `Pmf_prod`, lines 300-450 read) | `theories/MDP/PmfFunctor.v` | 909 | 180 | reproved (double sums as `flat_map` over Quince's inductive `Permutation`, swapped by induction on the outer list; the outcome list of a map computed; the swapped product a permutation of the reversed product, which upstream does not state) |
| CertRL/pmf_monad (`expt_value`, `expt_value_const_mul`, `expt_value_add`, `expt_value_sub`, `expt_value_minus`, `expt_value_le`, `expt_value_Rabs_Rle`, `expt_value_Rle`, `expt_value_bdd`, `expt_value_lbdd`, `expt_value_const`, `expt_value_pure`, `expt_value_bind`, `expt_value_bind_ret`, `expt_value_expt_value_pure`, `expt_value_prod_pmf`, lines 451-835 read) | `theories/MDP/PmfExpectation.v` | 909 | 231 | reproved (over outcome lists by induction; Fubini for the product in both orders from the permutation of `MDP/PmfFunctor`, which upstream does not state; no `ExcludedMiddle`) |
| CertRL/pmf_monad (`expt_value_sum_f_R0`, `expt_value_sum_comm`, `expt_val_bdd_aux`, `expt_value_Series`, `expt_value_ex_series`, lines 528-670 and 795-814 read) | `theories/MDP/PmfSeries.v` | 909 | 103 | reproved (restated: limits as `Un_cv` and sums as `infinite_sum` with the value named, rather than Coquelicot's `is_lim_seq` and `Series`; the limit for any pointwise limit, not only zero) |
| CertRL/pmf_monad (`variance`, `variance_eq`, `variance_le_expt_value_sqr`, `total_variance`, `list_sum_sqr_pos`, `total_variance_eq_sum`, `total_variance_le_expt_sqr`, lines 835-909 read) | `theories/MDP/PmfVariance.v` | 909 | 135 | reproved (restated: the total variance over one list of pairs rather than two zipped lists; the variance under return, a shift and a scaling added, original) |
| CertRL/pmf_prob (`pmf_PMF_fun`, `pmf_infinite_sum_finite`, `pmf_PMF`, lines 1-347 read) | `theories/MDP/PmfFinite.v` | 664 | 111 | reproved (restated: a finite probability space on the positions of the outcome list rather than a mass function on a countable type with decidable equality, so duplicates are not merged and no infinite sum is formed) |
| CertRL/pmf_prob (`ps_pmf`, `pmf_SimpleExpectation_value`, `pmf_value_SimpleExpectation`, `pmf_value_Expectation`, `pmf_value_FiniteExpectation`, lines 348-664 read) | `theories/MDP/PmfMeasure.v` | 664 | 118 | reproved (restated: on the discrete σ-algebra of any type, the image of `Probability/FiniteLebesgue`'s `fin_prob` under the outcome map; the integral by `Measure/ChangeOfVariables` and `expectation_finite` rather than simple functions on a restricted range; the Dirac measure under return added; under `Univalence` and `ExcludedMiddle`) |
| CertRL/mdp (`MDP`, `dec_rule`, `bind_stoch_iter`, `bind_stoch_iter_1`, `step_expt_reward`, `expt_reward`, `expt_reward0_eq_reward`, `expt_reward_succ`, `expt_reward_le_max_Rabs`, `sum_mult_geom`, `ex_series_ltv`, `ltv`, `Pmf_bind_comm_stoch_bind`, `ltv_corec`, lines 1-220 and 1087-1209 read) | `theories/MDP/Mdp.v` | 1737 | 202 | reproved (no MDP record: states, actions, transition and reward as section variables, only the value needing finite states; the n-step distribution recursing on the first step; the value the sum named by `sum_cv_compare`) |
| CertRL/mdp (`bellman_op`, `is_contraction_bellman_op`, `ltv_bellman_eq_ltv`, `ltv_bellman_op_fixpt`, `bellman_op_monotone_le`, `bellman_op_monotone_ge`, lines 1211-1325 read) | `theories/MDP/BellmanPolicy.v` | 1737 | 138 | reproved (section 12's `IsContraction` with the constant `γ`, so no case `γ = 0`; the fixed point `Topology/Contraction`'s `banach_fixed_point` in `Topology/SupMetric`'s metric; the convergence of the iterates stated) |
| CertRL/mdp (`bellman_max_op`, `bellman_max_op_monotone_le`, `bellman_max_op_monotone_ge`, `bellman_op_bellman_max_le`, `is_contraction_bellman_max_op`, lines 1326-1452 read) | `theories/MDP/BellmanOptimal.v` | 1737 | 138 | reproved (the maximum over actions `Analysis/FiniteArgmax`'s `amax` on a merely inhabited finite type; the contraction from `amax_dist`; the optimal value the Banach fixed point; value iteration stated) |
| CertRL/mdp (`monotone_le_preserv`, `monotone_ge_preserv`, `contraction_coinduction_Rfct_le`, `contraction_coinduction_Rfct_ge`, `ltv_Rfct_le_fixpt`, `greedy`, `greedy_argmax_is_max`, `exists_fixpt_policy`, lines 992-1084 and 1453-1516 read) | `theories/MDP/OptimalPolicy.v` | 1737 | 171 | reproved (coinduction by `banach_iter_lim` and an ε-argument at each point; greedy rules a predicate `IsGreedy`, one merely existing by the kernel's finite choice, so an optimal rule merely exists) |
| CertRL/mdp (`policy_improvement_1`, `policy_improvement_2`, `improved`, `improved_is_better_aux`, `improved_is_better`, `improved_tot`, `improved_tot_better`, `improved_has_better_value`, lines 1641-1737 read) | `theories/MDP/PolicyImprovement.v` | 1737 | 113 | reproved (the improved rule any rule greedy for the value, merely existing, rather than an argmax over a chosen list; a rule greedy for its own value optimal, original) |
| CertRL/qvalues (`act_expt_reward`, `Qvalue`, `Qvalue_expt_value`, `ltv_Qvalue`, `bellmanQbar`, `bellmanQbar_expt_value`, `is_contraction_bellmanQbar`, `bellmanQbar_bellman_max_op_fixpt`, `bellmanQbar_bellman_max_op_fixpt'`, `max_ltv_eq_fixpt'`, `greedy'`, `greedy_Qbar`, `exists_fixpt_policy'`, lines 1-288 read) | `theories/MDP/QValues.v` | 905 | 211 | reproved (Q-values `BellmanOptimal`'s `act_value` against the rule's value; the maximum over actions `amax`, so the contraction from `amax_dist` with no case `γ = 0`; the optimal Q-function the Banach fixed point, its maximum the optimal value, a rule maximal for it optimal; the rule's Bellman equation on Q-values, the bound by the optimal Q-function and Q-value iteration added, original) |
| CertRL/finite_time (`kliesli_iter_left`, `kliesli_iter_left_vector`, `ff_left`, `kliesli_iter_left_cons0`, `expt_reward_gen`, `ltv_fin`, `ltv_fin_cons_term1`, `expt_reward_cons4`, `ltv_fin_cons`, `ltv_fin_pure`, lines 194-290 read) | `theories/MDP/FiniteHorizon.v` | 406 | 172 | reproved (the value of a list of rules defined by its recursion, upstream's sum a theorem over the prefixes of a sequence of rules; the stationary case the partial sums of `Mdp`'s long-term value, converging to it, added, original) |
| CertRL/finite_time (`all_lists_upto`, `all_lists_upto_total`, `all_lists_upto_prod`, `Rmax_list_prod_equivlist_split`, `Rmax_list_dec_rule_split`, `max_ltv_fin`, `max_ltv_corec`, lines 21-192 and 292-406 read) | `theories/MDP/BackwardInduction.v` | 406 | 180 | reproved (lists of `n` rules the iterated product `rules n`, finite by HoTT's `finite_prod` and `finite_forall`; the maximum `amax`; backward induction's `opt_fin` bounds every list and is attained, merely, so it is the maximum and the maximum satisfies upstream's recursion; no `ExcludedMiddle`) |
| QLearn/infprod (`part_prod_n`, `part_prod`, `pos_part_prod_n`, `pos_part_prod`, `part_prod_n_S`, `ln_part_prod_n`, `ln_part_prod`, `initial_seg_prod`, `initial_seg_prod2`, `part_prod_n_shift`, `pos_sq_fun`, `part_prod_pos_sq_pos`, `inf_prod_sq_0`, `inf_prod_m_0`, `inf_prod_n_m_0`, `exp_sum_prod_f_R0`, `prod_sq_bounded_1`, `exp_sum`, `part_prod_le2`, lines 1-404, 678-690 and 916-1010 read) | `theories/Analysis/InfiniteProduct.v` | 2035 | 160 | reproved (one product, `Hierarchy/RangeSum`'s `prod_range` over the first `n` terms, the products from `m` those of the shifted sequence; positivity a hypothesis rather than `posreal` values; limits as `Un_cv`; the decrease in `n` for factors in `[0, 1]` added, original) |
| QLearn/infprod (`series_seq`, `log_product_iff_sum_logs`, `derivable_pt_ln`, `log_product_iff_product`, `is_product_iff_is_log_sum`, `is_lim_seq_pos`, `ex_product_iff_ex_log_sum`, lines 406-480 read) | `theories/Analysis/ProductLogSum.v` | 2035 | 93 | reproved (the log sums over the first `n` terms, matching the products; continuity from `Analysis/Continuity`'s `continuity_seq`, not derivability; existence of a limit a Σ-type) |
| QLearn/infprod (`l1_divergent`, `a1_pos_pf`, `Fprod_0`, `sum_inf_prod_0_lt1`, `sum_inf_prod_0`, `series_sq_finite_lim_0`, lines 481-722 and 959-1108 read) | `theories/Analysis/ProductDivergent.v` | 2035 | 126 | reproved (divergence `cv_infty`, eventually above every real, rather than a limit in `Rbar`; the products bounded by `exp` of minus the partial sums by `1 + x ≤ exp x`, not through logarithms; one statement for `0 ≤ aₙ ≤ 1`; a term below `ε` from its square below `ε²` by factoring, no square root; upstream's sum-splitting and non-negative series lemmas not needed) |
| QLearn/infprod (`Dvoretzky4_0`, `sum_bound_prod_A`, `sum_bound_prod_A_sigma1`, `Dvoretzky4_A`, `Dvoretzky4_A_Vpos`, `Dvoretzky4B`, `Dvoretzky4B_Vpos`, lines 724-914 and 1109-1580 read) | `theories/Analysis/RecursionBound.v` | 2035 | 228 | reproved (the recursion unrolled from every start, the tail of the sum and the product from that start made small in turn, so `max_prod_fun` and the `Dvoretzky4_8_5` bounds through it are not needed; the weighted noise a recursion on the start; one theorem for a non-negative sequence, the squared form its instance; no case on `Σ σ + V₀ = 0`, so no decidable equality of reals) |
| QLearn/infprod (section `Generalized_Harmonic_Series`, lines 1582-1911 read) | `theories/Analysis/HarmonicSeries.v` | 2035 | 183 | reproved (the harmonic sums at least `ln (n + 1)`, from `ln x ≤ x - 1`, rather than Cauchy condensation; divergence as `cv_infty`; one statement for `b ≥ 0`; the squared series by comparison with `Analysis/InverseSquares`; the terms tending to zero by squeezing) |
| QLearn/infprod (`Robbins_Monro_0` to `Robbins_Monro_2d`, `is_derive_Rsqr`, lines 1913-2035 read) | `theories/Analysis/RobbinsMonro.v` | 2035 | 126 | reproved (a factor `q` with `f r = q r` in place of `f u / u` for `u ≠ 0`; the optimal step a minimum of the cost by completing the square rather than a zero of its derivative; the factor below 1 added, original) |
| QLearn/Dvoretzky (`xm1_exp`, `part_prod_n_le_h`, `part_prod_n_le`, `Rmult_le_mult_1`, `prod_bounded_1`, `exp_part_prod`, `exp_part_prod_n`, `Fprod_not_0`, `pos1`, `prod_exp_bound`, `Fprod_B`, `Fprod_B2`, lines 197-700 read) | `theories/Analysis/ProductBounds.v` | 4167 | 163 | reproved (`exp (-2y) ≤ 1 - y` on `[0, 1/2]` from `1 - 1/x ≤ ln x`, not a derivative; the positive limit of `∏ (1 - aₙ)` merely exists, through the log sums of a tail and `Analysis/ProductLogSum`, not a decreasing sequence; the bound on `∏ (1 + aₙ)` a real rather than a `Lim_seq` in `Rbar`; the monotonicity lemmas are `Analysis/InfiniteProduct`'s) |
| QLearn/Dvoretzky (`ConditionalExpectation_rv`, `FiniteConditionalExpectation_rv`, `Dvoretzky_rel`, `Dvoretzky_8_F_le_1`, lines 1-195 and 701-736 read) | `theories/MDP/DvoretzkyL2.v` | 4167 | 162 | reproved (any sub-σ-algebra over which `Tₙ (Xₙ)` is measurable, not only the one generated by `Xₙ`; the conditional expectation the `L²` projection of `Measure/CondExpL2`, so the cross term vanishes by the projection's defining property, not by pulling a factor out of an `L¹` conditional expectation; square integrability as the hypotheses; under `ExcludedMiddle`, `Univalence` and `HasTrChoice 0 nat`) |
| QLearn/Dvoretzky (`DS_1_helper`, `DS_1_part1`, `DS_1_part2`, lines 745-1282 read) | `theories/Analysis/DermanSacksCore.v` | 4167 | 145 | reproved (the recursion without growth factors; one invariant, the larger of a constant and the start minus the sums of `e`, bounds the recursion shifted by the partial sums of `d`, in place of a maximum over a list of restart points; divergence as `cv_infty`; no decidable order of the reals) |
| QLearn/Dvoretzky (`DS_lemma1`, lines 1283-1521 read) | `theories/Analysis/DermanSacks.v` | 4167 | 160 | reproved (the recursion divided by the partial products of `1 + bₙ`; the divided `δ` Cauchy by Abel's inequality; the start index removed by shifting) |
| utils/Sums (`no_worst_converge_div`, lines 2568-2600 read) | `theories/Analysis/SeriesThresholds.v` | 2603 | 169 | reproved (the thresholds explicit from the rests, `√(√rₙ + 1/(n + 1))`, rather than chosen; the terms over the squared thresholds telescope against `2 √rₙ`, so the conclusion is partial sums bounded by `2 √l`) |
| QLearn/Dvoretzky (`DS_Dvor_11_12_Y_fun`, `DS_Dvor_11_12_Y`, lines 1522-1615 read) | `theories/Probability/SmallNoise.v` | 4167 | 104 | reproved (the bound `|Yₙ| ≤ αₙ` with the maximum taken where it is used; the probabilities' partial sums bounded rather than summed; Markov's inequality on `Yₙ²`) |
| QLearn/Dvoretzky (the bound `Haux` and the pathwise part of `Dvoretzky_DS`, lines 1835-1904 read) | `theories/Analysis/SignClamp.v` | 4167 | 145 | reproved (the sign replaced by the clamp of `t / a` to `[-1, 1]` at the noise threshold `a`, a composite of maxima, agreeing with the sign where `|t| > max (a, al)`; the recursion along one path stated for real sequences) |
| QLearn/Dvoretzky (`IsFiniteExpectation_mult_sign`, `DS_Dvor_ash_6_2_1`, `Dvoretzky_DS`, lines 1616-1904 read) | `theories/MDP/DvoretzkyAS.v` | 4167 | 215 | reproved (the sign of `Tₙ` replaced by the clamp of `Tₙ / αₙ` from `Analysis/SignClamp`; the null set off which the noise is small and the signed noise summable stated once, `noise_pathwise`; the noise orthogonal to the past through the `L²` projection of `Measure/CondExpL2`; the signed noise's series by `Probability/SquareMartingale` rather than Kolmogorov's inequality) |
| utils/Sums (`no_best_diverge`, lines 2495-2531 read), QLearn/Dvoretzky (`Dvoretzky_DS_scale_prop`, lines 2296-2361 read) | `theories/Analysis/DivergentScale.v` | 4167 | 206 | reproved (the factor `1 / (1 + Σ_{k≤n} gₖ)` explicit rather than chosen, its scaled series divergent by blocks on which the partial sums double; divergence as `cv_infty`) |
| QLearn/Dvoretzky (`Dvoretzky_DS_extended_almost` to `Dvoretzky_DS_extended_theta`, `no_best_diverge_fun`, `no_best_diverge_stochastic`, `Dvoretzky_DS_scale_prop_stochastic`, lines 1905-2295 and 2362-2533 read) | `theories/MDP/DvoretzkyExtended.v` | 4167 | 223 | reproved (one null set from `noise_pathwise` for every form; the random bounds' hypotheses intersected by `ae_countable`; the scaled factor explicit along each path, so no choice over the sample space; no measurability asked of the random bounds) |
| QLearn/Dvoretzky (`DS_X`, `DS_X1`, `DS_Xn_v`, `DS_Xnd_v`, `DS_Xdn_v_rv`, `DS_Tdn_adapted`, `Dvoretzky_DS_extended_simpl` to `Dvoretzky_DS_extended_simple_vec_theta`, lines 2529-3291 read) | `theories/MDP/DvoretzkySimple.v` | 4167 | 236 | reproved (the process built from its recursion, its adaptedness derived from `X₀` over `F₀` and the noise over `Fₙ₊₁`; the history a sequence frozen after `n` under the σ-algebra of `Measure/SequenceSigma` in place of a vector in `Rⁿ⁺¹`; every form θ-centred; the scaled forms are `dvoretzky_scaled_ae` of `MDP/DvoretzkyExtended`) |
| QLearn/Dvoretzky (`isfe_almost_condexp_sqr_bounded` to `isfe_rvsqr_rvmult_almost_01`, the second-moment bound inside `Dvoretzky_converge_W_alpha_beta_isf_seq_sum`, lines 3293-3700 read) | `theories/Probability/NoiseMoment.v` | 4167 | 147 | reproved (the finiteness lemmas an integrability instance and `Rabs` bounds; `E (w b)² ≤ c E b²` for `b` in `[-1, 1]` measurable over `G` by `Measure/CondExpPosFactor`; the clamp to `[0, 1]` replacing a factor bounded almost surely) |
| QLearn/Dvoretzky (`Dvoretzky_converge_W_alpha_beta_isf_seq_sum`, lines 3500-3750 read) | `theories/MDP/DvoretzkyAlphaBeta.v` | 4167 | 189 | reproved (through `dvoretzky_scaled_ae` with `γₙ = αₙ`; `wₙ` square integrable as a hypothesis and the bound on its conditional second moment as a conditional expectation of `Measure/CondExpPos` below `c`; the noise's conditional expectation zero through the clamped factor and `Measure/CondExpTower`; the unused hypothesis `Σ βₙ = ∞` dropped) |
| QLearn/Dvoretzky (`Dvoretzky_converge_W_alpha_beta_uniform`, `Lim_seq_sum_nneg_bounded_ex_series`, `Dvoretzky_converge_W_alpha_beta`, lines 3750-4167 read) | `theories/MDP/DvoretzkyAlphaBetaBounds.v` | 4167 | 182 | reproved (bounds on the partial sums of `Σ βₙ²`, the uniform one on the tails from one `N`; the almost-sure bound derived from the uniform one; the unused hypotheses `Σ βₙ = ∞` and `Σ βₙ² < ∞` dropped) |
| QLearn/Tsitsiklis (`lemma1_bounded_alpha_beta`, `lemma1_bounded_alpha_beta_uniform`, lines 1-161 read) | `theories/MDP/TsitsiklisLemma1.v` | 11973 | 141 | reproved (the adaptedness of the process built from `W₀` by induction; the noise `wₙ βₙ` as in `MDP/DvoretzkyAlphaBeta`; the averaging form `βₙ = αₙ` for bounded conditional second moments; the unused hypothesis `Σ βₙ = ∞` dropped) |
| QLearn/Tsitsiklis (the events `tau_coll`, `tau_int` and the indicators `IB` inside `lemma1_alpha_beta`, lines 162-300 read) | `theories/Probability/BelowLevel.v` | 11973 | 105 | reproved (the event that `B₀, ..., Bₜ` stay at most a level by recursion on `t`, in `Fₜ` for adapted `B`; the indicator of a meet; `≤ k` rather than `< k`) |
| QLearn/Tsitsiklis (`lemma1_alpha_beta`, `lemma1_alpha_beta_uniform`, `lemma1_alpha_beta_alt`, lines 162-983 read) | `theories/MDP/TsitsiklisTruncation.v` | 11973 | 250 | reproved (the truncated noise drives its own process, equal to `W` where the truncation never acts; the conditional second moment below `Bₙ` as a conditional expectation of `wₙ²` below `Bₙ`; in the form with one bound `b`, `Bₙ` the real part of that conditional expectation; `lemma1_alpha_beta_alt_uniform` and `lemma1_alpha_alpha` instances not stated) |
| QLearn/uniform_converge (`is_lim_seq'_uniform_almost`, `is_lim_seq'_uniform_is_lim_almost`, `uniform_converge_sq`, `uniform_converge_sum_sq`, `uniform_converge_sum_sq_le_1`, lines 1-296 read) | `theories/Measure/UniformAE.v` | 424 | 117 | reproved (over any measure; the index `N` given rather than merely existing, since `ae` carries its null set; the limit of the partial sums any function, not `Lim_seq`; distances by `Rdist`) |
| QLearn/Tsitsiklis (`lemma1_alpha_beta_shift`, lines 984-1108 read) | `theories/MDP/TsitsiklisShift.v` | 11973 | 138 | reproved (the shifted filtration an instance; the bound on `Σ βₙ²` on partial sums; the conditional second moment below `Bₙ` with `sup Bₙ` finite almost surely, as in `MDP/TsitsiklisTruncation`; the unused hypothesis `Σ βₙ = ∞` dropped; `N` the sum of the two indices) |
| QLearn/Tsitsiklis (`lemma2_part1`, `lemma2_part2`, `lemma2`, `lemma2_alpha_pos`, `lemma2_almost`, `lemma2_almost_alpha_pos` and their `_beta` forms, lines 1110-1491 read) | `theories/MDP/TsitsiklisLemma2.v` | 11973 | 176 | reproved (one statement for the step sizes `α` and `β`, the bounds on `β` being unused; the split at every `t` rather than at successors; the index `T` merely existing at each point rather than a function of the point chosen by `exists_almost`; over any measure) |
| QLearn/Tsitsiklis (`lemma8_part1`, `lemma8_part2`, `lemma8_abs`, `lemma8_abs_part2`, `lemma8_abs_combined`, `Y_prod`, `Y_lim`, `Y_alpha_beta_le`, `Y_lim_beta`, `Y_limsup_beta_const`, their `_beta` and `_almost` forms, lines 1492-2603 read) | `theories/MDP/TsitsiklisSandwich.v` | 11973 | 231 | reproved (one statement for `α` and `β`; `|x₀| ≤ D` the only bound on `x` used; the comparison sequence below its closed form directly, not through a second recursion; eventual bounds in place of `LimSup_seq`, the index merely existing at each point; over any measure) |
| QLearn/Tsitsiklis (`lemma3_pre0`, `lemma3_pre1`, `lemma3_pre1_beta`, lines 2604-2824 read) | `theories/MDP/TsitsiklisStarts.v` | 11973 | 113 | reproved (any finite index set in place of vectors; the bound of a finite family by induction on `Fin n` in place of `list_max`; one statement for `α` and `β`; the rising step by the decidable order of the reals, without `ExcludedMiddle`) |
| QLearn/Tsitsiklis (`lemma3`, `lemma3_Jaakkola_beta`, `lemma3_almost`, `lemma3_almost_Jaakkola_beta`, lines 2825-3238 read) | `theories/MDP/TsitsiklisLemma3.v` | 11973 | 203 | reproved (any index set; one statement for `α` and `β`; the drift any sequence below `Gₜ`; the running maximum through the one property used; the late start found rather than assumed, so `G` eventually constant and `M` not divergent) |
| QLearn/Tsitsiklis (the sequences `M` and `G` and the assertions on them inside `Tsitsiklis1`, lines 3239-3560 read) | `theories/MDP/TsitsiklisScale.v` | 11973 | 214 | reproved (`G` rises to `M` itself rather than to the least power `G₀ (1 + ε)ᵏ` above it, so it is adapted as a maximum with an indicator; the running maximum by recursion rather than over a list) |
| QLearn/Tsitsiklis (the constants `γ`, `G0`, `ε` and the bound on `(A + B M²)/G²` inside `Tsitsiklis1`, lines 3239-3330 and 3700-3740 read) | `theories/MDP/TsitsiklisConstants.v` | 11973 | 152 | reproved (`ε = (1 - β)/2` with `γ (1 + ε) ≤ 1` rather than `ε = 1/γ - 1`; `G₀ = (D + 1)/ε + 1`; the bound `A + B (1 + ε)²`) |
| QLearn/Tsitsiklis (the scaled noise `ww`, its conditional expectation and conditional second moment inside `Tsitsiklis1`, lines 3560-3740 read) | `theories/MDP/TsitsiklisNoise.v` | 11973 | 103 | reproved (any bounded factor measurable over `G` in place of `1/Gₜ`; the conditional expectation zero by the factor law of the `L²` projection; the conditional second moment through the integral form of the factor law) |
| QLearn/Tsitsiklis (the scaled noise `ww`, the runs `WW` and their almost-sure convergence by `lemma1_alpha_alpha` inside `Tsitsiklis1`, lines 3560-4000 read) | `theories/MDP/TsitsiklisRuns.v` | 11973 | 224 | reproved (coordinates `Fin n` in place of vectors, the maximum norm by recursion on `n`; `1/Gₜ` measurable as `1/max(Gₜ, 1)`, a continuous map of `Gₜ`; the scale any adapted map at least 1 and the moment bound any `b` with `b/Gₜ² ≤ K`) |
| QLearn/Tsitsiklis (`Tsitsiklis1`, lines 3239-4217 read) | `theories/MDP/TsitsiklisTheorem1.v` | 11973 | 196 | reproved (the drift any adapted sequence below `β ‖xₜ‖ + D` rather than a measurable map of `xₜ`; the iterates' adaptedness derived; the moment bound by the square of the running maximum; through lemma 3's running maximum not diverging, a nondecreasing sequence that does not diverge bounded by `ExcludedMiddle`; the bound merely existing at each point rather than a random variable chosen over the sample space) |

## Original

No upstream proof. `Reals/Axioms.v` follows the shape of Rocq Stdlib's
`Raxioms.v` (an Archimedean ordered field declared axiomatically) but is
written fresh against Coq-HoTT, its operations registered as instances
of the `Hierarchy` classes and, since 2026-10-17, its laws one axiom
`IsArchimedeanField R` of `Hierarchy/OrderedRing`; `Ring.v`, `Order.v`, `Inequalities.v` and
`Pow.v` are new; `OrderTheory/GaloisConnection.v` and `ClosureOperator.v`
(2026-10-17) are original over `Hierarchy/Orders`, with Mathlib's
statement lists; `Sum.v` (2026-10-17) is the Stdlib-named facade over
`Hierarchy/RangeSum`; `Combinatorics/Permutation.v` (2026-10-17) is
the permutation relation on the kernel's lists, with Rocq Stdlib's
`Lists.Permutation` as statement list only. `Hierarchy/Power.v`,
`Combinatorics/Binomial.v` and `Counting.v` (2026-10-17) are powers on
the hierarchy, the binomial theorem and the bridge from the kernel's
`fcard` to Quince's sums, with Mathlib's statement shapes; `Reals/Pow.v`
became a facade over `Power.v` the same day. `Reals/MinMax.v`, `Abs.v`,
`AbsTriangle.v` and `Dist.v` (2026-10-17) are the maximum, minimum,
absolute value and distance on the axiomatic reals, with Rocq Stdlib's
`Rbasic_fun.v` and `Rfunctions.v` as statement lists only;
`Reals/Archimedean.v` and `Analysis/Sequences.v`, `LimitAlgebra.v`,
`LimitOrder.v` (2026-10-17) are convergent sequences and the algebra,
order and Archimedean limits, with Stdlib's `Rseries.v`, `SeqProp.v`
and `Rlimit.v` as statement lists only and the truncated existential
in place of `exists`; `Analysis/Series.v`, `PowLimit.v` and
`GeometricSeries.v` (2026-10-17) are series, the vanishing of powers
below one and the geometric series, with Stdlib's `Rfunctions.v`,
`PartSum.v` and `Rseries.v` as statement lists only;
`Analysis/FunctionLimits.v` and `Continuity.v` (2026-10-17) are limits
of functions at a point and continuity, with Stdlib's `Rlimit.v` and
`Ranalysis1.v` as statement lists only; `Analysis/Derivatives.v` and
`ChainRule.v` (2026-10-17) are derivatives at a point, with Stdlib's
`Ranalysis1.v`, `Ranalysis2.v` and `Rderiv.v` as statement lists
only; `Analysis/CauchyComplete.v` and `MonotoneConvergence.v`
(2026-10-17) are Cauchy completeness and monotone convergence from the
completeness axiom, with Stdlib's `Rseries.v`, `SeqProp.v` and
`Rcomplete.v` as statement lists only; `Analysis/IntervalCover.v` and
`ExtremeValue.v` (2026-10-17) are bounds and extreme values on closed
intervals, with Stdlib's `Rtopology.v` and `Ranalysis1.v` as statement
lists only; `Analysis/Rolle.v` and `MeanValue.v` (2026-10-17) are
Rolle's theorem, the mean value theorem and monotonicity, with Stdlib's
`Rolle.v` and `MVT.v` as statement lists only. `Analysis/ExpDerivative.v` and
`LnDerivative.v` (2026-10-17) are the derivatives and continuity of
the stubbed `exp` and `ln`, from the stub axioms alone, with Stdlib's
`Exp_prop.v` and `Rpower.v` (rocq-stdlib 9.1.0) as statement lists
only; Stdlib's proofs go through power series and the inverse-function
rule, Quince's through a quadratic bound on the error. `Analysis/UniformContinuity.v` (2026-10-17) is
Heine-Cantor on [a, b] under `ExcludedMiddle`, with Stdlib's
`Rtopology.v` and `RiemannInt.v` (`Heine_cor2`) as statement lists
only; Stdlib goes through compactness of [a, b], Quince through the
supremum argument of `IntervalCover.v`. `Analysis/DarbouxSums.v`,
`Integral.v` and `IntegralContinuous.v` (2026-10-17) are the Darboux
integral on [a, b] and the integrability of continuous functions, with
Stdlib's `RiemannInt.v` as a statement list only; Stdlib integrates by
step functions over either order of the endpoints, Quince by Darboux
sums with `a ≤ b`. `Analysis/DarbouxAlgebra.v`, `DarbouxPlus.v`,
`IntegralLinear.v` and `IntegralAdditive.v` (2026-10-17) are the
linearity, monotonicity, bounds and additivity of that integral, with
the same Stdlib file as a statement list only. `Analysis/IntegralDerivative.v`,
`Primitive.v` and `FTC.v` (2026-10-17) are the two forms of the
fundamental theorem of calculus, with the same Stdlib file as a
statement list only; Stdlib's `FTC_Riemann` asks for a continuously
differentiable function, Quince's for a derivative on [a, b] and an
integrable `f`. `Analysis/Improper.v`, `ImproperComparison.v`,
`ImproperLine.v` and `ImproperExp.v` (2026-10-17) are improper
integrals over half-lines and the line; Rocq Stdlib has none, so they
have no statement list. `Analysis/IntermediateValue.v` and
`MonotoneInverse.v` (2026-10-18) are the intermediate value theorem and
the continuous inverse of a continuous strictly increasing function,
with Stdlib's `Rsqrt_def.v` (`IVT`) and `Ranalysis5.v` as statement
lists only; Stdlib bisects, Quince takes the least upper bound, and
neither file needs `ExcludedMiddle`. `Analysis/IntegrationRules.v`
(2026-10-18) is integration by parts and by substitution, with Stdlib's
`RiemannInt.v` and `NewtonInt.v` as statement lists only.
`Analysis/TaylorPoly.v` and `Taylor.v` (2026-10-18) are Taylor
polynomials and the Lagrange remainder, with Spivak's *Calculus* as the
statement list only. `Analysis/AbsoluteSeries.v`, `RatioTest.v`,
`Radius.v` and `CauchyProduct.v` (2026-10-18) are absolute
convergence, the ratio test, the radius of convergence and Mertens'
theorem, with Stdlib's `Rseries.v`, `PartSum.v`, `Alembert.v`,
`PSeries_reg.v` and `Cauchy_prod.v` as statement lists only; Stdlib
proves the Cauchy product for two absolutely convergent series, Quince
for one. `Analysis/UniformConvergence.v`, `UniformDerivative.v`,
`PowerSeriesTerms.v` and `PowerSeries.v` (2026-10-18) are uniform
convergence, the M-test, the derivative of a uniform limit and the
continuity and termwise derivative of power series, with Stdlib's
`PSeries_reg.v` as a statement list only; Stdlib's
`derivable_pt_lim_CVU` asks for continuous derivatives, Quince's does
not. `Analysis/ExpSeries.v`, `ExpBinomial.v` and `ExpModel.v`
(2026-10-18) are the exponential series and its proof of the four
`Analysis/Exp` axioms, with Stdlib's `Exp_prop.v` as a statement list
only. `Analysis/LnModel.v` (2026-10-18) is its inverse by the
intermediate value theorem, a model of the two `Analysis/Ln` axioms, with
Stdlib's `Rpower.v` as a statement list only. `Analysis/ParamCover.v`,
`ParamContinuity.v` and `ParamDerivative.v` (2026-10-18) are parametric
integrals, original, with Spivak's *Calculus* as a statement list only. `Analysis/LipschitzIntegrable.v`,
`Pi.v`, `JointContinuity.v`, `GaussianDerivative.v` and `Gaussian.v`
(2026-10-18) are original; the proof of the Gaussian integral by
differentiation under the integral sign follows the outline of K.
Conrad's expository note "The Gaussian integral", cited for the idea
only, nothing copied. `Combinatorics/FinSumPermute.v`, `FiniteSum.v`
and `Probability/FiniteSpace.v`, `Conditional.v`, `Expectation.v`
(2026-10-18) are original, with Mathlib's probability mass functions as
statement shapes only. `Probability/Markov.v`, `BinomialMoments.v`
and `WeakLaw.v` (2026-10-18) are original, with standard statements;
the binomial moments are re-proved by the recursion in the number of
trials, not taken from the StatsBook binomial files.
`Analysis/IntegralPiecewise.v`, `ExpPolyDecay.v`, `ImproperPiecewise.v`
and `Probability/Density.v`, `UniformDensity.v`,
`ExponentialDensity.v` (2026-10-18) are original, with textbook
statements. `Analysis/ImproperAlgebra.v` and `Probability/DiffEntropy.v`
(2026-10-18) are original, with Cover and Thomas, *Elements of
Information Theory*, chapter 8, as a statement list only. `Analysis/ImproperSubstitution.v`, `GaussianTail.v` and
`Probability/NormalDensity.v`, `NormalEntropy.v` (2026-10-18) are
original, with the same statement list for the normal entropy. `Probability/DensityKL.v` (2026-10-18) is original, with the same
statement list. `Probability/FiniteSelection.v`, `Independence.v`,
`IndependentComplements.v`, `UnionBound.v` and `BorelCantelli.v`
(2026-10-18) are original, with Durrett, *Probability: Theory and
Examples*, sections 1.1, 2.1 and 2.3, as a statement list only;
FormalML was not read. `Analysis/` (2026-10-17) stubs the exponential and the
logarithm with six axioms, the textbook properties from which Rocq
Stdlib's Exp_prop.v, Rpower.v and R_sqrt.v derive the identities the
statistics line uses; the lemma names follow Stdlib's, nothing is
copied, and `sqrt`, `pow` and `Rpower` are definitions.
`Experiments/SpecEquiv.v` is a demonstration written for the HoTT
experiment. `Reals/Construction/` (three files, 311 lines) was an
unfinished attempt at constructive rationals on Coq-HoTT's
`natpair_integers` and `field_of_fractions`, with two axioms; it was
retired on 2026-10-17 when `Numbers/Rationals*` landed the rationals
as a decidable ordered field on the kernel's quotient with no axiom.
`Numbers/IntSign.v`, `RationalsOrder.v` and `RationalsOrderedField.v`
are original: the fraction order a/b ≤ c/d iff a*d ≤ c*b follows the
`Zle` pattern of Coq-HoTT's `natpair_integers`, the statement list is
`Hierarchy/OrderedRing`, and every law is lifted from fractions
through a Boolean encoding so that no Funext is assumed.

`NumberTheory/` (2026-10-18) starts with the integers' divisibility,
gcd and Bézout: `Algebra/Divisibility.v` gives the laws of the
existing `multiples_of` in a commutative ring, and the four
`NumberTheory/Int*` files reach the kernel's `Spaces.Nat.Division`
(`NatDivides`, `nat_gcd`, `nat_bezout`, imported and not re-proved)
through the natural absolute value, with Rocq Stdlib 9.1.0
`ZArith.Znumtheory` as the statement list only. The primes row
(`PrimeDivides`, `InfinitePrimes`, `PrimeFactorization`, with
`Combinatorics/PermutationCons`) uses the kernel's `IsPrime`, `Prime`,
`nat_divides_prime_l`, `exists_prime_divisor` and `prime_factorization`
the same way, and proves the uniqueness the kernel leaves open.
`IntMod`, `IntModUnits` and `IntModField` are the integers modulo `n`
over section 9's `QuotientRing`, with Mathlib's `ZMod` as the statement
list only; `IntResidue`, `IntModFinite`, `Totient`, `Euler` and
`Algebra/FiniteAbelianPower` give Euler's and Fermat's theorems by the
product of a finite abelian group, not through Lagrange's theorem, so
no Univalence is assumed. Wilson's theorem (`Combinatorics/ListNoDup`,
`Algebra/InversePairs`, `WilsonResidues`, `Wilson`) is Gauss's pairing
proof over lists, with Mathlib's `ZMod.wilsons_lemma` as the statement
only. The Chinese remainder theorem for the integers (`IntCRT`,
`IntModCRT`) specialises section 9's `ChineseRemainder`; its round
trips are checked on least residues, so no Univalence is assumed.

`LinearAlgebra/` (2026-10-18) starts on section 9's free modules and
matrices: vectors over a field are `fvec`, with no second type.
`VectorSpace` gives the span as the image of the combination map,
linear independence, the standard basis and cancellation of a non-zero
scalar; `LinearMap` gives the equivalence of matrices with linear maps
and invertibility, over any commutative ring. Coq-HoTT's
`Algebra.Rings.Vector` and `Matrix` (commit `fd312335`) and UniMath's
`Algebra.Matrix` (commit `5ed6c6b7`) were read for coverage; neither
states the span, independence or the correspondence with maps, so the
files are original, with Mathlib's statements as the list only.

| Quince file | Lines | Note |
| --- | --- | --- |
| `theories/Smoke.v` | 18 | original |
| `theories/Hierarchy/OrderStructures.v` | 133 | original (structure records for the order and lattice predicates; mechanical) |
| `theories/Hierarchy/AlgebraStructures.v` | 195 | original (structure records for the algebra and ordered-algebra predicates; mechanical) |
| `theories/Hierarchy/RangeSum.v` | 213 | original (folds, sums and products over the naturals below n under the monoid, semiring, ring and ordered-ring classes, with the exchange of two range folds; shapes from Mathlib `Finset.sum_range_*`) |
| `theories/Hierarchy/DiagonalSum.v` | 99 | original over `Hierarchy/RangeSum` (the enumeration `diag_pair` of `nat * nat` by diagonals, the inverse of Cantor's pairing, surjective; `tri`; a range fold split into blocks; the fold over the first `tri D` pairs equal to the fold of row folds, over a commutative monoid) |
| `theories/Combinatorics/ListSum.v` | 113 | original (folds, sums and products on the kernel's lists; range folds as list folds over `seq`; `sum_fin` over the kernel's `Fin`) |
| `theories/Combinatorics/ListSumMap.v` | 72 | original (sums of mapped lists: extensionality under `InList`; under a semiring the pointwise sum, left and right scalar multiples and the constant map, after Mathlib's `List.sum_map_add`, `List.sum_const`) |
| `theories/Combinatorics/ListConcat.v` | 61 | original (`list_concat` on the kernel's lists, its `app` and `list_map` laws, the sum of a flattened list under a monoid) |
| `theories/Combinatorics/ListMap2.v` | 32 | original (two laws of the kernel's `list_map2` with truncating defaults: a second-argument map is a `list_map`, a post-composed function factors out) |
| `theories/Combinatorics/Permutation.v` | 247 | original (the inductive `Permutation` relation on the kernel's lists and the invariance of length, membership, maps, concatenation, reversal and commutative folds; proofs structural so they compute; statement list of Rocq Stdlib `Lists.Permutation`, nothing copied) |
| `theories/Hierarchy/Power.v` | 151 | original (`npow` under `Mult`, `One` and its laws under the monoid, semiring and ordered-ring classes; shapes from Mathlib `Monoid.npow` and its `pow_*` lemmas) |
| `theories/Combinatorics/Binomial.v` | 170 | original (the binomial theorem under `IsSemiRing` and a commutative multiplication, by Pascal's rule, which the kernel's `nat_choose` satisfies by computation; the row sum of Pascal's triangle; shape of Mathlib `add_pow`) |
| `theories/Combinatorics/Counting.v` | 95 | original (the kernel's `finadd` is `sum_fin`; cardinalities of decidable subsets of `Fin n` as sums of indicators; shapes from Mathlib `Fintype.card_sigma`, `Finset.card_eq_sum_ones`) |
| `theories/Combinatorics/FinArith.v` | 88 | original (sums, products and sigmas of `Fin` types as `Fin` of the sum, product and `sum_fin`, by induction from the kernel's rearrangements; the statements are UniMath's `weqfromcoprodofstn`, `weqfromprodofstn`, `weqstnsum1`) |
| `theories/Combinatorics/FinSumPermute.v` | 94 | original (`sum_fin` invariant under permutations, over the kernel's `fin_equiv_hfiber`) |
| `theories/Combinatorics/FiniteSum.v` | 148 | original (`fsum` over a finite type by `merely_rec_hset` through any enumeration, with its extension, zero and sum laws; since 2026-10-19 a family vanishing away from one point sums to its value there) |
| `theories/Reals/Sum.v` | 85 | original (`sum_f_R0` and the Stdlib `PartSum` names the StatProofBook route uses, each one application of RangeSum; nothing copied) |
| `theories/OrderTheory/KnasterTarski.v` | 104 | original (least and greatest fixpoints of a monotone endomap of a complete lattice; shapes from Mathlib `Order.FixedPoints`) |
| `theories/OrderTheory/GaloisConnection.v` | 150 | original (adjunctions between `IsPartialOrder` carriers; monotonicity, unit and counit, triple identities, uniqueness of each adjoint, identity, composition, the opposite order; shapes from Mathlib `Order.GaloisConnection`) |
| `theories/OrderTheory/ClosureOperator.v` | 156 | original (closure and kernel operators, closed elements, both from a Galois connection, the connection of a closure operator onto its closed elements; shapes from Mathlib `Order.Closure`) |
| `theories/Numbers/IntRing.v` | 114 | original (Stdlib `ring` for `Int` through a decidable Prop-valued equality; axiom-free) |
| `theories/Numbers/IntSign.v` | 102 | original (Boolean sign tests on `Int`, invariant under a positive factor; cancellation, antisymmetry) |
| `theories/Numbers/RationalsOrder.v` | 232 | original (comparison tests on fractions descended to `Q` by `Quotient_rec2`; the orders decidable by computation; total order, ordered ring) |
| `theories/Numbers/RationalsOrderedField.v` | 191 | original (strict order, strictly ordered ring, decidable trichotomy, `isorderedfield_Q`, apartness) |
| `theories/Numbers/RationalsConstructive.v` | 50 | original (the rationals as a constructive ordered field of HoTT Book section 11.2, through `isconstructiveorderedfield_decidable`) |
| `theories/Numbers/RationalsTactic.v` | 157 | original (Stdlib `ring` and `field` for `Q` through a decidable Prop equality, after `Numbers/IntRing` and `Reals/Ring`; the midpoint and density) |
| `theories/Numbers/Cuts.v` | 139 | original (two-sided Dedekind cuts after the HoTT Book's definition 11.2.1, statements only; paths of cuts under Univalence, the cuts a set, the rational cuts) |
| `theories/Numbers/RationalsArchimedean.v` | 103 | original (a bound for a fraction by integer cases written through `of_nat`, `Q_archimedean`, `Q_archimedean_scaled`) |
| `theories/Numbers/CutsApprox.v` | 74 | original (the HoTT Book's approximation lemma for cuts, statement only: locatedness stepped by induction and the Archimedean property) |
| `theories/Numbers/CutsAdd.v` | 138 | original (addition with locatedness by approximation, negation and zero; HoTT Book 11.2 definitions, statements only) |
| `theories/Numbers/CutsAddLaws.v` | 136 | original (commutativity and associativity through sums of predicates, unit by roundedness, inverses by approximation, each a `path_cut`) |
| `theories/Numbers/RationalsMinMax.v` | 205 | original (mixed strict and non-strict order lemmas on Q for sums, negation, products by a factor of known sign, inverses, min and max; the strict-order helpers moved here from `CutsApprox` and `CutsAdd`) |
| `theories/Numbers/QIntervals.v` | 122 | original (a product of interval points lies above and below corner products, by sign cases; `prod_bound`; `diff_bound` over a box) |
| `theories/Numbers/CutsBox.v` | 142 | original (boxes of witnesses, corners above and below, `min4`, `max4`, `corners_disjoint` through a common point) |
| `theories/Numbers/CutsBoxDecide.v` | 120 | original (`box_close`, `box_decide`: a coarse box bounds the sides, a narrow box inside it decides) |
| `theories/Numbers/CutsMult.v` | 118 | original (`cut_mult` through corner products after the HoTT Book 11.2, statement only; `cut_mult_comm`, `cut_one`) |
| `theories/Numbers/CutsSep.v` | 105 | original (`cut_eq_sep`: equality of cuts from separation by roundedness and locatedness; `below_point`, `above_point`; common points of witness intervals) |
| `theories/Numbers/CutsMultLaws.v` | 190 | original (the multiplication laws through `triple_point`, each a separation at one common point) |
| `theories/Numbers/CutsOrder.v` | 110 | original (`cut_lt` by a rational between, `cut_le` by inclusion of lower predicates, after the HoTT Book 11.2, statements only; irreflexive, transitive, cotransitive, partial order, rational cuts) |
| `theories/Numbers/CutsOrderAlg.v` | 114 | original (monotone addition, `0 < 1`, positive and non-negative products, `cut_archimedean`) |
| `theories/Numbers/CutsInv.v` | 148 | original (reciprocal lemmas on Q; `cut_inv_pos` for a cut above zero, after the HoTT Book 11.2, statement only; locatedness at the reciprocals) |
| `theories/Numbers/CutsInvLaw.v` | 70 | original (`cut_mult_inv_pos` by separation at witness points) |
| `theories/Numbers/CutsRing.v` | 100 | original (operation and order instances on `Cut`; the abelian group, multiplicative monoid and commutative ring under Univalence; `Q_cut_plus`, `of_nat_cut`) |
| `theories/Numbers/CutsField.v` | 189 | original (under the section hypotheses `ExcludedMiddle` and `Univalence`: trichotomy, the inverse by cases, a decidable field and an Archimedean strictly ordered ring; `Print Assumptions` shows only the kernel's gated axioms) |
| `theories/Numbers/CutsComplete.v` | 123 | original (under `ExcludedMiddle`: completeness in the shape of `Reals/Completeness`; the bound's predicates decided to `Unit` or `Empty` to stay in the cuts' universe without resizing) |
| `theories/Hierarchy/OrderedField.v` | 145 | original (mixed transitivity, the sign of a difference, sums of positive elements, decidable paths from trichotomy, positivity of inverses; Mathlib's `lt_of_lt_of_le`, `sub_pos`, `inv_pos` for the statement list) |
| `theories/Hierarchy/OrderedSquares.v` | 147 | original (differences, monotone multiplication, squares in an ordered field; Mathlib's `sub_nonneg`, `mul_self_nonneg`, `mul_self_eq_zero`, `abs_le_of_sq_le_sq` for the statement list), added 2026-10-18 for section 11's inner products |
| `theories/Numbers/DecFieldTactic.v` | 144 | original (Stdlib `ring` and `field` for any commutative ring or decidable field with decidable paths, generic in the carrier after `Numbers/IntRing` and `Reals/Ring`; a registering section unsets universe polymorphism) |
| `theories/Numbers/OfInt.v` | 177 | original (`of_int` into any ring by the sign, the ring-map laws by the kernel's `Int_ind`, monotone and injective into a strictly ordered ring; statement list of Coq-HoTT `Classes.interfaces.integers` and Mathlib's `Int.cast`) |
| `theories/Numbers/OfQ.v` | 200 | original (fraction identities by `dec_field` in one monomorphic section; `of_Q` into any ordered field by `Quotient_rec` with the ring-map laws and inverses, the latter by uniqueness of inverses; statement list of Coq-HoTT `Classes.interfaces.rationals` and Mathlib's `Rat.cast`) |
| `theories/Numbers/OfQOrder.v` | 131 | original (`of_Q` strictly monotone, reflecting both orders and injective; statement list of Coq-HoTT `Classes.orders.fields`, `Classes.theory.rationals` and Mathlib's `Rat.cast_strictMono`) |
| `theories/Numbers/LinearForm.v` | 232 | original (linear forms over `Q` as a constant and a coefficient list, their operations and denotation in an ordered field through `of_Q`, the ring identities by `dec_ring` in one monomorphic section; shape of Rocq Stdlib `micromega/RingMicromega`, `EnvRing` only) |
| `theories/Numbers/LinearTerm.v` | 152 | original (the syntax of linear terms, its denotation and normalisation to a linear form with soundness, inverses of atom-free terms as constants; shape of Stdlib `EnvRing`'s `PExpr`, `norm_aux_spec` only) |
| `theories/Numbers/LinearConstraint.v` | 117 | original (strict and non-strict constraints over linear forms, positive combinations and the contradiction test, with soundness; the certificate idea of Rocq Stdlib `micromega/Fourier`, `RingMicromega`'s `checker` only) |
| `theories/Numbers/FourierMotzkin.v` | 224 | original (Fourier-Motzkin elimination over `Q`, the refutation sound in any ordered field; coefficients reduced by `Numbers/RationalsReduce` after every step; examples computed by conversion; soundness only) |
| `theories/Numbers/RationalsReduce.v` | 89 | original (a fraction divided by the gcd of numerator and denominator, the candidate kept only when a cross-multiplied test passes; `Q_reduce` the identity on `Q`, so the unary integers of a long computation stay small) |
| `theories/Numbers/LinarithSound.v` | 139 | original (hypotheses as pairs of linear terms, the reflective soundness theorem, negation of the goal by trichotomy; Rocq Stdlib `Lra`'s design in outline only) |
| `theories/Numbers/Linarith.v` | 190 | original (the tactic `linarith` over any `IsOrderedField`: Ltac reification whose denotation is the goal up to conversion, atoms for products of two non-constant factors and inverses of non-constant terms, the check by `vm_compute`; the user interface of Rocq Stdlib `Lra`, the name of Mathlib's `linarith`; no plugin) |
| `theories/Numbers/LinarithTests.v` | 131 | original (eighteen lemmas of `Reals/Order` and `Reals/Inequalities` restated over any ordered field and each proved by one `linarith`, with examples of scalars and atoms, halves and thirds as inverses of constants, and quarters in several hypotheses) |
| `theories/Experiments/SpecEquiv.v` | 171 | original |
| `theories/Reals/Axioms.v` | 248 | original (since 2026-10-17 one structure axiom, `IsArchimedeanField R`, and eight for the type and operations; the laws of Stdlib's `Raxioms.v` are projections under Stdlib's names) |
| `theories/Reals/Order.v` | 68 | original |
| `theories/Reals/Inequalities.v` | 247 | original (positivity and cancellation lemmas, opposites, two-sided addition and right multiplication, the non-negative square, after Stdlib's RIneq names) |
| `theories/Reals/Pow.v` | 103 | original (since 2026-10-17 a facade: `pow` is `Hierarchy/Power`'s `npow` at `R`, the Rocq Stdlib `Rfunctions` names projections; Bernoulli's inequality) |
| `theories/Reals/MinMax.v` | 172 | original (`Rmax`, `Rmin` by `Rle_lt_dec`; Stdlib `Rbasic_fun` names) |
| `theories/Reals/Abs.v` | 139 | original (`Rabs` by the sign; Stdlib `Rbasic_fun` names) |
| `theories/Reals/AbsTriangle.v` | 74 | original (the triangle inequalities; Stdlib `Rbasic_fun` names) |
| `theories/Reals/Dist.v` | 97 | original (`Rdist x y := Rabs (x - y)`; Stdlib `Rfunctions` names) |
| `theories/Reals/Completeness.v` | 65 | original (stub: one axiom, `completeness`, Stdlib `Raxioms` shape over `R -> HProp` with truncated boundedness and inhabitation) |
| `theories/Reals/Archimedean.v` | 96 | original (the terms `/ INR (S n)` eventually below any positive `eps`; Stdlib `RIneq`, `Rlimit` names) |
| `theories/Analysis/Exp.v` | 119 | original (stub: four axioms; the rest derived) |
| `theories/Analysis/Ln.v` | 121 | original (stub: two axioms; the rest derived) |
| `theories/Analysis/Rpower.v` | 53 | original (defined as exp (y * ln x)) |
| `theories/Analysis/Sqrt.v` | 89 | original (defined by cases on trichotomy; `sqrt_exp_ln`, `ln_sqrt`, `sqrt_mult` added 2026-10-18) |
| `theories/Analysis/Sequences.v` | 128 | original (`Un_cv` with the truncated existential, a proposition under Funext; Stdlib `Rseries`, `SeqProp` names) |
| `theories/Analysis/LimitAlgebra.v` | 121 | original (the algebra of limits; Stdlib `SeqProp` names) |
| `theories/Analysis/LimitOrder.v` | 76 | original (limits and order, the squeeze; Stdlib `SeqProp`, `Rlimit` shapes) |
| `theories/Analysis/Series.v` | 94 | original (`infinite_sum` as `Un_cv` of `sum_f_R0`; Stdlib `Rfunctions`, `PartSum` names) |
| `theories/Analysis/PowLimit.v` | 89 | original (`pow_lt_1_zero` through Bernoulli's inequality and a squeeze; Stdlib `Rfunctions` name) |
| `theories/Analysis/GeometricSeries.v` | 60 | original (the finite and infinite geometric series; Stdlib `Rfunctions`, `PartSum` (`tech3`), `Rseries` names) |
| `theories/Analysis/FunctionLimits.v` | 175 | original (the punctured neighbourhood with a truncated existential; `limit_pt` for Stdlib's `limit1_in` off the point) |
| `theories/Analysis/Continuity.v` | 105 | original (`continuity_pt` as the limit at the value, as in Stdlib; the full-neighbourhood form by `R_decidable_paths`; Stdlib `Ranalysis1` names) |
| `theories/Analysis/Derivatives.v` | 197 | original (`derivable_pt_lim` as `limit_pt` of the difference quotient at 0; Stdlib `Ranalysis1` names; `derivable_pt_lim_quadratic`, a derivative from an error bound quadratic in the increment) |
| `theories/Analysis/ChainRule.v` | 116 | original (the chain rule through the Caratheodory slope, by `R_decidable_paths`) |
| `theories/Analysis/CauchyComplete.v` | 82 | original (`Cauchy_crit`; `R_complete` from the completeness axiom applied to the reals eventually below the sequence, constructively) |
| `theories/Analysis/MonotoneConvergence.v` | 64 | original (`growing_cv` under `ExcludedMiddle` as a section hypothesis, the statement implying LPO) |
| `theories/Analysis/IntervalCover.v` | 102 | original (under `ExcludedMiddle`: `lub_approx`; `interval_cover`, local bounds of a class closed under maximum give a global bound, by the supremum argument) |
| `theories/Analysis/ExtremeValue.v` | 100 | original (bounds and extreme values on [a, b] under `ExcludedMiddle`) |
| `theories/Analysis/Rolle.v` | 158 | original (`Rolle` under `ExcludedMiddle` through the extreme value theorem) |
| `theories/Analysis/MeanValue.v` | 104 | original (under `ExcludedMiddle`: `MVT` through Rolle and the chord) |
| `theories/Analysis/ExpDerivative.v` | 111 | original (`(1 - h) (exp h - 1 - h) ≤ h * h` from the stub axioms, then `derivable_pt_lim_quadratic`; Stdlib `Exp_prop` names, proof different: Stdlib differentiates the power series) |
| `theories/Analysis/LnDerivative.v` | 127 | original (`(1 + t) (t - ln (1 + t)) ≤ t * t` from the stub axioms; Stdlib `Rpower` names, proof different: Stdlib inverts the derivative of `exp`) |
| `theories/Analysis/UniformContinuity.v` | 148 | original (`Heine_cor2` under `ExcludedMiddle` by the supremum of the points with a modulus; Stdlib `Rtopology`, `RiemannInt` names, proof different: Stdlib uses compactness) |
| `theories/Analysis/DarbouxSums.v` | 169 | original (lower and upper sums inductive over a partition with any bounding constant per piece); since 2026-10-19 a lower sum bounds the function below and an upper sum above |
| `theories/Analysis/Integral.v` | 154 | original (`Riemann_integrable` as the Darboux criterion, `RiemannInt` by `completeness` on the lower sums; Stdlib `RiemannInt` names, proof different: Stdlib uses step functions) |
| `theories/Analysis/IntegralContinuous.v` | 138 | original (`continuity_implies_RiemannInt` under `ExcludedMiddle` through `Heine_cor2` and `archimedes`; Stdlib `RiemannInt` name, proof different) |
| `theories/Analysis/DarbouxAlgebra.v` | 144 | original (monotonicity, scaling and splitting of Darboux sums) |
| `theories/Analysis/DarbouxPlus.v` | 70 | original (`lower_sum_shift`; `lower_sum_plus` over two partitions by splitting one at the points of the other; `upper_sum_plus` by negation) |
| `theories/Analysis/IntegralLinear.v` | 197 | original (integrability by squeezing; Stdlib `RiemannInt_P10`, `P13`, `P19` statements, proof different) |
| `theories/Analysis/IntegralAdditive.v` | 111 | original (Chasles' relation; Stdlib `RiemannInt_P22`, `P23`, `P24`, `P26` statements, proof different) |
| `theories/Analysis/IntegralDerivative.v` | 121 | original (the derivative of an integral from bounds on its increments) |
| `theories/Analysis/Primitive.v` | 116 | original (under `ExcludedMiddle` for `f` continuous everywhere, the oriented `primitive` by `Rle_lt_dec`; Stdlib `primitive`, `RiemannInt_P9`, `P28` statements, proof different) |
| `theories/Analysis/FTC.v` | 122 | original (under `ExcludedMiddle`: `FTC_Riemann` through bounds on increments; Stdlib `FTC_Riemann` statement, proof different) |
| `theories/Analysis/Improper.v` | 125 | original (improper integrals over a half-line and their algebra) |
| `theories/Analysis/ImproperComparison.v` | 109 | original (under `ExcludedMiddle`, the comparison test as the least upper bound of the integrals over [a, b]) |
| `theories/Analysis/ImproperLine.v` | 119 | original (improper integrals over the line as a joint limit, and from two halves by Chasles); since 2026-10-19 the integrals over `[-n, n]` tend to the improper integral |
| `theories/Analysis/ImproperExp.v` | 109 | original (under `ExcludedMiddle`, the improper integral of the exponential decay by `FTC_Riemann`) |
| `theories/Analysis/IntermediateValue.v` | 136 | original (the intermediate value theorem by the least upper bound of the points where `f ≤ 0`; no `ExcludedMiddle`) |
| `theories/Analysis/MonotoneInverse.v` | 173 | original (the inverse through the intermediate value theorem after clamping, continuous at interior points by a bracket) |
| `theories/Analysis/IntegrationRules.v` | 123 | original (under `ExcludedMiddle`: integration by parts by the product rule and `FTC_Riemann`; substitution by the chain rule into the oriented `primitive`) |
| `theories/Analysis/TaylorPoly.v` | 132 | original (`Rfact` from the kernel's `factorial`; the derivative of the Taylor polynomial in its centre telescopes to `D (S n) t (x - t)^n / n!`) |
| `theories/Analysis/Taylor.v` | 119 | original (under `ExcludedMiddle`: the Lagrange remainder by Rolle on an auxiliary function, for `a < x`) |
| `theories/Analysis/AbsoluteSeries.v` | 149 | original (the comparison test through the Cauchy criterion; the geometric series absolutely) |
| `theories/Analysis/RatioTest.v` | 141 | original (the ratio test, with the limit form at `k = (L + 1) / 2`) |
| `theories/Analysis/Radius.v` | 118 | original (Abel's lemma; the radius by completeness, its inside under `ExcludedMiddle`) |
| `theories/Analysis/CauchyProduct.v` | 159 | original (Mertens' theorem by a split at an index) |
| `theories/Analysis/UniformConvergence.v` | 118 | original (uniform convergence on `[lo, hi]`, continuity of the limit at interior points, the Weierstrass M-test) |
| `theories/Analysis/UniformDerivative.v` | 157 | original (under `ExcludedMiddle`: differentiation of a uniform limit by the mean value theorem, without continuity of the derivatives) |
| `theories/Analysis/PowerSeriesTerms.v` | 133 | original (partial sums of a power series and their derivatives, bounded by the ratio test) |
| `theories/Analysis/PowerSeries.v` | 122 | original (continuity by the M-test and Abel's lemma; the derivative under `ExcludedMiddle`) |
| `theories/Analysis/ExpSeries.v` | 108 | original (the exponential series converges at every radius by the ratio test) |
| `theories/Analysis/ExpBinomial.v` | 108 | original (the Cauchy coefficients of the exponential are the binomial theorem divided by `n!`, without binomial coefficients) |
| `theories/Analysis/ExpModel.v` | 127 | original (the functional equation by Mertens' theorem; the record `ExpModel` of the four `Analysis/Exp` axioms and `exp_series_model`) |
| `theories/Analysis/LnModel.v` | 139 | original (the logarithm by the intermediate value theorem; the record `LnModel` of the two `Analysis/Ln` axioms and `ln_series_model`) |
| `theories/Analysis/ParamCover.v` | 93 | original (the tube lemma on [a, b] by the supremum argument of `IntervalCover`) |
| `theories/Analysis/ParamContinuity.v` | 182 | original (joint continuity on a rectangle gives uniform continuity there and a continuous parametric integral) |
| `theories/Analysis/ParamDerivative.v` | 126 | original (`slice_quotient`, `integral_quotient`, `param_derivative`: Leibniz's rule) |
| `theories/Analysis/LipschitzIntegrable.v` | 74 | original (uniformly continuous and Lipschitz functions are integrable) |
| `theories/Analysis/Pi.v` | 161 | original (`pi` as twice the integral of `1 / (1 + x^2)` over [0, 1], with bounds) |
| `theories/Analysis/JointContinuity.v` | 130 | original (joint continuity at a point and its algebra) |
| `theories/Analysis/GaussianDerivative.v` | 188 | original; outline from K. Conrad, "The Gaussian integral" (the parametric integral and its derivative) |
| `theories/Analysis/Gaussian.v` | 205 | original; outline from K. Conrad, "The Gaussian integral" (the bounds and limit giving `gaussian_integral`) |
| `theories/Probability/FiniteSpace.v` | 172 | original (finite probability spaces, events and their laws, the uniform space) |
| `theories/Probability/Conditional.v` | 107 | original (conditional probability, total probability, Bayes, independence) |
| `theories/Probability/Expectation.v` | 99 | original (random variables and expectation; spaces from mass functions) |
| `theories/Probability/Markov.v` | 96 | original (variance, Markov and Chebyshev) |
| `theories/Probability/BinomialMoments.v` | 184 | original (the binomial distribution, its total mass, mean and variance by recursion) |
| `theories/Probability/WeakLaw.v` | 76 | original (the weak law of large numbers for Bernoulli trials) |
| `theories/Analysis/IntegralPiecewise.v` | 175 | original (functions agreeing on an open interval have the same integral over its closure) |
| `theories/Analysis/ExpPolyDecay.v` | 113 | original (polynomials times exponential decay vanish at infinity) |
| `theories/Analysis/ImproperPiecewise.v` | 172 | original (improper integrals of functions that vanish, are shifted, agree, or have a primitive) |
| `theories/Probability/Density.v` | 112 | original (densities, distribution functions, expectation and variance as relations with uniqueness) |
| `theories/Probability/UniformDensity.v` | 205 | original (the uniform density, its distribution function, mean and variance) |
| `theories/Probability/ExponentialDensity.v` | 183 | original (the exponential density, its distribution function, mean and variance) |
| `theories/Analysis/ImproperAlgebra.v` | 106 | original (the whole-line counterparts of `Analysis/Improper`'s lemmas) |
| `theories/Probability/DiffEntropy.v` | 118 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only |
| `theories/Analysis/ImproperSubstitution.v` | 150 | original (improper integrals along affine substitutions by `RiemannInt_substitution_le`, of derivatives vanishing at infinity) |
| `theories/Analysis/GaussianTail.v` | 85 | original (bounds and vanishing of the Gaussian and its first moment) |
| `theories/Analysis/VectorBounds.v` | 100 | original over section 11's `DotProduct` and `EuclideanNorm` (squared norms in `R`ⁿ: finite sums monotone, `|u + v|² ≤ 2 |u|² + 2 |v|²`, coordinates below the norm, `|A h|² ≤ K |h|²` with `K` the sum of squared entries, for matrices and through `matrix_of_hom` for linear maps; Mathlib `Matrix.frobenius_norm_mulVec` for the shape) |
| `theories/Analysis/FrechetDerivative.v` | 233 | original over `Analysis/VectorBounds` (`HasDerivativeAt`: a linear map with remainder `|r h|² ≤ ε |h|²` near `0`, squared so that no square root is needed; constants, linear maps, sums and scalars; continuity at the point; Spivak, *Calculus on Manifolds*, chapter 2; Mathlib `HasFDerivAt` for the shape) |
| `theories/Analysis/DirectionalDerivative.v` | 192 | original over `Analysis/FrechetDerivative` and section 5's `Derivatives` (directional and partial derivatives through `derivable_pt_lim`; a derivative gives them, so it is unique and is the Jacobian of the partials; linear maps have their entries as partials; Spivak, chapter 2, theorem 2-7; Mathlib `HasFDerivAt.hasLineDerivAt`, `HasFDerivAt.unique` for the shapes) |
| `theories/Analysis/VecChainRule.v` | 165 | original over `Analysis/FrechetDerivative` (the chain rule: `g ∘ f` has the derivative `M ∘ L`, through the remainder `r_g k + M (r_f h)` and the bound `|f (x + h) - f x|² ≤ C |h|²` near `0`; Spivak, *Calculus on Manifolds*, chapter 2, theorem 2-2; Mathlib `HasFDerivAt.comp` for the shape) |
| `theories/Analysis/Gradient.v` | 246 | original over `Analysis/FrechetDerivative`, `DirectionalDerivative` and `VecChainRule` (`HasGradientAt`: maps `R`ⁿ `→ R` as maps into `fvec 1` with derivative `v ↦ dot g v`; the gradient is the vector of partials and is unique; constants, `dot a`, `dot y y`, sums and scalars; one-variable derivatives as derivatives on `fvec 1`; the gradient of `φ ∘ f`; Spivak, chapter 2; Mathlib `HasGradientAt` for the shape) |
| `theories/Analysis/PartialIncrement.v` | 247 | original over `Analysis/MeanValue` and `Gradient`, under `ExcludedMiddle` (partials of real-valued maps; `|f (x + h) - f x - Σ c_j h_j| ≤ η Σ |h_j|` when the partials on the box of `h` are within `η` of `c`, by induction on `n` and the mean value theorem along the last coordinate; Spivak, chapter 2, the proof of theorem 2-8) |
| `theories/Analysis/ContinuousPartials.v` | 237 | original over `Analysis/PartialIncrement`, under `ExcludedMiddle` (partials that exist near `x` and are continuous at `x` give the gradient, and for maps into `R`ᵐ the derivative as the Jacobian of the partials; `(Σ |h_j|)² ≤ n |h|²` by Cauchy-Schwarz; a common radius for finitely many coordinates; Spivak, chapter 2, theorem 2-8) |
| `theories/Analysis/SecondDifference.v` | 142 | original over `Analysis/PartialIncrement`, under `ExcludedMiddle` (points `x + s eᵢ + t eⱼ` of a coordinate plane; partials as one-variable derivatives along its lines; the second difference `Δ`, symmetric in `(i, s)` and `(j, t)`; `|Δ - s t c| ≤ η |s| |t|` when the mixed partial stays within `η` of `c`, by the one-variable increment twice; Spivak, *Calculus on Manifolds*, chapter 2, problem 2-24) |
| `theories/Analysis/SecondPartials.v` | 170 | original over `Analysis/SecondDifference` and `ContinuousPartials`, under `ExcludedMiddle` (Schwarz's theorem: second partials that exist near `x`, with rows continuous at `x`, form a symmetric matrix at `x`, from the second difference on a square of side `ρ` with `4 ρ² < m`; Spivak, chapter 2, problem 2-24) |
| `theories/Analysis/LineDerivative.v` | 96 | original over `Analysis/Gradient` and `DirectionalDerivative` (the derivative of `t ↦ f (x + t h)` is `∇f · h`; derivatives of sums over `Fin n`; the derivative of `t ↦ D (x + t h) · h` is section 11's `quad_form` of the gradients of the partials; Spivak, chapter 2) |
| `theories/Analysis/Taylor2.v` | 203 | original over `Analysis/LineDerivative`, `PartialIncrement` and `ContinuousPartials`, under `ExcludedMiddle` (Taylor's theorem to second order: `f (x + h) - f x - D x · h - hᵀ H(x) h / 2` at most `ε |h|²` near `0` when the partials have gradients near `x` with rows continuous at `x`, by the one-variable increment twice along `t ↦ x + t h`; `|hᵀ M h| ≤ e |h|²` when the squared entries of `M` sum to at most `e²`; Apostol, *Mathematical Analysis*, theorem 12.14) |
| `theories/Analysis/SecondOrder.v` | 229 | original over `Analysis/Taylor2`, `SecondPartials` and section 5's `Rolle`, under `ExcludedMiddle` (`IsLocalMin`; the gradient vanishes at a local minimum; the Hessian is positive semidefinite there, section 11's `matrix_psd`; a stationary point with `hᵀ H(x) h ≥ c |h|²` has `f (x + h) ≥ f x + c |h|² / 4` near `x`, so is a strict local minimum; Apostol, chapter 13, theorems 13.1 and 13.10; Mathlib `IsLocalMin.hasFDerivAt_eq_zero` for the first shape) |
| `theories/Probability/NormalDensity.v` | 178 | original (the normal density, total mass from `gaussian_integral`, mean and variance) |
| `theories/Probability/NormalEntropy.v` | 71 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statement only (`normal_entropy_integrand`, `normal_entropy_value`, `normal_entropy`) |
| `theories/Probability/DensityKL.v` | 125 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only |
| `theories/Reals/Ring.v` | 180 | original (axiom-free since 2026-10-17: `Req` by decidable cases) |
| `theories/Algebra/OrbitStabiliser.v` | 123 | original (orbits an equivalence relation, the stabiliser a subgroup, the orbit-stabiliser equivalence and its count by Lagrange; shapes from Mathlib `MulAction.orbitEquivQuotientStabilizer`, `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`) |
| `theories/Algebra/SymmetricGroup.v` | 172 | original (the symmetric group under Funext; transpositions on a type with decidable paths; shapes from Mathlib `Equiv.Perm`, `Equiv.swap`) |
| `theories/Algebra/Transpositions.v` | 110 | original (transpositions generate, by the kernel's `fin_equiv_hfiber`; shape from Mathlib `Equiv.Perm.closure_isSwap`) |
| `theories/Algebra/PairSums.v` | 176 | original (Boolean order on `nat`, `Fin` bounds, sums in the two-element group) |
| `theories/Algebra/Sign.v` | 212 | original (the sign as the parity of inversions, a group homomorphism; shapes from Mathlib `Equiv.Perm.sign`, `sign_mul`, `sign_swap`) |
| `theories/Algebra/NormalClosure.v` | 89 | original (the normal closure as the subgroup generated by an inductive family of conjugates, with its universal property; shapes from Mathlib `Subgroup.normalClosure`, `Subgroup.normalClosure_normal`, `Subgroup.normalClosure_le_normal`) |
| `theories/Algebra/CRingNormal.v` | 126 | original (commutative ring expressions normalised by sorting signed monomials and cancelling opposite neighbours; the shape of Rocq Stdlib `ring`'s Ring_polynom, nothing copied) |
| `theories/Algebra/CRingTactic.v` | 249 | original (the reflective `cring_paths` tactic proving ring identities without a decidable or Prop-valued equality; the method of Rocq Stdlib `ring`, nothing copied) |
| `theories/Algebra/FreeModuleRec.v` | 85 | original (the homomorphism from the free module of rank `n` given by `n` elements, unique; shapes from Mathlib `Basis.constr`, `Basis.constr_basis`, `Basis.ext`) |
| `theories/Algebra/PolyList.v` | 111 | original (operations on coefficient lists with the Horner product, and their coefficients; shapes from Mathlib `Polynomial.coeff_add`, `coeff_neg`, `coeff_smul`) |
| `theories/Algebra/PolyCongruence.v` | 96 | original (`peq` equality of coefficients, a congruence for sums, negatives, scalars, shifts and Horner products in each argument; shape from Mathlib `Polynomial.ext_iff`) |
| `theories/Algebra/Polynomial.v` | 175 | original (polynomials as the set quotient of coefficient lists, a module with the Horner identity; shapes from Mathlib `Polynomial`, `Polynomial.C`, `Polynomial.X`) |
| `theories/Algebra/PolyRing.v` | 157 | original (the commutative ring by induction on lists through the Horner identity; shapes from Mathlib `Polynomial.commRing`, `Polynomial.C_mul'`, `Polynomial.X_mul`) |
| `theories/Algebra/PolyEval.v` | 126 | original (evaluation by Horner's rule along a ring homomorphism, unique; shapes from Mathlib `Polynomial.eval₂`, `Polynomial.eval₂RingHom`, `Polynomial.ringHom_ext`) |
| `theories/Algebra/PolyDegree.v` | 131 | original (degree bounds as vanishing coefficients, and the top coefficient of a product by a monic; shapes from Mathlib `Polynomial.degree_lt_iff_coeff_zero`, `Polynomial.Monic`, `Polynomial.coeff_mul_degree_add_degree`) |
| `theories/Algebra/PolyDivision.v` | 143 | original (division by a monic polynomial, unique; shapes from Mathlib `Polynomial.divByMonic`, `Polynomial.modByMonic`, `Polynomial.div_modByMonic_unique`) |
| `theories/Algebra/FinQuotient.v` | 145 | original (families of classes on `Fin n` by induction on `n`, without choice or Univalence, with `fin_quotient_rec` and `fin_merely_choice`; the shape of Coq-HoTT `Classes.theory.ua_quotient_algebra` `quotient_ind_prop_family_prod` and `Spaces.Finite.Finite` `finite_choice`) |
| `theories/Algebra/Divisibility.v` | 128 | original (divisibility as the principal-ideal predicate `multiples_of` of `IdealGenerated`, no second definition; statement list from Stdlib `Znumtheory`, generalised to a commutative ring) |
| `theories/NumberTheory/IntAbs.v` | 108 | original (`int_abs : Int -> nat` and its laws; statement list from Stdlib `Z.abs_nat`, `Zabs2Nat`) |
| `theories/NumberTheory/IntDivides.v` | 102 | original (integer divisibility is the kernel's `NatDivides` on absolute values, decidable by computation; statement list from Stdlib `Zdivide_dec`, `Zdivide_antisym`, `Zdivide_bounds`) |
| `theories/NumberTheory/IntGcd.v` | 108 | original (the gcd as the kernel's `nat_gcd` of absolute values; statement list from Stdlib `Zis_gcd`, `Z.gcd_*`) |
| `theories/NumberTheory/IntBezout.v` | 127 | original (Bézout from the kernel's `nat_bezout`, computing; Gauss's lemma; statement list from Stdlib `Zis_gcd_bezout`, `rel_prime_bezout`, `Gauss`, `rel_prime_mult`) |
| `theories/Combinatorics/PermutationCons.v` | 59 | original (a member's other elements and the permutation onto them, computing; statement from Stdlib `Permutation_cons_app` with `in_split`) |
| `theories/NumberTheory/PrimeDivides.v` | 89 | original (Euclid's lemma for list products; statement list from Stdlib `prime_mult`, `prime_rel_prime`, `rel_prime_prime`, `prime_div_prime`) |
| `theories/NumberTheory/InfinitePrimes.v` | 47 | original (`prime_gt` a prime above every natural by a prime divisor of `n! + 1`, computing; `primes_unbounded`; Euclid, Elements IX.20) |
| `theories/NumberTheory/PrimeFactorization.v` | 81 | original (the kernel's existence of factorisations over `list_prod`, uniqueness up to `Permutation`, axiom-free) |
| `theories/NumberTheory/IntMod.v` | 165 | original (`zmod n` the quotient ring by `multiples_of n`, its operations named for inference; paths decided by a Boolean test descended by `Quotient_rec2`, without Univalence; shapes from Mathlib `ZMod.intCast_eq_intCast_iff_dvd_sub`) |
| `theories/NumberTheory/IntModUnits.v` | 73 | original (units of `zmod n` are the classes coprime to `n`; shape from Mathlib `ZMod.isUnit_iff_coprime`) |
| `theories/NumberTheory/IntModField.v` | 101 | original (inverses by Bézout, well defined on classes; a decidable field for a prime modulus, a field under Funext for the apartness `x <> y`; inverses compute) |
| `theories/Algebra/FiniteAbelianPower.v` | 76 | original (in a finite abelian group `x ^ |G| = e`, by comparing the product of an enumeration with the product of its translates; statement from Mathlib `pow_card_eq_one`) |
| `theories/NumberTheory/IntResidue.v` | 110 | original (least residues, computing; statement list from Stdlib `Z.mod_pos_bound`, `Z.mod_unique`) |
| `theories/NumberTheory/IntModFinite.v` | 107 | original (`zmod n` equivalent to `Fin n` by residues, its cardinality by computation, its units finite; statement list from Mathlib `ZMod.card`) |
| `theories/NumberTheory/Totient.v` | 102 | original (the totient by counting, computing, and the count of units; statement list from Mathlib `Nat.totient`, `ZMod.card_units_eq_totient`, `Nat.totient_prime`) |
| `theories/NumberTheory/Euler.v` | 116 | original (the group of units of `zmod n`; Euler's and Fermat's theorems; statement list from Mathlib `ZMod.pow_totient`, `ZMod.pow_card_sub_one_eq_one`) |
| `theories/Combinatorics/ListNoDup.v` | 72 | original (lists without repetition; statement list from Stdlib `NoDup`, `Permutation_NoDup`) |
| `theories/Algebra/InversePairs.v` | 92 | original (a list without repetition closed under a fixed-point-free involutive inverse has product one; Gauss, Disquisitiones art. 77) |
| `theories/NumberTheory/WilsonResidues.v` | 124 | original (the classes of `m, ..., 1` as a list without repetition of the nonzero classes, with product the class of `m!`; the product computes) |
| `theories/NumberTheory/Wilson.v` | 172 | original (Wilson's theorem through the inverse pairs, the square roots of one by Euclid's lemma; statement from Mathlib `ZMod.wilsons_lemma`) |
| `theories/NumberTheory/IntCRT.v` | 94 | original, section 9's `ChineseRemainder` specialised (the solution the Bézout combination, unique, computing; statement list from Stdlib `ZArith.Znumtheory`, Mathlib `Int.chineseRemainder`) |
| `theories/NumberTheory/IntModCRT.v` | 105 | original (the ring equivalence of `zmod (m n)` with the product by least residues; no Univalence; the inverse computes; statement from Mathlib `ZMod.chineseRemainder`) |
| `theories/LinearAlgebra/VectorSpace.v` | 170 | original over section 9's `FreeModuleRec` (span, linear independence, the standard basis, the columns of a matrix; statement list from Mathlib `Submodule.span`, `LinearIndependent`, `Pi.basisFun`, `Matrix.mulVec`) |
| `theories/LinearAlgebra/LinearMap.v` | 153 | original over section 9's `MatrixRing` (matrices equivalent to module maps, the inverse matrix, invertible iff the action is an equivalence; statement list from Mathlib `LinearMap.toMatrix'`, `Matrix.toLin'_mul`, `LinearMap.ker_eq_bot`) |
| `theories/LinearAlgebra/ClearColumn.v` | 127 | original over section 11's `LinearMap` (clearing a column by one matrix, invertible when the pivot row's own multiple is zero; the clearing step of UniMath `gauss_clear_column`) |
| `theories/LinearAlgebra/Solutions.v` | 91 | original over section 11's `LinearMap` and `RowSwitch` (solutions as a translate of the kernel, unique when the matrix is invertible, unchanged by an invertible left factor; statement shapes from Mathlib `Matrix.mulVec`, `LinearMap.ker`) |
| `theories/LinearAlgebra/LinearSystem.v` | 223 | original over section 11's `Echelon` and `Elimination` (solvability decided from the pivoted form by induction on columns peeling the last, computing, checked over the two-element field) |
| `theories/LinearAlgebra/PermSum.v` | 177 | original over section 9's `Sign` and section 4's `FiniteSum`; statement shapes from Mathlib `Finset.prod_equiv`, `Finset.sum_eq_single`, `Equiv.Perm.sign_mul` |
| `theories/LinearAlgebra/Determinant.v` | 222 | original, the Leibniz formula as an `fsum` over the kernel's `finite_aut`; statement shapes from Mathlib `Matrix.det_apply`, `det_one`, `det_transpose`, `det_updateRow_add`, `det_zero_of_row_eq`, `det_permute` |
| `theories/Combinatorics/FinInjective.v` | 147 | original over the kernel's `fin_transpose_last_with` and `unfunctor_sum_l`; statement shape from Mathlib `Finite.injective_iff_bijective`; a map moving no index down is the identity, added 2026-10-18 for triangular determinants |
| `theories/LinearAlgebra/FunSum.v` | 195 | original over section 4's `FiniteSum`; statement shapes from Mathlib `Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Finset.sum_comm`, `Finset.prod_univ_sum` |
| `theories/LinearAlgebra/DetMult.v` | 121 | original; statement shapes from Mathlib `Matrix.det_permute`, `Matrix.det_mul`; over any commutative ring |
| `theories/LinearAlgebra/DetInvertible.v` | 166 | original over section 11's `Determinant`, `DetMult` and `Invertible`; statement shapes from Mathlib `Matrix.det_of_upperTriangular`, `Matrix.det_of_lowerTriangular`, `Matrix.isUnit_iff_isUnit_det`, `Matrix.det_nonsing_inv`; the decision computes |
| `theories/LinearAlgebra/DotProduct.v` | 134 | original over section 9's `FreeModule`, `MatrixRing` and `MatrixTranspose`; statement shapes from Mathlib `Matrix.dotProduct`, `Matrix.dotProduct_mulVec`; over any commutative ring |
| `theories/LinearAlgebra/EuclideanNorm.v` | 173 | original over section 11's `DotProduct`; statement shapes from Mathlib `real_inner_mul_inner_self_le`, `real_inner_le_norm`, `norm_add_le`; over any ordered field, the square root a section hypothesis |
| `theories/LinearAlgebra/GramSchmidt.v` | 140 | original over section 11's `DotProduct` and `EuclideanNorm`; statement shapes from Mathlib `InnerProductSpace.gramSchmidt`, `gramSchmidt_orthogonal`; the definitions compute, checked over the two-element field |
| `theories/LinearAlgebra/OrthogonalProjection.v` | 165 | original over section 11's `VectorSpace` and `GramSchmidt`; statement shapes from Mathlib `orthogonalProjection`, `eq_orthogonalProjection_of_mem_of_inner_eq_zero`, `span_gramSchmidt` |
| `theories/LinearAlgebra/LeastSquares.v` | 201 | original over section 11's `OrthogonalProjection` and `LinearSystem`; textbook statements, shapes from Mathlib `orthogonalProjection_minimal`, `norm_sub_sq_eq_norm_sq_add_norm_sq`; the solution computes, checked over the two-element field |
| `theories/LinearAlgebra/Symmetric.v` | 109 | original over section 9's `MatrixTranspose` and section 11's `LinearMap` (symmetric matrices, the Gram matrix, the inverse of a symmetric matrix; shapes from Mathlib `Matrix.IsSymm`, `Matrix.isSymm_transpose_mul_self`); `gram` and `matrix_inverse_symmetric` moved here from `Statistics/LinearRegression` the same day |
| `theories/LinearAlgebra/Semidefinite.v` | 212 | original over section 11's `Symmetric` and `DotProduct` (positive semidefinite matrices, the Gram matrix and `Bᵀ W B`, the covariance matrix `Dᵀ diag(w) D` of weighted points; textbook statements, shapes from Mathlib `Matrix.PosSemidef`, `Matrix.posSemidef_conjTranspose_mul_self`); the covariance computes, checked over the two-element field |
| `theories/Hierarchy/Subsets.v` | 130 | original over `HPropLattice` and `CompleteLattice` (subsets `X -> HProp` with the pointwise meet, join, top, bottom and type-indexed suprema, inclusion, the complement under Funext (moved from `Topology/Compact` on 2026-10-18), preimages, extensionality under Univalence; statement list from UniMath `Topology.Prelim`) |
| `theories/Topology/Base.v` | 154 | original over `Topology/Space` (bases, the generated topology, its leastness, continuity into it; Munkres, *Topology*, section 13; UniMath `TopologyGenerated` read for the shapes) |
| `theories/Topology/OrderTopology.v` | 203 | original over `Topology/Base` (the order topology generated by the boxes of finitely many ray bounds, over any mere relation; rays and intervals open, continuity into it; Munkres, *Topology*, section 14) |
| `theories/Topology/Metric.v` | 186 | original over `Topology/Base` and `FilterLimit` (the property class `IsMetric` over an explicit distance into `R`; the metric topology generated by the balls, open sets and neighbourhoods by centred balls, a neighbourhood of each of its points open without resizing, metric spaces Hausdorff; Munkres, *Topology*, section 20; Mathlib `Topology.MetricSpace.Pseudo.Defs` for the shapes) |
| `theories/Topology/MetricLimit.v` | 107 | original over `Topology/Metric` (limits along filters and continuity at a point by epsilons, continuity from continuity at every point; Munkres, sections 18 and 21; Mathlib `Metric.tendsto_nhds`, `Metric.continuousAt_iff`, `continuous_iff_continuousAt` for the shapes) |
| `theories/Topology/RealMetric.v` | 104 | original over `Topology/MetricLimit` and section 5's `Sequences` and `Continuity` (`Rdist` a metric; `Un_cv`, `continuity_pt` and continuity everywhere agree with the topological notions; Munkres, section 21) |
| `theories/Topology/Compact.v` | 206 | original over `Topology/Space` (`IsCompact` by finite subcovers given as lists of indices of type-indexed open covers; the empty subset, points, binary joins, continuous images, closed subsets as open complements, closed parts of compact subsets under `ExcludedMiddle`; Munkres, *Topology*, section 26; Mathlib `Topology.Compactness.Compact` for the shapes) |
| `theories/Topology/MetricCompact.v` | 136 | original over `Topology/Metric` and `Compact` (compact subsets of a metric space lie in a ball around any point and are closed, by covers indexed by small types; Munkres, sections 26 and 27; Mathlib `IsCompact.isBounded`, `IsCompact.isClosed` for the shapes) |
| `theories/Topology/CompactInterval.v` | 122 | original over `Topology/Compact`, `MetricCompact`, `RealMetric` and `Analysis/IntervalCover` (Heine-Borel for `[a, b]` under `ExcludedMiddle` by the supremum argument; closed intervals closed; continuous functions bounded on `[a, b]` again, from compactness; Munkres, section 27; Mathlib `isCompact_Icc` for the shape) |
| `theories/Topology/CompleteMetric.v` | 131 | original over `Topology/Metric`, `MetricLimit` and `RealMetric` (the carrier of a metric a set; `IsCauchy`, convergent sequences Cauchy, limits unique; `IsComplete`; `R` complete from section 5's `R_complete`, whose `Cauchy_crit` is `IsCauchy Rdist` by definition; Munkres, *Topology*, section 43; Mathlib `Metric.cauchySeq_iff`, `CompleteSpace` for the shapes) |
| `theories/Topology/Contraction.v` | 224 | original over `Topology/CompleteMetric` (`IsContraction`; the iterates Cauchy by the tail bound `(1 - k) d(xₘ, xₚ₊ₘ) ≤ kᵐ (1 - kᵖ) d(x, f x)`; fixed points unique; the Banach fixed-point theorem for a merely inhabited complete space, the iterates from any point tending to the fixed point; `x / 2 + 1` on `R` fixes `2`; Munkres, section 43 and exercise 7 of section 45; Mathlib `Topology.MetricSpace.Contracting` for the shapes) |
| `theories/Topology/TopAdjunction.v` | 130 | original over `Topology/CategoryTop` and Categories/Adjunction (the discrete and indiscrete functors from sets; discrete ⊣ forgetful, and forgetful ⊣ indiscrete under Univalence, units and counits identities; Munkres, *Topology*, section 13; Mac Lane, *Categories for the Working Mathematician*, section IV.1) |
| `theories/Topology/TopUnivalent.v` | 112 | original over `Topology/CategoryTop` and Categories/Univalent (under Univalence a homeomorphism gives a path of spaces on sets along which transport is the homeomorphism, so isomorphisms out of a space are a retract of based paths and `top_precategory` is univalent; paths are homeomorphisms; the structure identity principle of the HoTT Book, section 9.8) |
| `theories/Topology/Interior.v` | 206 | original over `Topology/Space` and `FilterLimit`, with Coq-HoTT's `PropResizing` as a hypothesis (subsets resized into a lower universe, so the opens inside a subset form a family in its own universe; the interior open and greatest, a neighbourhood of each of its points open, continuity from continuity at every point, the metric cases recovered; UniMath `Topology.Topology` `neighborhood_isOpen` at commit `5ed6c6b7` and Munkres, *Topology*, sections 13, 17 and 18, for the statements) |
| `theories/Topology/Hausdorff.v` | 205 | original over `Topology/Interior`, `Compact` and `ContinuousMap`, with Coq-HoTT's `PropResizing` as a hypothesis (opens with a property indexed by resized subsets; compact subsets and points of a Hausdorff space closed, `MetricCompact` `compact_closed` recovered; under `ExcludedMiddle` a continuous bijection from a compact space onto a Hausdorff space a homeomorphism; Munkres, *Topology*, sections 17 and 26, for the statements) |
| `theories/Topology/InnerProduct.v` | 142 | original over section 9's `Algebra/Module` (the property class `IsInnerProduct` over an explicit real inner product, a refinement of `IsLeftModule`; linearity on the right, Cauchy-Schwarz in squared form, the reals by multiplication; Kreyszig, *Introductory Functional Analysis with Applications*, sections 3.1 and 3.2, for the statements; FormalML `CertRL/LM/hilbert` not used, being LGPL-3) |
| `theories/Topology/InnerNorm.v` | 179 | original over `Topology/InnerProduct`, `Metric` and section 5's `sqrt` (the norm, its homogeneity, `|ip u v| ≤ ‖u‖ ‖v‖`, the triangle inequality and finite sums, the induced metric `IsMetric`, `Rdist` on the reals; Kreyszig, section 3.1, for the statements) |
| `theories/Topology/Parallelogram.v` | 134 | original over `Topology/InnerProduct` and section 9's `Algebra/Module` (`IsConvex` and the property class `IsSubspace` over a module, midpoints, subspaces convex and closed under differences; the parallelogram law and its midpoint form; the tactic `inner_expand`; Kreyszig, *Introductory Functional Analysis with Applications*, sections 3.1 and 3.3, for the statements) |
| `theories/Topology/NearestPoint.v` | 156 | original over `Topology/InnerNorm` and `Parallelogram` (`IsNearest`; nearest points of a convex subset unique, by the midpoint identity, and characterised by `ip (x - y) (z - y) ≤ 0`; Kreyszig, section 3.3, theorem 3.3-1 and lemma 3.3-2; Mathlib `norm_eq_iInf_iff_real_inner_le_zero` for the shape) |
| `theories/Topology/NearestExists.v` | 253 | original over `Topology/Hilbert`, `NearestPoint` and `Compact` (closed subsets of a metric space contain their limits under `ExcludedMiddle`, and conversely under `HasTrChoice 0 nat`; propositions resized to the lowest universe under `ExcludedMiddle`; points of a convex subset near the infimum of the distances near each other; the nearest point of a closed convex inhabited subset of a Hilbert space under `ExcludedMiddle` and the kernel's `HasTrChoice 0 nat`, the limit of a minimising sequence; Kreyszig, section 3.3, theorem 3.3-1; FormalML `ProbTheory/OrthoProject` `ortho_projection_hilbert` read for the shape at commit `8ee433dc802fca35f6bceb6dacb69d3c1315e886`, its proof being in the LGPL-3 `CertRL/LM/hilbert`, not used) |
| `theories/Topology/OrthoProjection.v` | 220 | original over `Topology/NearestPoint` (the orthogonal complement, a subspace; nearest points of a subspace as orthogonal residues; orthogonal decompositions unique; the projection onto a closed subspace of a Hilbert space, its uniqueness, the decomposition, idempotence, linearity, Pythagoras and `‖P x‖ ≤ ‖x‖`; Kreyszig, sections 3.3 and 3.4, theorem 3.3-4; Mathlib `orthogonalProjection` for the shapes) |
| `theories/Topology/LinearFunctional.v` | 206 | original over `Topology/InnerNorm`, `MetricLimit` and `Parallelogram` (`IsLinearFunctional` over a module, its kernel a subspace; `IsBounded`; bounded functionals continuous and continuous ones bounded; the kernel of a bounded functional closed; `ip z` bounded; `inner_ext`; Kreyszig, *Introductory Functional Analysis with Applications*, sections 2.7 and 2.8, for the statements) |
| `theories/Topology/Riesz.v` | 124 | original over `Topology/OrthoProjection` and `LinearFunctional` (representing vectors unique; the Riesz representation theorem under `ExcludedMiddle` and `HasTrChoice 0 nat`, by projecting onto the kernel; the representing vector attains the bound; Kreyszig, section 3.8, theorem 3.8-1; FormalML `CertRL/LM/continuous_linear_map` LGPL-3, not used) |
| `theories/Topology/BilinearForm.v` | 117 | original over `Topology/LinearFunctional` (`IsBilinear` over a module, `IsBoundedForm`, `IsCoercive`; the inner product bounded and coercive; solutions of `a u = f` unique for a coercive form; Evans, *Partial Differential Equations*, section 6.2.1, for the definitions) |
| `theories/Topology/LaxMilgram.v` | 183 | original over `Topology/Riesz`, `BilinearForm` and `Contraction` (the operator `form_op` of a bounded form by Riesz, respecting differences and bounded by `m`; the Lax-Milgram theorem under `ExcludedMiddle` and `HasTrChoice 0 nat`, as the fixed point of the contraction `u - ρ (A u - z)`; Evans, section 6.2.1, theorem 1; Brezis, corollary 5.8, for the proof; FormalML `CertRL/LM/lax_milgram` LGPL-3, not used) |
| `theories/Topology/SupMetric.v` | 110 | original over `Analysis/FiniteMax` and `Topology/CompleteMetric` (the sup distance on `X -> R` for finite `X`; a metric under `Funext`, complete through coordinate limits; FormalML CertRL/mdp's `Rmax_norm` and `Rfct_CompleteSpace` build the same space, none of their proofs used) |
| `theories/Measure/SigmaAlgebra.v` | 173 | original over `Hierarchy/Subsets` (the operation class `Measurable` and the property class `IsSigmaAlgebra`, the empty subset, complements given as any subset with the complement's members so that the class needs no Funext, and unions of sequences; the record `MeasurableSpace`; the whole space, complements, binary unions as unions of `seq_two`; countable and binary intersections and differences under `ExcludedMiddle`; the discrete σ-algebra; Folland, *Real Analysis*, section 1.2) |
| `theories/Measure/SigmaGenerated.v` | 84 | original over `Measure/SigmaAlgebra` (the generated σ-algebra as membership in every σ-algebra of the universe below that contains the family, so one universe up and without resizing; a σ-algebra under Funext, containing the family, least, monotone; Folland, section 1.2) |
| `theories/Measure/MeasurableMap.v` | 94 | original over `Measure/SigmaGenerated` (`IsMeasurableMap` by preimages; identities, composites, maps out of a discrete σ-algebra; the image σ-algebra; a map into a generated σ-algebra measurable when the generators' preimages are; Folland, section 2.1, proposition 2.1) |
| `theories/Measure/Borel.v` | 99 | original over `Measure/MeasurableMap` and section 12's `Topology/Space`, `Compact`, `CompactInterval` (the Borel σ-algebra generated by the opens; opens Borel, closed subsets Borel under `ExcludedMiddle`; continuous maps Borel measurable; closed intervals and closed rays of `R` Borel, the Borel σ-algebra `measurable_R` of `R`; Folland, sections 1.2 and 2.1, corollary 2.2) |
| `theories/Measure/FiniteMeasure.v` | 135 | original over `Measure/SigmaAlgebra` and section 5's `Sequences`, `LimitAlgebra` (the property class `IsFiniteMeasure` over an explicit real-valued `mu`: non-negative, zero on the empty subset, countably additive on disjoint sequences as `Un_cv` of partial sums; extensional and finitely additive under Univalence; the zero measure, sums and non-negative scalings; Folland, *Real Analysis*, section 1.3) |
| `theories/Measure/MeasureMonotone.v` | 106 | original over `Measure/FiniteMeasure` (under Univalence and `ExcludedMiddle`: splitting along a measurable subset, differences, monotonicity, `mu (U ⊔ V) + mu (U ⊓ V) = mu U + mu V`, subadditivity; Folland, theorem 1.8) |
| `theories/Measure/MeasureContinuity.v` | 147 | original over `Measure/MeasureMonotone` (continuity from below by the disjoint differences of consecutive terms, and from above by differences from the first term, under Univalence and `ExcludedMiddle`; Folland, theorem 1.8 (c) and (d)) |
| `theories/Measure/Pushforward.v` | 67 | original over `Measure/MeasurableMap` and `FiniteMeasure` (the image of a finite measure under a measurable map, a finite measure with the same total mass; identities and composites by `idpath`; Folland, section 2.1) |
| `theories/Measure/IntervalLength.v` | 167 | original over section 2's axiomatic reals and the kernel's lists (open intervals, total lengths of lists of intervals, splitting a list at a member; a finite cover of `[a, b]` by open intervals has total length at least `b - a`, by induction on the list; Royden, *Real Analysis*, chapter 2, proposition 1, for the argument) |
| `theories/Measure/OuterMeasure.v` | 196 | original over `Measure/IntervalLength` and `Reals/Completeness` (interval covers and outer bounds; the Lebesgue outer measure as the relation `is_outer_measure`, unique, non-negative, monotone, existing under `ExcludedMiddle` for a subset with an outer bound; points of outer measure `0`; Folland, *Real Analysis*, section 1.5) |
| `theories/Measure/LebesgueInterval.v` | 145 | original over `Measure/OuterMeasure` and section 12's `CompactInterval` (open intervals open in the metric topology; initial segments of a cover as the kernel's `list_restrict`; the outer measure of `[a, b]` is `b - a` under `ExcludedMiddle`, by Heine-Borel; Folland, section 1.5, and Royden, chapter 2) |
| `theories/Measure/ExtendedReal.v` | 205 | original over the kernel's sum type (`ennreal` as the non-negative reals plus `Unit`; the order a partial order, `0` least and `∞` greatest; addition and multiplication with `0 · ∞ = 0` as operation-class instances, commutative, associative, unital, distributive and monotone; the tactic `ennreal_solve`; Folland, *Real Analysis*, chapter 0 and section 2.1, for the statements; Mathlib `ENNReal` for the encoding) |
| `theories/Measure/ExtendedSup.v` | 184 | original over `Measure/ExtendedReal` and `OuterMeasure` (`is_sup`, unique; suprema of sequences under `ExcludedMiddle` from `Reals/Completeness`, `sup_seq` monotone; `lebesgue_outer` as a `[0, ∞]`-valued function agreeing with `is_outer_measure`, `∞` exactly without an outer bound, monotone, `0` at a point; Folland, chapter 0 and section 1.5) |
| `theories/Measure/ExtendedSeries.v` | 234 | original over `Measure/ExtendedSup` and section 1's `RangeSum` (`[0, ∞]` a commutative monoid under `+`; partial sums by `sum_range`; `esum` as the supremum of partial sums under `ExcludedMiddle`, additive and monotone, eventually-zero sequences; the supremum of a sum of increasing sequences; `of_real`, and a convergent non-negative real series summing to `of_real` of its limit; Folland, chapter 0) |
| `theories/Measure/Measure.v` | 153 | original over `Measure/ExtendedSeries` and `FiniteMeasure` (the property class `IsMeasure` over an explicit `[0, ∞]`-valued `mu`, countable additivity stated as a supremum; finite additivity under Univalence, monotonicity and subadditivity under `ExcludedMiddle`; the zero measure; finite measures as measures through `of_real`; a measure restricted to a smaller σ-algebra; Folland, section 1.3; FormalML `ProbTheory/Measures` `is_measure` read for the shape, nothing copied) |
| `theories/Measure/MeasureLimits.v` | 111 | original over `Measure/Measure` and `MeasureContinuity` (continuity from below by the disjoint differences; finite unions `union_upto`; countable subadditivity; Folland, theorem 1.8) |
| `theories/Measure/Caratheodory.v` | 161 | original over `Measure/ExtendedSeries` (the property class `IsOuterMeasure` over an explicit `[0, ∞]`-valued `nu` on all subsets, countable subadditivity stated by bounds of partial sums; finite subadditivity; Carathéodory measurability `caratheodory` as a `Measurable` instance, its `≥` criterion, null subsets, complements, binary unions and meets, under Univalence and `ExcludedMiddle`; Folland, section 1.4; FormalML `ProbTheory/Measures` `is_outer_measure_alt`, `μ_measurable` read for the shape, nothing copied) |
| `theories/Measure/CaratheodoryMeasure.v` | 173 | original over `Measure/Caratheodory`, `MeasureLimits` and `MeasureContinuity` (partial sums over the finite unions of a disjoint sequence; countable unions measurable; the Carathéodory subsets a σ-algebra and the outer measure a measure on them, complete; Folland, theorem 1.11) |
| `theories/Measure/LebesgueOuter.v` | 181 | original over `Measure/Caratheodory`, `ExtendedSeries`, `ExtendedSup` and `Hierarchy/DiagonalSum` (tolerances `eps / 2^(k+1)`; `lebesgue_outer` bounded through outer bounds; countable subadditivity under `ExcludedMiddle` and `HasTrChoice 0 nat`, covers of the terms listed along `diag_pair`; `lebesgue_outer` an `IsOuterMeasure`; Folland, section 1.5, and Royden, chapter 2) |
| `theories/Measure/LebesgueHalfLine.v` | 206 | original over `Measure/LebesgueOuter` and section 2's `MinMax` (`of_real` monotone; the outer measure of an open interval at most its length; covers cut at a point, the two pieces summing to the length; the half-lines `t < x` and `x ≤ t` Carathéodory measurable for `lebesgue_outer`; Folland, section 1.5, and Royden, chapter 2) |
| `theories/Measure/RealGrid.v` | 143 | original over `Hierarchy/DiagonalSum`, `Reals/Archimedean` and `Topology/RealMetric` (a floor in `nat` by search over the decidable order; grid intervals with endpoints `(k - N ± 1) / (n + 1)` listed along `diag_pair`; every open subset of `R` the union of the grid intervals inside it; Folland, section 1.5, and Royden, chapter 1) |
| `theories/Measure/LebesgueBorel.v` | 150 | original over `Measure/LebesgueHalfLine`, `RealGrid`, `CaratheodoryMeasure` and `Borel` (open rays unions of closed rays; open intervals, opens and so Borel subsets Carathéodory measurable for `lebesgue_outer`; `lebesgue` a measure on `measurable_R`; the measure of `[a, b]` and of `(a, b)` is `b - a`; Folland, section 1.5) |
| `theories/Measure/RealDense.v` | 72 | original over `Measure/RealGrid` (grid points `(k - N) / (n + 1)` listed along `diag_pair`; a grid point between any two reals and above any real; Folland, section 2.1) |
| `theories/Measure/MeasurableReal.v` | 255 | original over `Measure/Borel`, `MeasurableMap`, `RealGrid`, `RealDense` and section 5's `Continuity` (the ray criterion for Borel measurability of `f : X -> R`; constants, continuous images, maxima, sums through grid points, products through squares, pointwise limits; Folland, section 2.1; FormalML not read) |
| `theories/Measure/MeasurableExtended.v` | 107 | original over `Measure/SigmaGenerated`, `MeasurableMap` and `ExtendedSup` (the σ-algebra on `[0, ∞]` generated by the rays `a ≤ t`; the ray criterion; `of_real` of a measurable function; suprema of sequences; Folland, section 2.1) |
| `theories/Measure/SimpleFunction.v` | 239 | original over `Measure/MeasurableExtended`, `MeasurableReal` and `RealDense` (steps at the grid levels; `IsSimple`; the increasing approximants, the largest step at a grid level below the function, simple and below it; Folland, section 2.1, Theorem 2.10, over grid levels instead of dyadic ones) |
| `theories/Measure/SimpleApproximation.v` | 86 | original over `Measure/SimpleFunction`, `RealDense` and `ExtendedSeries` (the supremum of the approximants is the function; sums of `[0, ∞]`-valued measurable functions; Folland, section 2.1, Theorem 2.10 and Proposition 2.6) |
| `theories/Measure/ExtendedSupSet.v` | 124 | original over `Measure/ExtendedSup` and `Reals/Completeness` (suprema of predicates on `[0, ∞]` under excluded middle, by the proof of `sup_exists`; infima as suprema of lower bounds; lower limits of sequences; Folland, section 0.5) |
| `theories/Measure/ExtendedScaling.v` | 121 | original over `Measure/ExtendedSup` (multiplication by a finite constant commutes with suprema of sequences; a value below `s` when all its products with `m / (m + 1)` are; Folland, section 0.5) |
| `theories/Measure/SimpleIntegral.v` | 246 | original over `Measure/Measure` and `ExtendedSeries` (indicators; lists of coefficients and subsets, their values and integrals; splitting along a subset; the integral monotone in the value, by induction on both lists with constants added to both sides; Folland, section 2.2, Proposition 2.13, without passing to atoms) |
| `theories/Measure/SimpleRep.v` | 242 | original over `Measure/SimpleIntegral`, `SimpleApproximation` and `RealDense` (values of measurable lists measurable; the set where one measurable `[0, ∞]`-valued function lies below another measurable, through grid points; scaling, restriction, concatenation; Folland, sections 2.1 and 2.2) |
| `theories/Measure/SimpleStandard.v` | 142 | original over `Measure/SimpleRep` and `SimpleFunction` (every simple function the value of a measurable list, over the subsets where it first takes each listed value; Folland, section 2.1) |
| `theories/Measure/Integral.v` | 204 | original over `Measure/SimpleRep`, `ExtendedSupSet`, `ExtendedScaling` and `MeasureLimits` (`lintegral` as the supremum over lists below the function; monotone; the integral of a list; the monotone convergence theorem by the sets where `m / (m + 1)` times a list lies below the sequence; Folland, section 2.2, Theorem 2.14; FormalML not read) |
| `theories/Measure/IntegralAdditive.v` | 157 | original over `Measure/Integral`, `SimpleStandard` and `SimpleApproximation` (additivity on simple functions by concatenation, in general by monotone convergence; infima of measurable functions measurable; Fatou's lemma; Folland, section 2.2, Proposition 2.15 and Lemma 2.18) |
| `theories/Measure/IntegralScaling.v` | 156 | original over `Measure/IntegralAdditive` and `SimpleRep` (`of_real (c y) = c of_real y`; the integral of `c f` by scaled representations and monotone convergence; `to_real` with `0` at `∞`, additive, homogeneous and monotone on finite elements; Folland, section 2.2, Proposition 2.14) |
| `theories/Measure/Integrable.v` | 194 | original over `Measure/IntegralScaling` (the absolute value the sum of the parts; `IsIntegrable` as measurable with the integral of the absolute value finite; both parts finite; dominated functions, sums, multiples, negatives and absolute values integrable; `integral` the difference of the parts' integrals; Folland, section 2.3) |
| `theories/Measure/IntegralLinear.v` | 177 | original over `Measure/Integrable` (the parts of a sum; the integral additive, homogeneous and monotone; the absolute value of the integral at most the integral of the absolute value; Folland, section 2.3, Propositions 2.21 and 2.22) |
| `theories/Measure/ExtendedLimits.v` | 165 | original over `Measure/ExtendedScaling` and section 5's `Sequences` (a value below a supremum below a term, under excluded middle; the lower limit of `of_real (a n)` at least `of_real L` when `a` tends to `L`, by the fractions `m / (m + 1)`; the converse eventual bound for non-negative `a`); since 2026-10-19 an increasing non-negative sequence converges to `l` exactly when `of_real l` is the supremum of its terms |
| `theories/Measure/DominatedConvergence.v` | 191 | original over `Measure/IntegralLinear`, `ExtendedLimits` and Fatou's lemma in `IntegralAdditive` (the integral of a non-negative integrable function read back in `[0, ∞]`; the limit of a dominated sequence dominated and integrable; the dominated convergence theorem by Fatou's lemma for `2 g` less the distance to the limit; Folland, section 2.3, Theorem 2.24) |
| `theories/Measure/IndicatorReal.v` | 132 | original over `Measure/Integrable` and `SimpleIntegral` (the real indicator `rind` by excluded middle, `of_real` of it the `[0, ∞]`-valued indicator; measurable by the ray criterion; its integral the measure; products with functions bounded on the subset integrable; Folland, sections 2.1 and 2.2) |
| `theories/Measure/LebesgueIntervals.v` | 111 | original over `Measure/LebesgueBorel` and `IndicatorReal` (half-open intervals `ico a c` Borel, of measure `c - a` between the open and closed intervals; their indicators add over adjacent intervals; points Borel; Folland, section 1.5) |
| `theories/Measure/LebesgueRiemann.v` | 230 | original over `Measure/LebesgueIntervals` and section 5's `DarbouxSums`, `Integral`, `ExtremeValue` (pieces of a continuous function integrable; lower Darboux sums below and upper sums above the Lebesgue integral on `[a, b)`, by induction on the sums; `RiemannInt` equal to it; the same on `[a, b]`; Folland, section 2.4, Theorem 2.28 a); since 2026-10-19 for `f` Borel measurable and bounded on bounded intervals, as a Riemann integrable function is, the continuous case moved to `LebesgueContinuous` |
| `theories/Measure/LebesgueContinuous.v` | 66 | original over `Measure/LebesgueRiemann` and section 5's `ExtremeValue`, `IntegralContinuous` (a continuous function Borel measurable and bounded on bounded intervals, so `RiemannInt f a b` its Lebesgue integral on `[a, b)`; split from `LebesgueRiemann` on 2026-10-19; Folland, section 2.4, Theorem 2.28 a) |
| `theories/Measure/ChangeOfVariables.v` | 163 | original over `Measure/IntegralAdditive`, `Integrable` and `Pushforward` (`epushforward`, the image of a `[0, ∞]`-valued measure, a measure; representations pulled back along `f`; `∫ g d(f_* mu) = ∫ g ∘ f dmu` by the simple approximants and monotone convergence; integrability and the integral transferred; under `ExcludedMiddle`; Folland, sections 2.1 and 10.1) |
| `theories/Measure/ExtendedToReal.v` | 111 | original over `Measure/ExtendedLimits`, `IndicatorReal` and `IntegralScaling` (products of readings; the value of a representation the reading of a real sum; a measure with finite values on the measurable subsets read through `to_real` a finite measure; Folland, sections 1.3 and 2.1) |
| `theories/Measure/WithDensity.v` | 235 | original over `Measure/ExtendedToReal`, `IntegralAdditive` and `IntegralScaling` (`with_density mu d`, `U ↦ ∫ d 1_U dmu`, a measure by monotone convergence; `∫ g d(d mu) = ∫ d g dmu` for `g` into `[0, ∞]` and for integrable real `g`; under `ExcludedMiddle`; Folland, section 2.2, Exercise 2.14) |
| `theories/Optimization/ConvexSet.v` | 142 | original over section 2's axiomatic reals and `Reals/Sum` (convex subsets of `R`; the line, closed intervals and intersections; zero-sum weights and rescaling; finite convex combinations stay inside; Boyd and Vandenberghe, *Convex Optimization*, section 2.1) |
| `theories/Optimization/ConvexFunction.v` | 89 | original over `Optimization/ConvexSet` (`IsConvexOn`; smaller subsets, sums, non-negative multiples; affine maps, the square and the absolute value convex; Boyd and Vandenberghe, sections 3.1 and 3.2) |
| `theories/Optimization/Jensen.v` | 77 | original over `Optimization/ConvexFunction` (Jensen's inequality for finite convex combinations, by induction splitting off the last weight; the square and absolute-value corollaries; Boyd and Vandenberghe, section 3.1.8) |
| `theories/Optimization/ConvexTangent.v` | 147 | original over `Optimization/ConvexFunction` and section 5's `Derivatives`, `ChainRule` (`IsSupportedOn`: supporting lines give convexity; a convex function lies above its tangent where derivable, by a one-sided bound on the limit of the difference quotients along the chord; stationary points are minima; supported functions have monotone slopes; no `ExcludedMiddle`; Boyd and Vandenberghe, *Convex Optimization*, sections 3.1.3 and 4.2.3) |
| `theories/Optimization/SecondDerivative.v` | 208 | original over `Optimization/ConvexTangent` and section 5's `MeanValue` (convex subsets contain the points between their points; `IsMonotoneOn`; a monotone derivative supports, so a non-negative second derivative gives convexity, under `ExcludedMiddle`; the converse at points with a right neighbourhood in the subset; on the whole line the two agree; `exp` convex from its stub axioms; Boyd and Vandenberghe, section 3.1.4) |
| `theories/Optimization/ConvexVec.v` | 187 | original over `Optimization/ConvexTangent` and `Analysis/LineDerivative` (convex sets and functions on `fvec n`; supported by a gradient field implies convex; a convex function with gradients supported by them, through its restriction to a segment and the one-variable tangent theorem; minimum at a stationary point; Boyd and Vandenberghe, sections 2.1.4, 3.1.1, 3.1.3, 4.2.3) |
| `theories/Optimization/LeastSquaresConvex.v` | 118 | original over `Optimization/ConvexVec`, `Analysis/Gradient` and `VecChainRule` (`‖A x - b‖²` supported by `2 Aᵀ (A x - b)`, so convex, with that gradient by the chain rule; a zero of `Aᵀ (A x - b)` a minimiser; Boyd and Vandenberghe, sections 3.1.3, 4.2.3) |
| `theories/Probability/ProbabilityMeasure.v` | 172 | original over `Measure/FiniteMeasure` and `MeasureMonotone` (`IsProbabilityMeasure` refining `IsFiniteMeasure`, the record `ProbabilitySpace`; bound by one, complement, union bound under Univalence and `ExcludedMiddle`; normalisation of a finite measure; the Dirac measure under Funext and `ExcludedMiddle`; Folland, sections 1.3 and 10.1) |
| `theories/Probability/RandomVariable.v` | 89 | original over `Measure/Borel` and `Pushforward` (`IsRandomVariable` as a measurable map into the Borel reals, the events `f ≤ t` measurable under `ExcludedMiddle`, the law a probability measure, constants and Borel functions of random variables; Folland, sections 2.1 and 10.1) |
| `theories/Probability/DistributionFunction.v` | 124 | original over `Measure/MeasureContinuity` (the distribution function of a Borel probability measure on `R`: in `[0, 1]`, monotone, right-continuous along `t + 1 / (n + 1)`, limits `0` and `1` along `-n` and `n`, under Univalence and `ExcludedMiddle`; Folland, sections 1.5 and 10.1) |
| `theories/Probability/FiniteSelection.v` | 184 | original over `Hierarchy/HPropLattice` and `Subsets` (finite selections of a sequence of events by a Boolean mask below `N`: their meet and the product of their weights, dropping one index, empty selections, measurability under `ExcludedMiddle`) |
| `theories/Probability/Independence.v` | 162 | original over `Probability/FiniteSelection` and `RandomVariable` (independent events, mutual independence of a sequence as every finite selection multiplying, independent random variables and sequences of them; symmetry, the complement of one of two independent events, mutual gives pairwise, rays of independent random variables, under Univalence and `ExcludedMiddle`; Durrett, *Probability: Theory and Examples*, section 2.1) |
| `theories/Probability/IndependentComplements.v` | 207 | original over `Probability/Independence` (mutual independence survives shifting the sequence and replacing any one event, so all events, by its complement; the meet of a block of complements has probability `∏ (1 - P Uₖ)`, under Univalence and `ExcludedMiddle`; Durrett, section 2.1) |
| `theories/Probability/UnionBound.v` | 114 | original over `Measure/MeasureContinuity` (tails of finite sums; finite unions `U 0 ⊔ ... ⊔ U n` bounded by the partial sums; countable subadditivity `P (⋃ Uₙ) ≤ Σ P Uₙ` for a convergent series, by continuity from below, under Univalence and `ExcludedMiddle`; Durrett, section 1.1) |
| `theories/Probability/BorelCantelli.v` | 196 | original over `Probability/UnionBound` and `IndependentComplements` (the event `limsup Uₙ`; the first Borel-Cantelli lemma, `Σ P Uₙ` convergent gives `P (limsup Uₙ) = 0`; the second, mutually independent with unbounded partial sums gives `P (limsup Uₙ) = 1`, through `∏ (1 - pₖ) (1 + Σ pₖ) ≤ 1` in place of the exponential bound; under Univalence and `ExcludedMiddle`; Durrett, section 2.3) |
| `theories/Probability/LebesgueExpectation.v` | 162 | original over `Measure/ChangeOfVariables`, `IntegralLinear` and `IndicatorReal` (`pmeasure P`, a probability measure read in `[0, ∞]`; `expectation` its integral; linear, monotone, `|E f| ≤ E |f|`; constants and indicators; the law of `f` the image of `pmeasure P`, so `E (g ∘ f)` is the expectation of `g` under the law; under `ExcludedMiddle`; Folland, section 10.1, Durrett, section 1.6) |
| `theories/Probability/FiniteLebesgue.v` | 225 | original over `Probability/LebesgueExpectation`, `Expectation` and `Combinatorics/FiniteSum` (finite measures and integrable functions closed under sums over a finite type, the integral of the sum the sum of the integrals; `fin_prob`, the mass-weighted sum of Dirac measures on the discrete σ-algebra, a probability measure agreeing with `prob` on events; `expectation fin_prob f = expect S f`; under `ExcludedMiddle`; Durrett, section 1.6) |
| `theories/Probability/DensityMeasure.v` | 187 | original over `Measure/WithDensity`, `LebesgueRiemann`, `DominatedConvergence` and `Probability/Density` (a Borel measurable density as Lebesgue measure with that density, of total mass `1` by monotone convergence over `[-n, n)`; `dprob` its reading, a probability measure; the expectation of an integrable `g` the density expectation, by dominated convergence; under `ExcludedMiddle` and `HasTrChoice 0 nat`; Folland, sections 2.4 and 10.1) |
| `theories/Probability/MarkovIntegral.v` | 154 | original over `Probability/LebesgueExpectation` and `Measure/IntegralLinear` (a bounded measurable function integrable on a probability space; Markov's inequality `t P(E) ≤ E f`; the variance, `E f² - (E f)²` when `f²` is integrable; Chebyshev's inequality; under `ExcludedMiddle`; Durrett, *Probability: Theory and Examples*, sections 1.6 and 2.2) |
| `theories/Probability/IndependentSimple.v` | 223 | original over `Probability/Independence`, `LebesgueExpectation` and `Measure/ExtendedToReal` (independence preserved by measurable maps; for independent `f`, `g` and simple functions `s`, `t`, `E (s∘f · t∘g) = E (s∘f) E (t∘g)`; under `ExcludedMiddle`; Durrett, section 2.1) |
| `theories/Probability/IndependentNonneg.v` | 200 | original over `Probability/IndependentSimple` and `Measure/SimpleApproximation`, `DominatedConvergence` (the product of independent non-negative integrable random variables integrable, with expectation the product, by monotone convergence of the simple approximants; under `ExcludedMiddle`; Durrett, section 2.1) |
| `theories/Probability/IndependentProduct.v` | 161 | original over `Probability/IndependentNonneg` (the product of independent integrable random variables integrable, `E (f g) = E f E g`, by positive and negative parts; under `ExcludedMiddle`; Durrett, section 2.1, Theorem 2.1.12) |
| `theories/Probability/VarianceSum.v` | 225 | original over `Probability/IndependentProduct` and `MarkovIntegral` (the expectation of a finite sum; products of square-integrable functions integrable; the variance of a sum of square-integrable pairwise independent random variables the sum of their variances; under `ExcludedMiddle`; Durrett, section 2.2, Theorem 2.2.1) |
| `theories/Analysis/InverseSquares.v` | 71 | original over `Analysis/Series` and `AbsoluteSeries` (`Σ 1/(k + 1)²` converges, by comparison with twice the telescoping series `Σ (1/(k + 1) - 1/(k + 2))`) |
| `theories/Analysis/SquareSums.v` | 148 | original over `Hierarchy/RangeSum` (each `n` as `K² + d` with `d ≤ 2K`; splitting, absolute values and bounds of finite sums; a sum over `m < a` as a sum over a longer range of the terms with `m < a`; the finite Cauchy-Schwarz bound `(Σ_{i < m} aᵢ)² ≤ m Σ aᵢ²`) |
| `theories/Probability/StrongLawBounds.v` | 245 | original over `Probability/VarianceSum`, `MarkovIntegral` and `Analysis/SquareSums` (Chebyshev's bound `B / (ε² K²)` for the centred sum at a square, Markov's bound `9 B / (ε² K²)` for the gap sum to the next square, and the pathwise bound on averages between squares; under `ExcludedMiddle`; Chung, Theorem 5.1.2, for the method) |
| `theories/Probability/StrongLaw.v` | 212 | original over `Probability/StrongLawBounds`, `BorelCantelli` and `Analysis/InverseSquares` (the strong law for pairwise independent square-integrable random variables with bounded variances, by Rajchman's argument through the squares, the exceptional set a countable union of Borel-Cantelli null sets; under `ExcludedMiddle`; Chung, Theorem 5.1.2, for the statement) |
| `theories/Probability/StrongLawIID.v` | 124 | original over `Probability/StrongLaw` and `LebesgueExpectation` (the strong law for pairwise independent identically distributed random variables, equal laws, with a finite fourth moment; under `ExcludedMiddle`; Durrett, section 2.3, Theorem 2.3.5, for the statement) |
| `theories/Analysis/Cesaro.v` | 100 | original over `Analysis/Sequences` and `SquareSums` (Cesàro means: if `uₙ → l` then the averages `(u₀ + ... + uₙ) / (n + 1)` tend to `l`) |
| `theories/Analysis/GeometricIndices.v` | 221 | original over `Analysis/SquareSums` (the indices `kₙ₊₁ = kₙ + ⌊kₙ / (j + 1)⌋ + 1`, growing by a factor between `1 + 1/(j + 1)` and that factor plus one; the tail bound `Σ_{n : m < kₙ} 1/kₙ² ≤ C / (m + 1)²`; a telescoping bound over an up-closed set) |
| `theories/Analysis/GeometricInterpolation.v` | 158 | original over `Analysis/GeometricIndices` (for non-decreasing non-negative `T` with `T kₙ / kₙ → μ` along every `index j`, `T (m + 1) / (m + 1) → μ`; Durrett, section 2.4, for the argument) |
| `theories/Analysis/FiniteMax.v` | 154 | original over `Combinatorics/FiniteSum` (the non-negative reals under `Rmax` a commutative monoid, so `fsum` in it is a maximum over a finite type with no chosen enumeration; `fmax f` bounds `f`, is non-negative and below every non-negative bound) |
| `theories/Analysis/FiniteArgmax.v` | 144 | original over the kernel's `Finite` and `merely_rec_hset` (an argmax along `Fin (S m)` by the decidable order; on a merely inhabited finite type an argmax merely exists and the maximum `amax` is one real, bounded, attained, monotone and 1-Lipschitz in the family) |
| `theories/Probability/NullEvents.v` | 95 | original over `Probability/BorelCantelli` and `Analysis/MonotoneConvergence` (unions of null events; events with bounded partial sums of probabilities happen finitely often almost surely; off `limsup Uₖ` the events stop) |
| `theories/Probability/Truncation.v` | 246 | original over `Probability/MarkovIntegral`, `Measure/DominatedConvergence` and `Analysis/GeometricIndices` (truncation at `t`; `Σ P(h ≥ k + 1) ≤ E h`, `Σ E (truncate (m + 1) h)² / (m + 1)² ≤ 2 E h`, `E (truncate (n + 1) h) → E h` for integrable `h ≥ 0`; Durrett, Lemmas 2.4.3 and 2.4.4, for the statements) |
| `theories/Probability/EtemadiBounds.v` | 245 | original over `Probability/Truncation`, `VarianceSum`, `MarkovIntegral` and `Analysis/GeometricIndices` (the truncated variables; Chebyshev along `index j`, summed and exchanged, bounded by `2 C E f₀ / ε²`; the deviations happen finitely often; Durrett, section 2.4, and Etemadi 1981, for the argument) |
| `theories/Probability/EtemadiNonneg.v` | 222 | original over `Probability/EtemadiBounds`, `NullEvents`, `Analysis/Cesaro` and `GeometricInterpolation` (Etemadi's strong law for non-negative pairwise independent identically distributed integrable random variables; Durrett, section 2.4, and Etemadi 1981, for the argument) |
| `theories/Probability/Etemadi.v` | 163 | original over `Probability/EtemadiNonneg` (Etemadi's strong law: pairwise independent identically distributed integrable random variables, through positive and negative parts; Etemadi 1981 and Durrett, Theorem 2.4.1, for the statement) |
| `theories/Statistics/LinearRegression.v` | 204 | original over section 11's `LinearMap`, `LeastSquares` and `Symmetric` (the OLS estimate and hat matrix for a given inverse of the Gram matrix, over any commutative ring; textbook statements, shapes from Mathlib `Matrix.transpose_mul_mulVec_eq_iff`, `Matrix.transpose_nonsing_inv`); the definitions compute, checked over the two-element field |

| `theories/Measure/Holder.v` | 150 | original over `Measure/LpIntegrable` and `Analysis/Young` (Hölder's inequality for conjugate exponents: the product integrable and `∫ Rabs (f g) ≤ ‖f‖ₚ ‖g‖_q`, through Young's inequality at every scaling, so a zero norm needs no almost-everywhere argument; under `ExcludedMiddle`; Folland, *Real Analysis*, Theorem 6.2, for the statement) |
| `theories/Measure/AlmostEverywhere.v` | 161 | original over `Measure/Integral`, `SimpleRep` and `SimpleIntegral` (`ae mu P`, a record carrying the measurable null set; closure under consequence and pairs; almost-everywhere equality an equivalence; the integral in `[0, ∞]` monotone along almost-everywhere inequalities, with no measurability, by restricting simple functions off the null set; Folland, *Real Analysis*, section 2.2, for the statements) |
| `theories/Measure/IntegralAE.v` | 213 | original over `Measure/AlmostEverywhere` and `LpIntegrable` (Markov's inequality in `[0, ∞]`; a measurable function with zero integral vanishes almost everywhere, by the null sets where it exceeds `1/(n + 1)`; the real integral, integrability and the `Lᵖ` integral and norm respect almost-everywhere equality; a zero `Lᵖ` norm; Folland, Proposition 2.16 and section 6.1, for the statements) |
| `theories/Measure/HolderLinf.v` | 107 | original over `Measure/EssentialSup`, `LinfIntegrable` and `AlmostEverywhere` (the real integral monotone along almost-everywhere inequalities; domination almost everywhere; Hölder's inequality for `1` and `∞`; Folland, *Real Analysis*, Theorem 6.8, for the statement) |
| `theories/Measure/AELimit.v` | 168 | original over `Measure/AlmostEverywhere`, `IntegralAE` and `MeasurableReal` (countable conjunctions of almost-everywhere statements; a measurable function into `[0, ∞]` with finite integral finite almost everywhere; the measurable limit of a sequence Cauchy almost everywhere; Folland, *Real Analysis*, sections 2.1 and 2.2, for the statements) |
| `theories/Measure/SigmaTree.v` | 142 | original over `Measure/Dynkin` and HoTT's W-types (the σ-algebra generated by a family as the subsets named by well-founded trees; each in the generated λ-system at any universe, by induction; a σ-algebra under `HasTrChoice 0 nat`, the trees a set; Dynkin's theorem with the generated σ-algebra read at any universe; Durrett, *Probability: Theory and Examples*, appendix A, for the statement) |
| `theories/Measure/ProductSigma.v` | 174 | original over `Measure/SigmaGenerated` and `PiLambda` (measurable rectangles a π-system; the product σ-algebra they generate; the projections measurable; sections of members measurable, the subsets with measurable sections being a σ-algebra; Folland, sections 1.2 and 2.5, Proposition 2.34; FormalML `ProbTheory/ProductSpace` `is_measurable_rectangle` read for the shape at commit `8ee433dc802fca35f6bceb6dacb69d3c1315e886`) |
| `theories/Measure/SequenceSigma.v` | 80 | original over `Measure/ProductSigma` and `SigmaGenerated` (the σ-algebra on sequences generated by the cylinders `{h | h k ∈ U}`; coordinates measurable, and maps into sequences measurable when each coordinate is; pairs of measurable maps measurable into the product σ-algebra; Folland, *Real Analysis*, Propositions 1.4 and 2.4, for the statements; for the history-dependent forms of Dvoretzky's theorem) |
| `theories/Measure/SectionMeasure.v` | 187 | original over `Measure/ProductSigma` and `Dynkin` (slices along a map `g : X -> Y -> Z`; the subsets with measurable slices of measurable measure a λ-system for a finite measure; `x ↦ ν(E_x)` and `y ↦ μ(E^y)` measurable by Dynkin's theorem over the rectangles, whose sections have two values; Folland, section 2.5, Theorem 2.36, the finite case; FormalML `ProbTheory/ProductSpace` `product_ps_section_measurable_fst` read for the shape) |
| `theories/Measure/ProductMeasure.v` | 125 | original over `Measure/SectionMeasure`, `ExtendedToReal` and `WithDensity` (`x ↦ ν(E_x)` measurable into `[0, ∞]` for `ν` finite on measurable subsets; `E ↦ ∫ ν(E_x) dμ` a measure by monotone convergence whenever these maps are measurable, `μ(A) ν(B)` on rectangles with `ν(B)` finite; Folland, section 2.5, Theorem 2.36; FormalML `ProbTheory/ProductSpace` `explicit_product_measure_fst`, `product_measure_product`, lines 339-342 and 1326-1332, read for the shape) |
| `theories/Measure/ProductUnique.v` | 138 | original over `Measure/ProductMeasure`, `MeasureUnique` and `ChangeOfVariables` (for `μ` and `ν` finite on measurable subsets, the product measure finite and the only measure with `μ(A) ν(B)` on rectangles, under countable choice; the image under the swap of the product of `ν` and `μ` such a measure, so `∫ μ(E^y) dν = ∫ ν(E_x) dμ`; Folland, section 2.5, Theorem 2.36; FormalML `ProbTheory/ProductSpace` `product_ps_unique`, lines 721-726, read for the shape) |
| `theories/Measure/SigmaFinite.v` | 158 | original over `Measure/MeasureLimits` and `ExtendedScaling` (`sup (u k · c) = (sup u) · c` in `[0, ∞]`; the restriction `U ↦ μ(U ∩ S)` a measure, finite on measurable subsets when `μ(S)` is; along an increasing measurable cover a measure the supremum of its restrictions; σ-finite measures by an `Exhaustion` record, finite measures by the constant one; Folland, sections 1.2 and 1.3) |
| `theories/Measure/ProductSigmaFinite.v` | 89 | original over `Measure/ProductMeasure` and `SigmaFinite` (for σ-finite `ν`, `ν(E_x)` the supremum of the finite restrictions' values, so measurable in `x`; the product measure a measure, `μ(A) ν(B)` on every measurable rectangle; Folland, section 2.5, Theorem 2.36) |
| `theories/Measure/ProductSigmaUnique.v` | 123 | original over `Measure/ProductUnique` and `ProductSigmaFinite` (for σ-finite `μ` and `ν`, the rectangles of the two exhaustions exhaust `X × Y`; a measure with `μ(A) ν(B)` on rectangles restricted to them the product of the finite restrictions, so the product measure, under countable choice; `∫ μ(E^y) dν = ∫ ν(E_x) dμ`; Folland, section 2.5, Theorem 2.36) |
| `theories/Measure/IteratedIntegral.v` | 230 | original over `Measure/Integral`, `IntegralAdditive` and `IntegralScaling` (for a pairing `g : X -> Y -> Z` with measurable slices and a measure `ρ` on `Z` with `ρ(E) = ∫ ν(y ↦ E (g x y)) dμ`, `x ↦ ∫ f(g x y) dν` measurable with integral `∫ f dρ`, through indicators, multiples, sums, simple representations and monotone convergence; finite multiples of measurable maps into `[0, ∞]` measurable; Folland, section 2.5, Theorem 2.37 a) |
| `theories/Measure/Tonelli.v` | 97 | original over `Measure/IteratedIntegral`, `ProductSigmaFinite` and `ProductSigmaUnique` (Tonelli's theorem for σ-finite `μ` and `ν`: both iterated integrals measurable and equal to `∫ f d(μ × ν)`, the order over `X` first under countable choice; Folland, section 2.5, Theorem 2.37 a) |
| `theories/Measure/IntegrableFinite.v` | 122 | original over `Measure/IntegralAE`, `AELimit` and `Integrable` (`to_real ∘ h` measurable for measurable `h` into `[0, ∞]`, by the set where `h` exceeds every natural number; for `∫ h` finite, `to_real ∘ h` with the same integral as `h`, integrable, with real integral `to_real (∫ h)`; Folland, sections 2.2 and 2.3) |
| `theories/Measure/IteratedIntegrable.v` | 114 | original over `Measure/IteratedIntegral` and `IntegrableFinite` (along a pairing `g` as there, for `f` integrable against `ρ`: almost every slice integrable, the slice integrals integrable with integral `∫ f dρ`, through the slices of the positive and negative parts; Folland, section 2.5, Theorem 2.37 b) |
| `theories/Measure/Fubini.v` | 103 | original over `Measure/IteratedIntegrable` and `Tonelli` (Fubini's theorem for σ-finite `μ` and `ν` and `f` integrable against `μ × ν`: in both orders almost every slice integrable and the iterated integral `∫ f d(μ × ν)`, the order over `X` first under countable choice; Folland, section 2.5, Theorem 2.37 b) |
| `theories/Analysis/AbelSummation.v` | 128 | original (summation by parts, Abel's inequality, Cauchy sums under non-increasing weights in `[0, 1]`, statements after Knopp, *Theory and Application of Infinite Series*, section 43; for the lemma of Derman and Sacks) |
| `theories/Probability/SquareMartingale.v` | 167 | original over `Probability/MartingaleConvergence` (square-integrable differences orthogonal to the past with bounded `Σ E Zₙ²` have almost surely convergent series: the partial sums a martingale with orthogonal increments, bounded in `L¹` through `|s| ≤ 1 + s²`; statement after Ash, *Probability and Measure Theory*, Theorem 6.2.1, as FormalML QLearn/slln `Ash_6_2_1_filter` states it; for Dvoretzky's theorem in the almost-sure form) |
