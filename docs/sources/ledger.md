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
| UniMath.Combinatorics.KFiniteSubtypes | `theories/Combinatorics/KFiniteSubtypes.v` | 206 | 193 | adapted (restated: subtypes as predicates `X -> HProp` with the sigma as carrier, since Combinatorics may not import OrderTheory's `hsubtype`; finite choice over `Fin n` proved here; the bundled subtype as the record `KFiniteSubtype`) |
| UniMath.Combinatorics.Maybe | `theories/Combinatorics/Maybe.v` | 43 | 73 | mechanical |
| UniMath.Combinatorics.DecSet | `theories/Combinatorics/DecSet.v` | 18 | 41 | adapted (record over DecidablePaths; Bool instance added) |
| UniMath.Combinatorics.BoundedSearch | `theories/Combinatorics/BoundedSearch.v` | 124 | 108 | adapted (minimality truncated, no Funext; Coq-HoTT has its own port, HoTT.Misc.BoundedSearch) |
| UniMath.OrderTheory.DCPOs.Core.Basics | `theories/OrderTheory/DCPOs.v` | 413 | 250 | reproved (the type of lubs is a record, not a sigma type; the DCPO record carries `Hierarchy/Orders`'s `IsPartialOrder`, its laws one field) |
| UniMath.OrderTheory.DCPOs.Core.DirectedSets | `theories/OrderTheory/DirectedSets.v` | 310 | 200 | reproved (directed sets are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.WayBelow | `theories/OrderTheory/WayBelow.v` | 194 | 129 | mechanical |
| UniMath.OrderTheory.Lattice.CompleteHeyting (`is_complete_lattice`, the derived top, bottom and lub) | `theories/Hierarchy/CompleteLattice.v` | 756 | 140 | reproved (`IsCompleteLattice` over `Meet`, `Join` and the operation class `Sup`, refining `IsLattice`; `inf` derived as the supremum of the lower bounds; `HProp` the example under Univalence) |
| UniMath.OrderTheory.Lattice.Lattice (lattice axioms) | `theories/Hierarchy/Lattice.v` | 1612 | 157 | reproved (partial: `IsMeetSemiLattice`, `IsJoinSemiLattice`, `IsLattice` classes in the shape of Coq-HoTT abstract_algebra; idempotence from absorption kept as a constructor; duality as a named instance) |
| UniMath.OrderTheory.Lattice.Lattice (the `Lle` sections) | `theories/Hierarchy/LatticeOrder.v` | 1612 | 170 | reproved (the order is a low-priority `Le` instance and an `IsPartialOrder`) |
| UniMath.OrderTheory.Lattice.Bounded | `theories/Hierarchy/BoundedLattice.v` | 55 | 109 | reproved (`IsBoundedLattice` class; Bool instance added) |
| UniMath.OrderTheory.Lattice.Lattice (`hProp_lattice`) and Lattice.Bounded (`hProp_bounded_lattice`) | `theories/Hierarchy/HPropLattice.v` | 55 | 139 | reproved (under Univalence; instances of the lattice classes) |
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
| UniMath.CategoryTheory.Core.Functors (`functor`, identity, composite), opp_precat (`functor_opp`) | `theories/Categories/Functor.v` | 2000 | 83 | reproved (partial: a record with named projections) |
| UniMath.CategoryTheory.Core.NaturalTransformations, whiskering (`pre_whisker`, `post_whisker`) | `theories/Categories/NaturalTransformation.v` | 1016 | 116 | reproved (partial: a record, `issig_nattrans` to the sigma type, `path_nattrans` under Funext, identity, vertical composition, whiskering) |
| UniMath.CategoryTheory.FunctorCategory (`functor_precategory`) | `theories/Categories/FunctorCategory.v` | 626 | 53 | reproved (partial: local named instances, the record the interface) |
| UniMath.CategoryTheory.Core.Isos (`is_iso`, `iso`, `eq_iso`, identity, composite, inverse), Core.Univalence (`idtoiso`) | `theories/Categories/Iso.v` | 977 | 120 | reproved (partial: records `IsIso` and `Iso` with named projections; `IsIso` a proposition by uniqueness of inverses) |
| UniMath.CategoryTheory.Core.Univalence (`is_univalent`, `isotoid`, `univalent_category`), Core.PosetCat, Categories.HSET.Univalence | `theories/Categories/Univalent.v` | 680 | 127 | reproved (partial: posets univalent by `isequiv_iff_hprop`; sets univalent under Univalence through the kernel's `equiv_path_trunctype` and isomorphisms as equivalences) |
| UniMath.CategoryTheory.yoneda (`yoneda_objects`, `yoneda_map_1`, `yoneda_map_2`, `yoneda_weq`, `yoneda_fully_faithful`) | `theories/Categories/Yoneda.v` | 411 | 85 | reproved (partial: presheaves as functors from the opposite into `hset_precategory`; the lemma as an equivalence by `equiv_adjointify`; full faithfulness from it) |
| UniMath.CategoryTheory.Adjunctions.Core (`form_adjunction`, unit, counit, triangle identities, `adjunction_hom_weq`) | `theories/Categories/Adjunction.v` | 1008 | 97 | reproved (partial: a record of unit, counit and triangle identities; the hom-set equivalence; the identity adjunction) |
| UniMath.CategoryTheory.Limits.Terminal, Initial (`isTerminal`, `isInitial`, `ziso_Initials`) | `theories/Categories/Terminal.v` | 540 | 70 | reproved (partial: universal properties as the kernel's `Contr` on hom-types; uniqueness up to isomorphism; the unit and empty sets) |
| UniMath.CategoryTheory.Limits.BinProducts, BinCoproducts (`isBinProduct`, `BinProductArrow`, `isBinCoproduct`), Categories.HSET.Limits, Colimits (products and sums of sets) | `theories/Categories/BinProduct.v` | 4324 | 154 | reproved (partial: universal properties as `Contr` of the factorisations; pairing, uniqueness, products unique up to isomorphism; sets through the kernel's `isequiv_prod_coind` and `isequiv_sum_ind`) |
| UniMath.CategoryTheory.Limits.Graphs.Diagrams, Graphs.Limits, Graphs.Colimits (`graph`, `diagram`, `cone`, `isLimCone`, `limArrow`, `isColimCocone`) | `theories/Categories/Diagram.v` | 2260 | 143 | reproved (partial: records for graphs, diagrams, cones, cocones, limits, colimits; limits unique up to isomorphism) |
| UniMath.CategoryTheory.Limits.Equalizers (`isEqualizer`), Limits.Pullbacks (`isPullback`) | `theories/Categories/Equalizer.v` | 2716 | 88 | reproved (partial: the universal properties as `Contr`; the subset and fibre product of sets) |
| UniMath.CategoryTheory.Core.Functors (`functor_on_z_iso`, `fully_faithful`, `isaprop_fully_faithful`, `fully_faithful_inv_hom`, `fully_faithful_inv_identity`, `fully_faithful_inv_comp`, `iso_from_fully_faithful_reflection`, `essentially_surjective`, `split_essentially_surjective`) | `theories/Categories/FullyFaithful.v` | 2000 | 125 | reproved (partial: the hom action an `IsEquiv`; the inverse's laws by rewriting through `fmor`, not injectivity; reflection as an `Iso`) |
| UniMath.CategoryTheory.Equivalences.Core (`forms_equivalence`, `adj_equivalence_of_cats`, `identity_functor_is_adj_equivalence`), Equivalences.FullyFaithful (`inverse`, `fully_faithful_from_equivalence`, `functor_from_equivalence_is_essentially_surjective`) | `theories/Categories/Equivalence.v` | 1025 | 138 | reproved (partial: a record `AdjEquivalence` of a right adjoint with unit and counit isomorphisms; the two inverse laws by the triangle identity and naturality) |
| UniMath.CategoryTheory.Equivalences.Core (`isaprop_sigma_z_iso`, `ff_essentially_surjective_to_split`, `rad_ob`, `rad_mor`, `rad_eta`, `rad_eps`, `rad_form_adjunction`, `rad_equivalence_of_cats`) | `theories/Categories/EquivalenceFromFF.v` | 832 | 152 | reproved (partial: preimages a proposition by `path_sigma` along `isotoid` and a transport lemma; the inverse functor, unit and counit as records) |
| UniMath.CategoryTheory.catiso (`is_catiso`, `catiso`, `identity_catiso`, `catiso_ob_weq`, `adj_equivalence_of_cats_to_cat_iso`), Equivalences.Core (`adj_equiv_of_cats_is_weq_of_objects`) | `theories/Categories/CategoryIso.v` | 1540 | 94 | reproved (partial: a record `Catiso`; an isomorphism an adjoint equivalence through `rad`; the equivalence on objects of an adjoint equivalence by `isotoid` of unit and counit, not univalence of functor categories) |
| UniMath.CategoryTheory.CategoryEquality (`catiso_is_path_precat`, `catiso_is_path_cat`), catiso (`catiso_to_category_path`) | `theories/Categories/CategoryEquality.v` | 966 | 178 | reproved (contractibility of the total space of isomorphisms as a nested sigma type, then the kernel's `equiv_path_from_contr`; UniMath's chain of path equivalences not followed) |
| UniMath.CategoryTheory.slicecat (`slicecat_ob`, `slicecat_mor`, `slice_precat`, `eq_mor_slicecat`, `slicecat_to_cat`, `weq_z_iso`, `id_weq_z_iso_slicecat`, `is_univalent_slicecat`) | `theories/Categories/Slice.v` | 1012 | 131 | reproved (partial: instances on the sigma type of objects; univalence by contracting the total space of isomorphisms, not UniMath's chain of equivalences) |
| UniMath.CategoryTheory.coslicecat (`coslicecat_ob`, `coslicecat_mor`, `coslice_precat`) | `theories/Categories/Coslice.v` | 225 | 66 | reproved (partial: the precategory and its forgetful functor) |
| UniMath.CategoryTheory.CommaCategories (`comma`, `comma_pr1`, `comma_pr2`, `comma_commute`) | `theories/Categories/Comma.v` | 647 | 99 | reproved (partial: directly on the operation classes, not as a displayed category's total category; the arrow category as an example) |
| UniMath.CategoryTheory.Monads.Monads (`Monad`, `bind`, `η_bind`, `bind_η`, `bind_bind`, `Monad_from_adjunction`) | `theories/Categories/Monad.v` | 664 | 133 | reproved (partial: a record with the laws as fields, not a displayed category; the monad of an adjunction and the identity monad) |
| UniMath.CategoryTheory.Monads.MonadAlgebras (`Algebra`, `MonadAlg`, `free_Algebra`, `forget_Alg`, `free_Alg`, `free_forgetful_are_adjoints`, `forget_free_is_T`) | `theories/Categories/MonadAlgebra.v` | 416 | 125 | reproved (partial: algebras as a record, morphisms as a sigma; the adjunction by unit and counit) |
| UniMath.CategoryTheory.Monads.KleisliCategory (`Kleisli_precat_monad`, `Left_Kleisli_functor`, `Right_Kleisli_functor`, `Kleisli_functors_are_adjoints`, `Kleisli_adjunction_monad_eq`) | `theories/Categories/Kleisli.v` | 441 | 142 | reproved (partial: the adjunction by unit and counit; the comparison of monads componentwise) |
| UniMath.CategoryTheory.Exponentials (`exp`, `exp_eval`, `exp_lam`, `exp_beta`, `exp_eta`, `exp_lam_natural`, `is_exponentiable`, `Exponentials`, `exp_mor`) | `theories/Categories/Exponential.v`, `theories/Categories/CartesianClosed.v` | 1207 | 324 | reproved (partial: the exponential by its universal property, the adjunction with the product functor built from it and back; preservation, transport along equivalences and exponents not ported) |
| UniMath.CategoryTheory.Categories.HSET.Structures (`exponential_functor`, `Exponentials_HSET`) | `theories/Categories/CartesianClosed.v` | 636 | 154 | reproved (partial: function sets as exponentials; natural numbers object, kernel pairs, epis and the topos structure not ported) |
| UniMath.CategoryTheory.Presheaf (`PreShv`, `constant_PreShv`, `Terminal_PreShv`, `BinProducts_PreShv`), with UniMath.CategoryTheory.FunctorCategory (`nat_trafo_z_iso_if_pointwise_z_iso`) | `theories/Categories/Presheaf.v` | 429 | 139 | reproved (partial: the terminal object and binary products directly, not from pointwise limits; general limits and colimits, exponentials, sieves and the subobject classifier not ported) |
| UniMath.CategoryTheory.Elements (`cat_of_elems`, `cat_of_elems_mor_eq`, `cat_of_elems_forgetful`, `reflects_isos_cat_of_elems_forgetful`, `cat_of_elems_on_nat_trans`) | `theories/Categories/Elements.v` | 706 | 102 | reproved (partial: instances on the sigma type of objects, not a displayed category; pointed sets, univalence and opfibration structure not ported) |
| UniMath.CategoryTheory.RepresentableFunctors.Representation (`isUniversal`, `Representation`, `universalMap`, `universalMapProperty`, `universalMapUniqueness`, `universalMapIdentity`, `Hom1_Representation`, `Representation_to_z_iso`) | `theories/Categories/Representable.v` | 1064 | 128 | reproved (partial: universality as initiality in the category of elements and uniqueness of representations through it; the represented-functor categories and the limit and adjoint representations not ported) |
| UniMath.CategoryTheory.Adjunctions.Reflections (`reflection`, `reflection_arrow`, `reflection_uniqueness_iso`, `left_adjoint_to_reflection`, `reflections_to_is_right_adjoint`) | `theories/Categories/Reflection.v` | 689 | 166 | reproved (partial: the universal property as `Contr`; the equivalence of the two data and transport along isomorphisms not ported) |
| UniMath.CategoryTheory.Adjunctions.Coreflections (`coreflection`, `coreflection_arrow`, `coreflection_uniqueness_iso`, `right_adjoint_to_coreflection`, `coreflections_to_is_left_adjoint`) | `theories/Categories/Coreflection.v` | 689 | 171 | reproved (partial: as for Reflections, dually) |
| UniMath.CategoryTheory.LeftKanExtension (`lan_point`, `lan_mor`, `lan`, `lan_commute`, `lan_nat_trans`, `lan_precomposition_are_adjoints`) | `theories/Categories/KanExtension.v`, `theories/Categories/LanSets.v` | 668 | 285 | reproved (partial: Kan extensions as reflections along precomposition; the pointwise formula for set-valued functors as a set quotient, not from colimits in a general target) |
| UniMath.CategoryTheory.RightKanExtension (`GlobalRightKanExtensionExists`, `GlobalRan`, `RightKanExtension_from_limits`) | `theories/Categories/KanExtension.v`, `theories/Categories/RanSets.v` | 226 | 274 | reproved (partial: right Kan extensions as coreflections along precomposition; the pointwise formula for set-valued functors as compatible families, not from limits in a general target) |
| UniMath.CategoryTheory.Monoidal.Categories (`monoidal_data`, `monoidal_laws`, `monoidal`, `triangle_identity`, `pentagon_identity`), with Monoidal.WhiskeredBifunctors (`bifunctor_leftidax`, `bifunctor_leftcompax`, `functoronmorphisms_are_equal`, `functoronmorphisms1`) | `theories/Categories/Monoidal.v` | 2796 | 192 | reproved (partial: one record in place of the displayed sigma types; the opposite structure and the derived laws of sections 2 to 6 left to node (c)) |
| UniMath.CategoryTheory.Monoidal.Examples.CartesianMonoidal (`cartesian_monoidalcat`), Monoidal.Examples.SetCartesianMonoidal (`SET_cartesian_monoidal`) | `theories/Categories/CartesianMonoidal.v` | 705 | 106 | reproved (partial: the laws by splitting into projections; the properties and closed structure of sections 2 and 3 not ported) |
| UniMath.CategoryTheory.Monoidal.Functors (`preserves_tensordata`, `preserves_unit`, `preserves_associativity`, `preserves_leftunitality`, `preserves_rightunitality`, `fmonoidal_lax`, `fmonoidal`, `identity_fmonoidal`, `comp_fmonoidal_lax`, `comp_fmonoidal`, `is_mon_nat_trans`, `is_mon_nat_trans_identity`, `is_mon_nat_trans_comp`) | `theories/Categories/MonoidalFunctor.v`, `theories/Categories/MonoidalNat.v` | 1959 | 274 | reproved (partial: records in place of sigma types; strict and symmetric functors, whiskering of monoidal transformations and the bundled versions not ported) |
| UniMath.CategoryTheory.Monoidal.Categories, sections 3, 4 and 6 (`leftwhiskering_faithful`, `rightwhiskering_faithful`, `right_whisker_with_lunitor`, `left_whisker_with_runitor`, `lunitor_preserves_leftwhiskering_with_unit`, `unitors_coincide_on_unit`, `unitorsinv_coincide_on_unit`, `monoidal_triangle_identity_inv`, `monoidal_triangle_identity'_inv`, `monoidal_pentagon_identity_inv`) | `theories/Categories/MonoidalCoherence.v` | 2048 | 196 | reproved (partial: by cancelling isomorphisms; the second triangle directly, not through the swapped structure; the opposite structure and the bundled accessors not ported) |
| UniMath.Algebra.GroupAction (`ActionStructure`, `ac_assoc`, `left_mult`, `is_equivariant`, `is_equivariant_identity`, `is_equivariant_comp`) | `theories/Algebra/GroupAction.v` | 750 | 129 | reproved (a class over an explicit action map on a set, not a record of a set with a structure; the action on left cosets after Coq-HoTT `Algebra.Groups.QuotientGroup`) |
| UniMath.Algebra.Free_Monoids_and_Groups (`ismonoidop_concatenate`, `free_monoid`, `free_monoid_unit`, `free_monoid_extend`, `free_monoid_extend_comp`, `free_monoid_universal_property`, `free_monoidfun`; Floris van Doorn) | `theories/Algebra/FreeMonoid.v` | 773 | 139 | reproved (lists of the kernel's `Spaces.List` with `IsMonoidHom` over explicit operations; abelian free monoids and groups and presented monoids left out) |
| UniMath.CategoryTheory.Limits.Zero (`isZero`, `Zero`, `ZeroArrowFrom`, `ZeroArrowTo`, `ArrowsToZero`, `ArrowsFromZero`, `ZeroArrow`, `ZeroArrowEq`, `ZeroArrow_comp_left`, `ZeroArrow_comp_right`, `ZeroEndo_is_identity`, `z_iso_Zeros`, `ZerosArrowEq`) | `theories/Categories/ZeroObject.v` | 200 | 102 | reproved (a zero object as initial and terminal over Terminal's predicates; the record named `ZeroObject`, apart from Hierarchy's `Zero`) |
| UniMath.CategoryTheory.Monics (`isMonic`, `identity_isMonic`, `isMonic_comp`, `isMonic_postcomp`, `is_iso_isMonic`), Epis (`isEpi`, `identity_isEpi`, `isEpi_comp`, `isEpi_precomp`, `is_iso_isEpi`), Categories.HSET.MonoEpiIso (`MonosAreInjective_HSET`) | `theories/Categories/MonicEpi.v` | 694 | 123 | reproved (predicates on morphisms; the subcategory of monics and the functor-category monics left out) |
| UniMath.CategoryTheory.Limits.Kernels (`isKernel`, `Kernel`, `KernelArrow`, `KernelCompZero`, `KernelIn`, `KernelCommutes`, `KernelInsEq`, `KernelArrowisMonic`, `KernelInComp`, `iso_from_Kernel_to_Kernel`) | `theories/Categories/Kernel.v` | 579 | 122 | reproved (the universal property as `Contr` of the factorisations; equalizer correspondence and transport lemmas left out; the kernel of the identity added) |
| UniMath.CategoryTheory.Limits.Cokernels (`isCokernel`, `Cokernel`, `CokernelArrow`, `CokernelCompZero`, `CokernelOut`, `CokernelCommutes`, `CokernelOutsEq`, `CokernelArrowisEpi`, `CokernelOutComp`, `iso_from_Cokernel_to_Cokernel`) | `theories/Categories/Cokernel.v` | 555 | 130 | reproved (the dual of Kernel.v) |
| UniMath.CategoryTheory.PrecategoriesWithAbgrops (`categoryWithAbgrops`, `to_abgr`), PreAdditive (`isPreAdditive`, `PreAdditive`, `to_premor_linear'`, `to_postmor_linear'`, `to_premor_unel'`, `to_postmor_unel'`, `PreAdditive_invlcomp`, `PreAdditive_invrcomp`, `oppositePreAdditive`) | `theories/Categories/Preadditive.v` | 1355 | 134 | reproved (a class over explicit hom-set operation families with Hierarchy's `IsAbGroup`; the quotient of a preadditive category left out) |
| UniMath.CategoryTheory.PreAdditive (`PreAdditive_unel_zero`, `to_inv_isMonic`, `to_inv_isEpi`, `KernelInOp`, `CokernelOutOp`, the monics and epis section) | `theories/Categories/PreadditiveKernel.v` | 1100 | 113 | reproved (monics and epis characterised by vanishing composites in both directions) |
| UniMath.CategoryTheory.Limits.BinDirectSums (`isBinDirectSum`, `BinDirectSum`, `ToBinDirectSumFormula`, `FromBinDirectSumFormula`, `ToBinDirectSumFormulaUnique`, `FromBinDirectSumFormulaUnique`, `ToBinDirectSumsEq`, `FromBinDirectSumsEq`, `to_isBinProduct`, `to_isBinCoproduct`, `BinDirectSum_BinProduct`, `BinDirectSum_BinCoproduct`, `to_In1_isMonic`, `to_In2_isMonic`, `to_Pr1_isEpi`, `to_Pr2_isEpi`) | `theories/Categories/DirectSum.v` | 902 | 184 | reproved (over the Preadditive class; maps into and out of a direct sum by the sum formulas from the start) |
| UniMath.CategoryTheory.Additive (`AdditiveStructure`, `CategoryWithAdditiveStructure`, `to_Zero`, `to_BinDirectSums`, `to_BinProducts`, `to_BinCoproducts`, `oppositeAdditiveCategory`), Limits.BinDirectSums (`BinDirectSumIndAr`, `BinDirectSumIndArEq1`, `BinDirectSumIndArEq2`, `BinDirectSumIndArComp`) | `theories/Categories/Additive.v` | 1518 | 127 | reproved (chosen zero object and direct sums; quotients and the kernel-equalizer correspondence left out) |
| UniMath.CategoryTheory.Abelian (`AbelianPreCat`, `MonicsAreKernels`, `EpisAreCokernels`, `MonicToKernel`, `EpiToCokernel`, `monic_epi_is_iso`, `monic_epi_z_iso`, `Abelian_opp`) | `theories/Categories/Abelian.v` | 1492 | 161 | reproved (an additive precategory with chosen kernels and cokernels, not UniMath's zero object with products and coproducts; pullbacks, equalizers and the image factorisation left out) |
| UniMath.CategoryTheory.Abelian (`MonicKernelZero_isKernel`, `MonicKernelZero`, `EpiCokernelZero_isCokernel`, `EpiCokernelZero`, `KernelZeroisMonic`, `CokernelZeroisEpi`) | `theories/Categories/AbelianKernel.v` | 1492 | 150 | reproved (zero kernels detect monics through the groups of morphisms rather than coequalizers) |
| UniMath.CategoryTheory.AbelianPushoutPullback (`AbelianPullbackEpi2`), PseudoElements (`PEq_isEpi`) | `theories/Categories/AbelianPullback.v` | 373 | 167 | reproved (pullbacks as kernels of a difference out of the direct sum, not from equalizers; covers in place of pseudo-elements up to equivalence) |
| UniMath.CategoryTheory.ShortExactSequences (`isExact`, `isExactisMonic`, `isExactisEpi`), PseudoElements (`PEq_isExact`) | `theories/Categories/Exact.v` | 1056 | 124 | reproved (exactness as an epi factorisation through the kernel rather than the image a kernel; one direction of `PEq_isExact` as covers) |
| UniMath.CategoryTheory.ShortExactSequences (`ShortExact`, `ShortShortExact_isKernel`, `ShortShortExact_Cokernel`, `ShortExact_from_isShortExact`) | `theories/Categories/ShortExact.v` | 1056 | 128 | reproved (over the exactness of `Exact`; the opposite and the pullback and pushout correspondences left out) |
| UniMath.CategoryTheory.FiveLemma (`FiveLemma_isMonic`, `FiveLemma_isEpi`) | `theories/Categories/FourLemma.v` | 639 | 138 | reproved (diagram chases with explicit covers rather than pseudo-elements) |
| UniMath.CategoryTheory.FiveLemma (`FiveLemma`, `ShortExactFiveLemma`) | `theories/Categories/FiveLemma.v` | 639 | 95 | reproved (over the four lemmas; rows as explicit morphisms rather than a record of five-row data) |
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
| UniMath.Algebra.GaussianElimination.Elimination (Echelon_Form) | `theories/LinearAlgebra/Echelon.v` | 1383 | 165 | adapted (`is_leading`, `is_leading_unique`, `is_row_echelon` with the order on `Fin` through the kernel's `fin_to_nat`; the invariant `IsPivoted`, `pivoted_echelon`, `matrix_init` and `pivoted_extend` original) |
| UniMath.Algebra.GaussianElimination.Elimination (`gaussian_elimination`, `select_pivot_row_coprod`) | `theories/LinearAlgebra/Elimination.v` | 1383 | 248 | reproved (`search_nonzero`, the step `elimination_found` interchanging and clearing a column by one matrix, `elimination_pivoted` and `gaussian_elimination` by induction on columns peeling the last one, the multiplier computed; upstream clears column by column with partial echelon predicates) |
| UniMath.Algebra.GaussianElimination.Corollaries (BackSub) | `theories/LinearAlgebra/BackSubstitution.v` | 744 | 159 | reproved (`is_upper_triangular`, `diagonal_nonzero`, `back_sub` by recursion on the size peeling the last row and column, `back_sub_spec`, `back_sub_unique`, `upper_triangular_inverse` two-sided at once through `matrix_inverse_of_equiv`) |
| UniMath.Algebra.GaussianElimination.Corollaries (Inverse, Misc) | `theories/LinearAlgebra/Invertible.v` | 744 | 213 | reproved (`pivoted_full_upper` by comparing pivot columns with row indices from both ends, `zero_row_no_right_inverse`, `matrix_invertible_dec` computing, checked over the two-element field; `right_inverse_invertible`, `left_inverse_invertible`) |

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
| HoTT.Classes.interfaces.orders (`PartialOrder`, `TotalOrder`, `StrictOrder`) and canonical_names (`EquivRel`) | `theories/Hierarchy/Orders.v` | 199 | 222 | reproved (`IsEquivRel`, `IsPreOrder`, `IsPartialOrder`, `IsTotalOrder`, `IsStrictOrder` as propositions over `Le`/`Lt`; totality merely, where upstream's `TotalRelation` is a sum; set-ness of a partial order derived, not assumed; asymmetry of a strict order derived) |
| HoTT.Classes.interfaces.abstract_algebra (`IsApart`) | `theories/Hierarchy/Apartness.v` | 463 | 128 | reproved (`IsApart` and `IsTightApart` as propositions over `Apart`; set-ness derived under Funext; the tight apartness of decidable paths original) |
| HoTT.Classes.interfaces.abstract_algebra (`IsSemiGroup` through `IsAbGroup`) | `theories/Hierarchy/Monoid.v` | 463 | 239 | reproved (the operation, unit and inverse are explicit arguments, not the `SgOp`, `MonUnit`, `Inverse` classes; laws stated directly; cancellation and inverse lemmas from `Classes.theory.groups` in the form Ring.v needs) |
| HoTT.Classes.interfaces.abstract_algebra (`IsSemiCRing`, `IsRing`, `IsCRing`, `IsIntegralDomain`) | `theories/Hierarchy/Ring.v` | 463 | 231 | reproved (semiring and ring noncommutative with both distributive laws, after Mathlib; commutative ring a refinement of ring; zero-product law in Mathlib's positive form; left cancellation in an integral domain, from `Classes.theory.integral_domains`, added 2026-10-17 for the rationals; the two-element ring as example) |
| HoTT.Classes.interfaces.abstract_algebra (`IsField`, `IsDecField`) | `theories/Hierarchy/Field.v` | 463 | 129 | reproved (inverse is the total `Inv`, constrained on elements apart from zero, not `Recip` on a subtype; strong extensionality through the parent `IsApartRing` since 2026-10-18, stated directly before; a decidable field with decidable paths is a field and an integral domain, original; the two-element field as example) |
| HoTT.Classes.theory.apartness, Classes.theory.fields (`strongleftcancellation_plus_field`, `mult_apart_zero_l`, `mult_apart_zero_r`); also UniMath Algebra.Apartness, Algebra.ConstructiveStructures (`isapbinop`, `apCDRplus`, `CDRplus_apcompat_l`, `CDRplus_apcompat_r`, `apCDRmult`, `CDRmultapCDRzero`) | `theories/Hierarchy/ApartRing.v` | 548 | 183 | reproved (a property class `IsApartRing` over `IsRing` and `IsApart`, taking the two extensionality fields out of `IsField`; translation, negation and differences for any apartness ring rather than a field; the decidable case moved from `Field.v`) |
| HoTT.Classes.theory.fields (`recip_inverse'`, `recip_proper`, `mult_apart_zero`, `recip_apart_zero`, `recip_distr_alt`, `apart_negate`, `recip_negate`, `recip_involutive`, `equal_quotients`); also UniMath Algebra.ConstructiveStructures (`CDRmultapCDRzero`, `islinv_CDRinv`, `isrinv_CDRinv`) | `theories/Hierarchy/ConstructiveField.v` | 318 | 143 | reproved (restated: the total `Inv` with apartness hypotheses rather than `Recip` on the subtype of elements apart from zero; cancellation by an element apart from zero added) |
| HoTT.Classes.interfaces.orders (`PseudoOrder`, `FullPseudoOrder`), Classes.orders.orders (`apart_total_lt`, `pseudo_order_lt_apart`, `pseudo_order_lt_apart_flip`, `not_lt_apart_lt_flip`, `pseudoorder_strictorder`, `nlt_trans`, `nlt_antisymm`, `not_lt_le_flip`, `fullpseudo_partial`, `fullpseudo_fullpartial`, `le_stable`) | `theories/Hierarchy/PseudoOrder.v` | 762 | 192 | reproved (property classes over Quince's `IsTightApart`, `IsStrictOrder` and `IsPartialOrder`; mixed transitivity stated for pseudo-orders; an example on `Unit` added) |
| HoTT.Classes.interfaces.orders (`PseudoSemiRingOrder`, `FullPseudoSemiRingOrder`), Classes.orders.rings, Classes.orders.semirings (`flip_lt_negate`, `flip_neg_negate`, `flip_pos_minus`, `pos_mult_compat`, `nonneg_mult_compat`, `square_nonneg`, `le_0_1`, `lt_0_1`) | `theories/Hierarchy/PseudoOrderedRing.v` | 1540 | 179 | reproved (restated: for rings over `IsApartRing`, so the partial subtraction field is dropped and strong extensionality of multiplication comes from the apartness ring) |
| HoTT.Classes.interfaces.orders (`MeetSemiLatticeOrder`, `JoinSemiLatticeOrder`, `LatticeOrder`), Classes.orders.lattices (`meet_sl_order_meet_sl`, `join_sl_order_join_sl`, `meet_l`, `meet_sl_le_spec`, `join_sl_le_spec`) | `theories/Hierarchy/LatticeOfOrder.v` | 855 | 152 | reproved (one class `IsLatticeOrder` on `IsPartialOrder`; the algebraic `IsLattice` through `islattice_of_absorb`, as a definition) |
| HoTT.Classes.interfaces.orders (`OrderedField`), Classes.orders.fields (`pos_recip_compat`, `neg_recip_compat`, `flip_lt_recip`, `field_split2`); HoTT Book section 11.2 | `theories/Hierarchy/ConstructiveOrderedField.v` | 295 | 114 | reproved (restated: the total `Inv` with apartness hypotheses rather than `Recip` on the subtype; over `IsField`, `IsPseudoOrderedRing` and `IsLatticeOrder`) |
| HoTT.Classes.orders.orders (`dec_strict_pseudo_order`, `dec_pseudo_order`, `dec_full_pseudo_order`), Classes.orders.lattices (`total_meet_min`, `total_join_max`) | `theories/Hierarchy/DecidablePseudoOrder.v` | 1219 | 129 | reproved (restated: from Quince's `IsOrderedField` with decidable trichotomy rather than a decidable strict order; minimum and maximum by cases on the trichotomy) |
| HoTT.Classes.interfaces.orders (`SemiRingOrder`, `StrictSemiRingOrder`, `OrderedField`) | `theories/Hierarchy/OrderedRing.v` | 199 | 239 | reproved (`IsOrderedRing`, `IsStrictOrderedRing`, `IsOrderedField`, `IsArchimedeanField` in the shape of Mathlib's `IsOrderedRing`, `IsStrictOrderedRing`, `LinearOrderedField`: a partial order and a strict order coupled by x < y iff x ≤ y and not y ≤ x, decidable trichotomy; the Archimedean property through `of_nat` original; the laws of `of_nat` into a semiring moved here from `Numbers/Nat` on 2026-10-17) |
| HoTT.Classes.implementations.peano_naturals (semiring, order, distance) and Classes.theory.naturals (initiality) | `theories/Numbers/Nat.v` | 960 | 195 | reproved (instances on the kernel's `nat` proved by its `Spaces.Nat.Core` lemmas; initiality as preservation and uniqueness for `of_nat`, not a `NaturalsToSemiRing` class; distance as the sum of truncated differences with upstream's specification as a lemma) |
| HoTT.Classes.implementations.natpair_integers (ring, integral domain) | `theories/Numbers/Int.v` | 1116 | 154 | reproved (on the kernel's `Spaces.Int`, not a quotient of pairs; the zero-product law by signs) |
| HoTT.Classes.implementations.natpair_integers (`Zle`, `Zlt`, the semiring orders) | `theories/Numbers/IntOrder.v` | 1116 | 226 | reproved (order by the sign of the difference, decidable by computation; `IsStrictOrderedRing`, `IsTotalOrder`, trichotomy, tight apartness) |
| HoTT.Classes.implementations.field_of_fractions (module Frac: the fraction record, its equivalence, the operations and their respect proofs) | `theories/Numbers/Rationals.v` | 560 | 166 | reproved (over `Numbers/Int` with a positive denominator, not an arbitrary integral domain with a nonzero one; `Q` the kernel's `Colimits.Quotient`, operations by `Quotient_rec2`; respect proofs one cancellation and `int_ring`) |
| HoTT.Classes.implementations.field_of_fractions (module Frac ring laws, FracField `F_ring`) | `theories/Numbers/RationalsRing.v` | 560 | 118 | reproved (each law one `int_ring` call after quotient induction into an hProp; no Funext) |
| HoTT.Classes.implementations.field_of_fractions (FracField `F_dec`, `Fdec_rec`, `F_field`) | `theories/Numbers/RationalsField.v` | 560 | 216 | reproved (decidable paths by a Boolean test descended to the quotient, no univalence; the inverse by the sign of the numerator keeps the denominator positive; `IsDecField` with no axiom, `IsField` and `IsIntegralDomain` under Funext by Hierarchy/Field) |
| HoTT.Sets.Ordinals (Accessible, WellFounded, irreflexive_ordinal_relation) | `theories/OrderTheory/WellFounded.v` | 840 | 219 | reproved (`IsWellFounded R` over a relation like `IsEquivRel`; well-founded induction and recursion with its computation rule, asymmetry, pullback along a map, subrelations and the well-foundedness of `<` on `nat` original, with the statements of HoTT Book 10.3 and UniMath Combinatorics.WellFoundedRelations) |
| HoTT.Sets.Ordinals (Extensional, IsOrdinal, Ordinal, Isomorphism and its groupoid laws, equiv_path_Ordinal, path_Ordinal) | `theories/OrderTheory/Ordinal.v` | 840 | 231 | reproved (`IsOrdinal A` over the operation class `Lt`, a strict order by Hierarchy/Orders; `OrderIso` over `Lt` instead of a sigma of types with relations; paths characterised first for variable carriers, then transported to the record; `Empty`, `Unit`, `nat` as examples) |
| HoTT.Sets.Ordinals (IsSimulation, isinjective_simulation, simulation_is_minimal, path_simulation, is_simulation_isomorphism, ishprop_Isomorphism, ishset_Ordinal, isordinal_simulation, resize_ordinal) | `theories/OrderTheory/Simulation.v` | 840 | 219 | reproved (identity and composition added; well-foundedness along a simulation by the pullback and subrelation lemmas of WellFounded.v, not a fresh induction; `isordinal_equiv` transports along an equivalence without resizing, the relation staying in its universe) |
| HoTT.Sets.Ordinals (initial_segment, in_, out, initial_segment_property, is_simulation_out, isinjective_initial_segment, equiv_initial_segment_simulation, path_initial_segment_simulation) | `theories/OrderTheory/InitialSegment.v` | 840 | 168 | reproved (no `PropResizing`: the segment's carrier lives in the join of the carrier's and the relation's universes; injectivity by transporting a simulation along a path of ordinals; the isomorphism stated from the segment at `a` to the one at `f a`) |
| HoTT.Sets.Ordinals (lt_Ordinal, is_mere_relation_lt_on_Ordinal, bound, bound_property, isembedding_initial_segment, Ordinal_is_ordinal, isomorphism_to_initial_segment, ordinal_initial) | `theories/OrderTheory/OrdinalOfOrdinals.v` | 840 | 155 | reproved (no `PropResizing`: the definition of `<` makes Rocq infer that an ordinal's relation shares its carrier's universe, `lt_Ordinal@{u u0} : Lt@{u u} Ordinal@{u0 u0}` with `u0 < u`; otherwise the upstream proofs) |
| HoTT.Sets.Ordinals (successor, lt_successor) | `theories/OrderTheory/OrdinalSuccessor.v` | 840 | 112 | adapted (the order on `A + Unit` an instance; `PropResizing` dropped) |
| HoTT.Sets.Ordinals (Section Image, limit, le_on_Ordinal, limit_is_upper_bound) | `theories/OrderTheory/OrdinalLimit.v` | 840 | 153 | reproved (no `PropResizing`: the carrier is the kernel's `Colimits.Quotient` of the index type by "the two initial segments are order isomorphic", small and equal to the path relation under Univalence, in place of the resized image; the order stated with `OrderIso` for the same reason; `le_Ordinal` an instance, a proposition under Funext) |
| HoTT.Algebra.Groups.Group (`IsSemiGroupPreserving`, `grp_homo_unit`, `grp_homo_inv`, `grp_homo_id`, `grp_homo_compose`, `grp_iso_inverse`) | `theories/Algebra/GroupHom.v` | 1311 | 94 | reproved (a class over a map between carriers with explicit operations, after Hierarchy/Monoid, not a wild-category morphism of bundled groups) |
| HoTT.Algebra.Groups.Subgroup (`IsSubgroup`, `Build_IsSubgroup'`, `subgroup_group`, `subgroup_incl`, `trivial_subgroup`, `maximal_subgroup`, `subgroup_intersection`, `subgroup_preimage`) | `theories/Algebra/Subgroup.v` | 1382 | 139 | reproved (a class over a predicate with explicit operations; the group of a subgroup as Hierarchy's `Group` record) |
| HoTT.Algebra.Groups.Subgroup (`grp_kernel`, `isembedding_istrivial_kernel`, `istrivial_kernel_isembedding`, `grp_image`, `grp_image_in`) | `theories/Algebra/KernelImage.v` | 1382 | 87 | reproved (kernel and image as predicates with subgroup instances; injectivity iff trivial kernel as one equivalence of statements) |
| HoTT.Algebra.Groups.Subgroup (`subgroup_generated_type`, `sgt_inv`, `sgt_op'`, `subgroup_generated`, `subgroup_generated_in`, `subgroup_generated_rec`, `functor_subgroup_generated`) | `theories/Algebra/SubgroupGenerated.v` | 1382 | 85 | adapted (the words over explicit operations; the subgroup through the one-step criterion) |
| HoTT.Algebra.Groups.Subgroup (`IsNormalSubgroup`, `isnormal_conj`, `in_cosetL`, `in_cosetL_unit`, `equiv_in_cosetL_symm`, `in_cosetL_cong`, `isnormal_trivial_subgroup`, `isnormal_maximal_subgroup`, `grp_kernel`) | `theories/Algebra/NormalSubgroup.v` | 1382 | 174 | reproved (normality a class over a subgroup predicate; the coset relation with relation instances; a normalising tactic for group words, original) |
| HoTT.Algebra.Groups.QuotientGroup (`QuotientGroup`, `grp_quotient_map`, `grp_quotient_rec`, `grp_quotient_ind_hprop`, `equiv_grp_quotient_ump`, `grp_kernel_quotient_iso`) | `theories/Algebra/QuotientGroup.v` | 414 | 139 | reproved (the kernel's set quotient by the coset relation with explicit operations; the universal property as a map, a homomorphism instance and uniqueness; effectiveness under Univalence) |
| HoTT.Algebra.Groups.QuotientGroup (`grp_image_quotient`, `isequiv_grp_image_quotient`, `grp_first_iso`), Classes.theory.ua_first_isomorphism (`isomorphic_first_isomorphism_surjection`) | `theories/Algebra/FirstIsomorphism.v` | 687 | 106 | reproved (injectivity by gluing classes, Funext only; equivalences by surjective embedding) |
| HoTT.Classes.theory.ua_second_isomorphism (`isomorphic_second_isomorphism`), Algebra.Groups.Subgroup (`subgroup_product`) | `theories/Algebra/SecondIsomorphism.v` | 1610 | 126 | reproved (the group form H/(H∩N) ≃ HN/N of the universal-algebra statement; products described explicitly; injectivity by effectiveness under Univalence) |
| HoTT.Classes.theory.ua_third_isomorphism (`isomorphic_third_isomorphism`) | `theories/Algebra/ThirdIsomorphism.v` | 195 | 106 | reproved (the group form (G/N)/(M/N) ≃ G/M; M/N as the image predicate of a homomorphism into G/N) |
| HoTT.Algebra.Groups.QuotientGroup (`LeftCoset`, `finite_leftcoset`, `subgroup_index`), Algebra.Groups.Subgroup (`equiv_sigma_in_cosetL_subgroup`) | `theories/Algebra/LeftCoset.v` | 1796 | 96 | reproved (the coset space of a subgroup predicate over explicit operations; each class equivalent to the subgroup by left translation; finite under Univalence by the kernel's `finite_quotient`) |
| HoTT.Algebra.Groups.Finite (`divides_fcard_subgroup`, `fcard_grp_quotient`) | `theories/Algebra/Lagrange.v` | 64 | 70 | reproved (`fcard_quotient` and `finadd_const` over the coset space; the order of a quotient group as the index, with the product form instead of division) |
| HoTT.Algebra.AbGroups.AbHom (`sgop_hom`, `inverse_hom`, `grp_hom`, `ab_hom`, the functoriality of `ab_hom`) | `theories/Algebra/AbHom.v` | 143 | 136 | reproved (homomorphisms as maps with an `IsGroupHom` instance; pointwise operations directly, not through biproducts) |
| HoTT.Algebra.AbGroups.Biproduct (`ab_biprod`, injections, projections, `ab_biprod_rec`, its beta and eta laws, `isequiv_ab_biprod_rec`, `ab_biprod_corec`, `ab_diagonal`, `ab_codiagonal`) | `theories/Algebra/Biproduct.v` | 338 | 172 | reproved (a product of carriers with componentwise explicit operations; the bifunctor and twist lemmas left out) |
| HoTT.Algebra.Groups.Group (`grp_pow`, `grp_pow_add`), Algebra.AbGroups.Z (`grp_pow_homo`), Algebra.AbGroups.FiniteSum (`ab_sum_const`) | `theories/Algebra/IntPower.v` | 1440 | 129 | reproved (powers by the kernel's `int_iter` of left multiplication; uniqueness of the homomorphism from the integers added; finite sums as `sum_fin`) |
| HoTT.Algebra.AbGroups.Cyclic (`cyclic`, `cyclic_in`), Algebra.AbGroups.Z (`abgroup_Z`) | `theories/Algebra/Cyclic.v` | 69 | 118 | reproved (the quotient by the image of multiplication by `n`, not a cokernel; generation by the class of 1 and the maps out added) |
| HoTT.Algebra.Groups.FreeGroup (`Words`, `change_sign`, `change_sign_inv`, `freegroup_type`, `freegroup_eta`, `freegroup_tau`, `sgop_freegroup`, `word_change_sign`, `word_change_sign_ww`, `word_change_sign_inv`, `inverse_freegroup_type`) | `theories/Algebra/FreeGroupWords.v` | 582 | 132 | reproved (the kernel's `Quotient` of an inductive one-step reduction instead of a truncated coequalizer; the inverse of a word by recursion) |
| HoTT.Algebra.Groups.FreeGroup (`word_concat_wV`, `word_concat_Vw`, `FreeGroup`, `freegroup_in`, `word_rec`, `words_rec`, `words_rec_pp`, `words_rec_coh`, `FreeGroup_rec`, `FreeGroup_rec_beta`, `FreeGroup_ind_homotopy`, `equiv_freegroup_rec`) | `theories/Algebra/FreeGroup.v` | 582 | 147 | reproved (the extension to words as the free-monoid fold; the free group on any type; generation, functoriality and `IsFreeGroup` left out) |
| HoTT.Algebra.Groups.Presentation (`GroupPresentation`, `gp_generators`, `gp_rel_index`, `gp_relators`, `group_gp`, `grp_pres_rec`), UniMath Algebra.Free_Monoids_and_Groups (`presented_gr`, `presented_gr_intro`, `presented_gr_extend`, `presented_gr_universal_property`) | `theories/Algebra/Presentation.v` | 165 | 120 | reproved (the quotient of the free group by the normal closure of the relators, not a coequalizer of groups; finite presentations left out) |
| HoTT.Algebra.Rings.Ring (`RingHomomorphism`, `rng_homo_id`, `rng_homo_compose`, `grp_homo_rng_homo`, `rng_iso_inverse`) | `theories/Algebra/RingHom.v` | 913 | 97 | reproved (a class over the operation classes rather than a record of bundled rings; isomorphisms as equivalences with the class) |
| HoTT.Algebra.Rings.Ideal (`IsLeftIdeal`, `IsRightIdeal`, `IsIdeal`, `ideal_zero`, `ideal_unit`, `ideal_intersection`, `ideal_sum`, `ideal_kernel`) | `theories/Algebra/Ideal.v` | 1253 | 161 | reproved (ideals as predicates with instances; preimages, the commutative case and the multiples of an integer added; products, quotients of ideals and annihilators left out) |
| HoTT.Algebra.Rings.Ideal (`ideal_generated`, `ideal_generated_rec`, `ideal_principal`) | `theories/Algebra/IdealGenerated.v` | 1253 | 133 | reproved (over the words of `SubgroupGenerated`; principal ideals of a commutative ring as multiples added) |
| HoTT.Algebra.Rings.QuotientRing (`QuotientRing`, `rng_quotient_map`, `issurj_rng_quotient_map`, `QuotientRing_ind_hprop`, `QuotientRing_rec`) | `theories/Algebra/QuotientRing.v` | 184 | 130 | reproved (over the quotient group with operation-class instances; the kernel of the projection under Univalence and the commutative case added) |
| HoTT.Algebra.Rings.QuotientRing (`rng_first_iso`, `rng_first_iso'`) | `theories/Algebra/RingFirstIsomorphism.v` | 184 | 81 | reproved (injectivity of the induced map and the surjective case, not the isomorphism onto the image subring) |
| HoTT.Algebra.Rings.Ring (`ring_product`, `ring_product_fst`, `ring_product_snd`, `ring_product_corec`) | `theories/Algebra/ProductRing.v` | 913 | 93 | reproved (operation-class instances on the product type over the biproduct of the additive groups; the commutative case and uniqueness of the pairing added) |
| HoTT.Algebra.Rings.ChineseRemainder (`rng_homo_crt`, `issurjection_rng_homo_crt'`, `rng_homo_crt_beta_left`, `rng_homo_crt_beta_right`, `issurjection_rng_homo_crt`, `chinese_remainder`) | `theories/Algebra/ChineseRemainder.v` | 153 | 145 | reproved (coprime as one in the sum of the ideals; injectivity on the quotient by the intersection directly under Univalence, not through the first isomorphism theorem; `chinese_remainder_prod` left out) |
| HoTT.Algebra.Rings.Localization (`IsMultiplicativeSubset`, `ismultiplicative_isinvertible`, `Fraction`, `fraction_eq`, `fraction_eq_simple`, `frac_add`, `frac_add_wd`, `frac_mult`, `frac_negate`, the operation instances) | `theories/Algebra/Localization.v` | 548 | 155 | reproved (a class over the operation classes; well-definedness in both arguments at once by `cring_paths`; powers left out) |
| HoTT.Algebra.Rings.Localization (`rng_localization`, `loc_in`, `isinvertible_rng_localization`, `fraction_decompose`, `rng_localization_ind`) | `theories/Algebra/LocalizationRing.v` | 548 | 99 | reproved (every ring law by `cring_paths` on representatives; invertibility as an explicit inverse `1 / s`) |
| HoTT.Algebra.Rings.Localization (`rng_localization_rec_map`, `rng_localization_rec`, `rng_localization_rec_beta`, `rng_localization_ind_homotopy`) | `theories/Algebra/LocalizationRec.v` | 548 | 118 | reproved (inverses given as a function, made multiplicative by uniqueness of inverses; uniqueness of the induced map against any homomorphism agreeing on the ring) |
| HoTT.Algebra.Rings.Module (`IsLeftModule`, `lm_zero_l`, `lm_zero_r`, `lm_minus_one`, `lm_neg`, `isleftmodule_ring`) | `theories/Algebra/Module.v` | 718 | 105 | reproved (a class over the operation classes with a `Scalar` action class, not a record over bundled abelian groups; scalars over finite sums added; right modules left out) |
| HoTT.Algebra.Rings.Module (`LeftModuleHomomorphism`, `lm_homo_id`, `lm_homo_compose`, `lm_iso_inverse`) | `theories/Algebra/ModuleHom.v` | 718 | 92 | reproved (a class on maps; scalar multiplication over a commutative ring as a homomorphism added; the wild category of modules left out) |
| HoTT.Algebra.Rings.Module (`IsLeftSubmodule`, `isleftmodule_leftsubmodule`, `isleftsubmodule_grp_kernel`, `isleftsubmodule_grp_image`) | `theories/Algebra/Submodule.v` | 718 | 141 | reproved (predicates with instances; the zero and whole submodules, intersections, sums and preimages added) |
| HoTT.Algebra.Rings.Module (`isleftmodule_quotientabgroup`, `QuotientLeftModule`, `lm_first_iso`) | `theories/Algebra/QuotientModule.v` | 718 | 151 | reproved (over the quotient group with operation-class instances; the kernel of the projection under Univalence and the universal property added; the first isomorphism theorem as injectivity and the surjective case) |
| HoTT.Algebra.Rings.Vector (`isleftmodule_isleftmodule_vector`), Algebra.Rings.KroneckerDelta (`kronecker_delta`, `kronecker_delta_refl`, `kronecker_delta_neq`, `rng_sum_kronecker_delta_l`) | `theories/Algebra/FreeModule.v` | 365 | 125 | reproved (vectors as functions on `Fin n` under Funext rather than lists of length `n`; sums with one nonzero term over `sum_fin`; the decomposition in the basis added) |
| HoTT.Algebra.Rings.Matrix (`Matrix`, `abgroup_matrix`, `isleftmodule_abgroup_matrix`, `matrix_mult`, `identity_matrix`, `associative_matrix_mult`, `left_distribute_matrix_mult`, `right_distribute_matrix_mult`, `left_identity_matrix_mult`, `right_identity_matrix_mult`, `matrix_mult_lact_l`) | `theories/Algebra/Matrix.v` | 1049 | 150 | reproved (matrices as functions on `Fin m` and `Fin n` under Funext rather than vectors of vectors; sums as `sum_fin`, associativity by `sum_fin_swap`) |
| HoTT.Algebra.Rings.Matrix (`matrix_ring`) | `theories/Algebra/MatrixRing.v` | 1049 | 146 | reproved (the ring of square matrices as an instance; the action on vectors, its laws, and the correspondence with homomorphisms of free modules over a commutative ring original, after Mathlib `Matrix.toLin'`, `LinearMap.toMatrix'`) |
| HoTT.Algebra.Rings.Matrix (`matrix_transpose`, `matrix_transpose_transpose`, `matrix_transpose_plus`, `matrix_transpose_lact`, `matrix_transpose_mult`, `matrix_transpose_identity`, `matrix_trace`, `matrix_trace_plus`, `matrix_trace_lact`, `matrix_trace_mult`, `trace_transpose`, `matrix_diag`, `matrix_diag_plus`, `matrix_diag_mult`) | `theories/Algebra/MatrixTranspose.v` | 1049 | 159 | reproved (most laws hold by `idpath` on functions; the trace of a product of rectangular matrices; triangular matrices and minors left out) |
| HoTT.Algebra.Universal.Algebra (`Signature`, `Operation`, `Algebra`, `issig_algebra`, `path_algebra`, `path_ap_carriers_path_algebra`, `path_path_algebra`) | `theories/Algebra/UAlgebra.v` | 153 | 130 | adapted (restated: a symbol has a finite arity `n` with arguments indexed by `Fin n`, as in Coq-HoTT's `Classes.interfaces.ua_algebra`, rather than an arbitrary type of positions, so that quotient algebras exist without choice; the signature of pointed magmas and the algebra of natural numbers added as examples) |
| HoTT.Algebra.Universal.Homomorphism (`OpPreserving`, `IsHomomorphism`, `Homomorphism`, `hset_homomorphism`, `path_homomorphism`, `homomorphism_id`, `homomorphism_compose`, `assoc_homomorphism_compose`, `left_id_homomorphism_compose`, `right_id_homomorphism_compose`), Classes.theory.ua_homomorphism (`is_homomorphism_inv`) | `theories/Algebra/UAHom.v` | 560 | 138 | adapted (restated: finite arities; the wild-category instances left out; the inverse of a homomorphism whose maps are equivalences proved by `equiv_inj`) |
| HoTT.Algebra.Universal.TermAlgebra (`CarriersTermAlgebra`, `CarriersTermAlgebra_rec`, `ExtendDRelTermAlgebra`, `ExtendRelTermAlgebra`, `hprop_extend_drel_term_algebra`, `reflexive_extend_rel_term_algebra`, `symmetric_extend_drel_term_algebra`, `transitive_extend_drel_term_algebra`, `equivrel_extend_rel_term_algebra`) | `theories/Algebra/UATerm.v` | 392 | 149 | adapted (restated: finite arities; the equivalence relation as Hierarchy's `IsEquivRel`, which includes being a family of propositions) |
| HoTT.Algebra.Universal.TermAlgebra (`ExtendPathTermAlgebra`, `dependent_path_extend_path_term_algebra`, `path_extend_path_term_algebra`, `hset_carriers_term_algebra`, `equiv_path_extend_path_term_algebra`, `TermAlgebra`, `isinj_var_term_algebra`, `isinj_ops_term_algebra`) | `theories/Algebra/UATermSet.v` | 392 | 112 | adapted (restated: finite arities) |
| HoTT.Algebra.Universal.TermAlgebra (`map_term_algebra`, `is_homomorphism_map_term_algebra`, `hom_term_algebra`, `precomp_var_term_algebra`, `isequiv_precomp_var_term_algebra`, `ump_term_algebra`) | `theories/Algebra/UATermRec.v` | 392 | 102 | adapted (restated: finite arities; agreement of homomorphisms on variables as a lemma and uniqueness of the extension added) |
| HoTT.Algebra.Universal.Congruence (`OpCompatible`, `OpsCompatible`, `IsCongruence`, `hprop_is_congruence`, `HomCompatible`), Classes.theory.ua_first_isomorphism (`cong_ker`, `is_congruence_ker`), Algebra.Universal.TermAlgebra (`is_congruence_extend_rel_term_algebra`) | `theories/Algebra/UACongruence.v` | 748 | 124 | adapted (restated: finite arities, uncurried; equivalence relations as Hierarchy's `IsEquivRel`; compatibility of the kernel by function extensionality rather than induction on curried arguments; equality as a congruence added) |
| HoTT.Classes.theory.ua_quotient_algebra (`carriers_quotient_algebra`, `ops_quotient_algebra`, `QuotientAlgebra`, `compute_op_quotient`, `hom_quotient`, `surjection_quotient`, `is_isomorphism_quotient`, `hom_quotient_algebra_mapout`, `compute_quotient_algebra_mapout`, `ump_quotient_algebra`) | `theories/Algebra/UAQuotient.v` | 359 | 133 | reproved (operations by `fin_quotient_rec` rather than recursion on a list of sorts; the isomorphism when related elements are equal by an explicit inverse, without Univalence; uniqueness of the descended homomorphism added) |
| HoTT.Classes.theory.ua_subalgebra (`ClosedUnderOp`, `IsClosedUnderOps`, `IsSubalgebraPredicate`, `Subalgebra`, `hom_inc_subalgebra`, `is_isomorphism_inc_improper_subalgebra`), ua_first_isomorphism (`in_image_hom`, `is_subalgebra_predicate_in_image_hom`), ua_homomorphism (`IsIsomorphism`, `is_isomorphism_inv`, `is_isomorphism_compose`) | `theories/Algebra/UASubalgebra.v` | 834 | 150 | reproved (restated: finite arities, uncurried; closure of the image by `fin_merely_choice`; isomorphisms as a class bundling the homomorphism property; paths of subalgebras under Univalence left out) |
| HoTT.Classes.theory.ua_first_isomorphism (`def_first_isomorphism`, `hom_first_isomorphism`, `embedding_first_isomorphism`, `surjection_first_isomorphism`, `is_isomorphism_first_isomorphism`, `hom_first_isomorphism_surjection`, `hom_first_isomorphism_inj`) | `theories/Algebra/UAFirstIso.v` | 273 | 121 | reproved (restated: isomorphisms as `IsUAIso` under Funext, the paths of algebras under Univalence left out; the homomorphism property on classes of representatives by `fin_quotient_ind_hprop`, so no step needs Univalence) |
| HoTT.Classes.theory.ua_second_isomorphism (`cong_trace`, `is_congruence_trace`, `is_subalgebra_class`, `def_second_isomorphism`, `embedding_second_isomorphism`, `surjection_second_isomorphism`, `is_isomorphism_second_isomorphism`) | `theories/Algebra/UASecondIso.v` | 228 | 132 | reproved (restated: the classes meeting the subalgebra as the image of the homomorphism from the subalgebra to the quotient rather than through `in_class`; Univalence only for injectivity; stated as `IsUAIso`) |
| HoTT.Classes.theory.ua_third_isomorphism (`cong_quotient`, `is_congruence_quotient`, `def_third_surjection`, `surjection_third_surjection`, `hom_third_isomorphism`, `is_isomorphism_third_isomorphism`) | `theories/Algebra/UAThirdIso.v` | 195 | 98 | reproved (restated: the congruence on the finer quotient as the kernel of the surjection, shown under Univalence to relate classes of related elements, so the theorem is the surjective first isomorphism theorem without transport along a path of algebras; stated as `IsUAIso`) |

On 2026-10-17 the thirty-one files that imported `canonical_names` only
for its classes and notations (the `StatsBook/` directory, `Reals/Axioms`,
`Ring`, `Order`, `Experiments/SpecEquiv`) switched to these two files,
each gaining a `Local Open Scope hierarchy_scope` line; `Reals/Axioms`
states its eight ring laws as plain universal statements instead of
Coq-HoTT's law classes. The line counts below are from after that change.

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
statement list. `Analysis/` (2026-10-17) stubs the exponential and the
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
| `theories/Hierarchy/RangeSum.v` | 213 | original (`fold_range`, `sum_range`, `prod_range` over the naturals below n; laws under the monoid, semiring, ring and ordered-ring classes; shapes from Mathlib `Finset.sum_range_*`; the exchange of two range folds `fold_range_swap`) |
| `theories/Combinatorics/ListSum.v` | 113 | original (`fold_list`, `list_sum`, `list_prod` on the kernel's lists; range folds as list folds over `seq`; `sum_fin` over the kernel's `Fin`, with pointwise extension) |
| `theories/Combinatorics/ListSumMap.v` | 72 | original (sums of mapped lists: extensionality under `InList`; under a semiring the pointwise sum, left and right scalar multiples and the constant map, after Mathlib's `List.sum_map_add`, `List.sum_const`) |
| `theories/Combinatorics/ListConcat.v` | 61 | original (`list_concat` on the kernel's lists, its `app` and `list_map` laws, the sum of a flattened list under a monoid) |
| `theories/Combinatorics/ListMap2.v` | 32 | original (two laws of the kernel's `list_map2` with truncating defaults: a second-argument map is a `list_map`, a post-composed function factors out) |
| `theories/Combinatorics/Permutation.v` | 247 | original (the inductive `Permutation` relation on the kernel's lists, an equivalence; invariance of length, `InList`, `for_all`, `list_map`, concatenation, reversal, and of `fold_list` under `IsCommutativeMonoid`, hence of `list_sum` and `list_prod`; proofs structural so they compute; statement list of Rocq Stdlib `Lists.Permutation`, nothing copied) |
| `theories/Hierarchy/Power.v` | 151 | original (`npow` under `Mult`, `One`; exponent laws under a monoid, the power of a product under a commutative monoid, `0 ^ (S n) = 0` under a semiring, non-negativity and positivity under the ordered-ring classes; shapes from Mathlib `Monoid.npow` and its `pow_*` lemmas) |
| `theories/Combinatorics/Binomial.v` | 170 | original (the binomial theorem `binomial_theorem` for `npow (a + b) n` under `IsSemiRing` and a commutative multiplication, by induction through Pascal's rule, which the kernel's `nat_choose` satisfies by computation; the row sum of Pascal's triangle `sum_choose_row`; shape of Mathlib `add_pow`) |
| `theories/Combinatorics/Counting.v` | 95 | original (the cardinality of a sigma over `Fin n` as `sum_fin`, so the kernel's `finadd` is `sum_fin`; the sum of a constant; `indicator` of a decidable predicate and the cardinality of a decidable subset of `Fin n` as the sum of its indicator; shapes from Mathlib `Fintype.card_sigma`, `Finset.card_eq_sum_ones`) |
| `theories/Combinatorics/FinArith.v` | 88 | original (`Fin n + Fin m`, `Fin n * Fin m` and a sigma over `Fin n` of `Fin (J k)` equivalent to `Fin` of the sum, product and `sum_fin`, by induction on `n` from the kernel's rearrangements; the statements are UniMath's `weqfromcoprodofstn`, `weqfromprodofstn`, `weqstnsum1`) |
| `theories/Combinatorics/FinSumPermute.v` | 94 | original (`sum_fin_transpose_last_two`, `sum_fin_plus_1`, `sum_fin_transpose_last_with`, `sum_fin_equiv`, `sum_fin_equiv'`, over the kernel's `fin_equiv_hfiber`) |
| `theories/Combinatorics/FiniteSum.v` | 122 | original (`sum_along`, `sum_along_equiv`, `fsum` by `merely_rec_hset`, `fsum_enum`, `fsum_fin`, `fsum_ext`, `sum_fin_zero`, `sum_fin_plus`, `fsum_zero`, `fsum_plus`) |
| `theories/Reals/Sum.v` | 85 | original (`sum_f_R0` and the Stdlib `PartSum` names the StatProofBook route uses, each one application of RangeSum; nothing copied) |
| `theories/OrderTheory/KnasterTarski.v` | 104 | original (least and greatest fixpoints of a monotone endomap of a complete lattice; shapes from Mathlib `Order.FixedPoints`) |
| `theories/OrderTheory/GaloisConnection.v` | 150 | original (adjunctions between `IsPartialOrder` carriers; monotonicity, unit and counit, triple identities, uniqueness of each adjoint, identity, composition, the opposite order; shapes from Mathlib `Order.GaloisConnection`) |
| `theories/OrderTheory/ClosureOperator.v` | 156 | original (closure and kernel operators, closed elements, both from a Galois connection, the connection of a closure operator onto its closed elements; shapes from Mathlib `Order.Closure`) |
| `theories/Numbers/IntRing.v` | 114 | original (Stdlib `ring` for `Int` through a decidable Prop-valued equality; axiom-free) |
| `theories/Numbers/IntSign.v` | 102 | original (Boolean sign tests on `Int`, invariant under a positive factor; cancellation, antisymmetry) |
| `theories/Numbers/RationalsOrder.v` | 232 | original (comparison tests on fractions descended to `Q` by `Quotient_rec2`; `Le`, `Lt` decidable by computation; implications lifted through `implb`; total order, ordered ring) |
| `theories/Numbers/RationalsOrderedField.v` | 191 | original (strict order, strictly ordered ring, decidable trichotomy, `isorderedfield_Q`, apartness) |
| `theories/Numbers/RationalsConstructive.v` | 50 | original (`meet_Q`, `join_Q`, `isconstructiveorderedfield_Q`: the rationals as an ordered field of HoTT Book section 11.2, from `isconstructiveorderedfield_decidable`) |
| `theories/Numbers/RationalsTactic.v` | 157 | original (Stdlib `ring` and `field` for `Q` through a decidable Prop equality, after `Numbers/IntRing` and `Reals/Ring`; `q_ring`, `q_field`; the midpoint `Q_mid` and density) |
| `theories/Numbers/Cuts.v` | 139 | original (two-sided Dedekind cuts after the HoTT Book's definition 11.2.1, statements only; closure and order of the predicates, `path_cut` under Univalence, `IsHSet Cut` through `issig_cut`, the rational cuts `Q_cut`) |
| `theories/Numbers/RationalsArchimedean.v` | 103 | original (a bound for a fraction by integer cases written through `of_nat`, `Q_archimedean`, `Q_archimedean_scaled`) |
| `theories/Numbers/CutsApprox.v` | 74 | original (the HoTT Book's approximation lemma for cuts, statement only: locatedness stepped by induction and the Archimedean property) |
| `theories/Numbers/CutsAdd.v` | 138 | original (`sumset`, `cut_plus` with locatedness by approximation, `cut_neg`, `cut_zero`; HoTT Book 11.2 definitions, statements only) |
| `theories/Numbers/CutsAddLaws.v` | 136 | original (commutativity and associativity through sums of predicates, unit by roundedness, inverses by approximation, each a `path_cut`) |
| `theories/Numbers/RationalsMinMax.v` | 205 | original (mixed strict and non-strict order lemmas on Q, rewriting, sums, negation, products by a factor of known sign, `Q_inv_pos`, `Q_min`, `Q_max`; the strict-order helpers moved here from `CutsApprox` and `CutsAdd`) |
| `theories/Numbers/QIntervals.v` | 122 | original (a product of interval points lies above and below corner products, by sign cases; `prod_bound`; `diff_bound` over a box) |
| `theories/Numbers/CutsBox.v` | 142 | original (boxes of witnesses, corners above and below, `min4`, `max4`, `corners_disjoint` through a common point) |
| `theories/Numbers/CutsBoxDecide.v` | 120 | original (`box_close`, `box_decide`: a coarse box bounds the sides, a narrow box inside it decides) |
| `theories/Numbers/CutsMult.v` | 118 | original (`cut_mult` through corner products after the HoTT Book 11.2, statement only; `cut_mult_comm`, `cut_one`) |
| `theories/Numbers/CutsSep.v` | 105 | original (`cut_eq_sep`: equality of cuts from separation by roundedness and locatedness; `below_point`, `above_point`; common points of witness intervals) |
| `theories/Numbers/CutsMultLaws.v` | 190 | original (`cut_mult_one_r`, `cut_mult_assoc` through `triple_point`, `cut_mult_plus_distr_l`, mirrored forms; each a separation at one common point) |
| `theories/Numbers/CutsOrder.v` | 110 | original (`cut_lt` by a rational between, `cut_le` by inclusion of lower predicates, after the HoTT Book 11.2, statements only; irreflexive, transitive, cotransitive, partial order, rational cuts) |
| `theories/Numbers/CutsOrderAlg.v` | 114 | original (monotone addition, `0 < 1`, positive and non-negative products, `cut_archimedean`) |
| `theories/Numbers/CutsInv.v` | 148 | original (reciprocal lemmas on Q; `cut_inv_pos` for a cut above zero, after the HoTT Book 11.2, statement only; locatedness at the reciprocals) |
| `theories/Numbers/CutsInvLaw.v` | 70 | original (`cut_mult_inv_pos` by separation at witness points) |
| `theories/Numbers/CutsRing.v` | 100 | original (operation and order instances on `Cut`; the abelian group, multiplicative monoid and commutative ring under Univalence; `Q_cut_plus`, `of_nat_cut`) |
| `theories/Numbers/CutsField.v` | 189 | original (under the section hypotheses `ExcludedMiddle` and `Univalence`: trichotomy, `cut_inv` by cases, `IsDecField`, `IsStrictOrderedRing`, `isarchimedeanfield_cut`; `Print Assumptions` shows only the kernel's gated axioms) |
| `theories/Numbers/CutsComplete.v` | 123 | original (under `ExcludedMiddle`: `cut_completeness` in the shape of `Reals/Completeness`; the bound's predicates decided to `Unit` or `Empty` to stay in the cuts' universe without resizing) |
| `theories/Hierarchy/OrderedField.v` | 145 | original (mixed strict and non-strict transitivity, `of_nat_nonneg`, `of_nat_pos`, the sign of a difference, negation and sums of positive and non-negative elements, `ordered_field_decidable_paths` from trichotomy, `inv_pos`; Mathlib's `lt_of_lt_of_le`, `sub_pos`, `inv_pos` for the statement list) |
| `theories/Numbers/DecFieldTactic.v` | 144 | original (Stdlib `ring` and `field` for any commutative ring or decidable field with decidable paths, generic in the carrier after `Numbers/IntRing` and `Reals/Ring`: `deq`, `decring_theory`, `decfield_theory`, `dec_ring`, `dec_field`; a registering section unsets universe polymorphism) |
| `theories/Numbers/OfInt.v` | 177 | original (`of_int` into any ring by the sign; successor, predecessor, the ring-map laws by the kernel's `Int_ind`, agreement with `of_nat`, the identity on `Int`; positive, strictly monotone, order-reflecting and injective into a strictly ordered ring; statement list of Coq-HoTT `Classes.interfaces.integers` and Mathlib's `Int.cast`) |
| `theories/Numbers/OfQ.v` | 181 | original (fraction identities in a decidable field by `dec_field` in one monomorphic section; `of_Q` into any ordered field by `Quotient_rec`, the ring-map laws, `Q_of_int_frac`, agreement with `of_int` and `of_nat`; statement list of Coq-HoTT `Classes.interfaces.rationals` and Mathlib's `Rat.cast`) |
| `theories/Numbers/OfQOrder.v` | 131 | original (`of_Q` strictly monotone by the sign of `frac_diff`, preserving and reflecting both orders, injective by trichotomy, the identity on `Q`; statement list of Coq-HoTT `Classes.orders.fields`, `Classes.theory.rationals` and Mathlib's `Rat.cast_strictMono`) |
| `theories/Numbers/LinearForm.v` | 232 | original (linear forms over `Q` as a constant and a coefficient list; sum, scaling, constants, variables, the constant test `coefs_zerob` and the product `lf_mult` with a constant factor; the denotation `lf_den` in an ordered field through `of_Q` and its laws, the ring identities by `dec_ring` in one monomorphic section; shape of Rocq Stdlib `micromega/RingMicromega`, `EnvRing` only) |
| `theories/Numbers/LinearTerm.v` | 146 | original (the syntax `LinTerm` with the numerals 0 and 1, rational constants and scalars and products, `lin_den`, `lin_normalise` to a `LinForm`, the test `lin_linearb`, `lin_normalise_sound` for linear terms; shape of Stdlib `EnvRing`'s `PExpr`, `norm_aux_spec` only) |
| `theories/Numbers/LinearConstraint.v` | 117 | original (constraints `0 < f`, `0 ≤ f` over linear forms, `cst_holds`, the positive combination `cst_combine` and its soundness, the contradiction test `cst_contra` and its soundness; the certificate idea of Rocq Stdlib `micromega/Fourier`, `RingMicromega`'s `checker` only) |
| `theories/Numbers/FourierMotzkin.v` | 196 | original (Fourier-Motzkin elimination over `Q`: `fm_step` on one variable, `fm_elim` over all, `fm_refute`, `fm_refute_sound` in any ordered field; examples computed by conversion; soundness only) |
| `theories/Numbers/LinarithSound.v` | 139 | original (hypotheses `LinHyp` as pairs of linear terms, `hyp_to_cst_sound`, the chain `hyps_arrow`, the reflective `linarith_sound`, negation of the goal by trichotomy; Rocq Stdlib `Lra`'s design in outline only) |
| `theories/Numbers/Linarith.v` | 178 | original (the tactic `linarith` over any `IsOrderedField`: Ltac reification whose denotation is the goal up to conversion, atoms for products of two non-constant factors, the check by `vm_compute`; the user interface of Rocq Stdlib `Lra`, the name of Mathlib's `linarith`; no plugin) |
| `theories/Numbers/LinarithTests.v` | 99 | original (eighteen lemmas of `Reals/Order` and `Reals/Inequalities` restated over any ordered field and each proved by one `linarith`, with two examples of scalars and atoms) |
| `theories/Experiments/SpecEquiv.v` | 171 | original |
| `theories/Reals/Axioms.v` | 248 | original (since 2026-10-17 one structure axiom, `IsArchimedeanField R`, and eight for the type and operations; the laws of Stdlib's `Raxioms.v` are projections under Stdlib's names) |
| `theories/Reals/Order.v` | 68 | original |
| `theories/Reals/Inequalities.v` | 247 | original (positivity and cancellation lemmas, opposites, two-sided addition and right multiplication, the non-negative square, after Stdlib's RIneq names) |
| `theories/Reals/Pow.v` | 103 | original (since 2026-10-17 a facade: `pow` is `Hierarchy/Power`'s `npow` at `R`, the Rocq Stdlib `Rfunctions` names projections; then `pow_mult_distrib`, `pow_abs`, `pow_incr`, `pow_R1_Rle` and Bernoulli's inequality `pow_bernoulli`) |
| `theories/Reals/MinMax.v` | 172 | original (`Rmax`, `Rmin` by `Rle_lt_dec`; bounds, selection, commutativity, least upper bound and greatest lower bound in both senses, opposites, the bound of a `fold_range Rmax`; Stdlib `Rbasic_fun` names) |
| `theories/Reals/Abs.v` | 139 | original (`Rabs` by the sign; value on each sign, non-negativity, `Rle_abs`, `Rabs_Ropp`, `Rabs_minus_sym`, the bounds `Rabs_def1`, `Rabs_def2`, `Rabs_le`, positivity off zero, `Rabs_eq_0`, idempotence; Stdlib `Rbasic_fun` names) |
| `theories/Reals/AbsTriangle.v` | 74 | original (`Rabs_mult`, `Rabs_triang`, `Rabs_triang_inv`, `Rabs_triang_inv2`; Stdlib `Rbasic_fun` names) |
| `theories/Reals/Dist.v` | 97 | original (`Rdist x y := Rabs (x - y)`; non-negativity, symmetry, zero iff equal, triangle inequality, additivity, opposites, scaling, the two-sided bounds `Rdist_lt_bounds`, `Rdist_lt_of_bounds`, the product bound; Stdlib `Rfunctions` names) |
| `theories/Reals/Completeness.v` | 65 | original (stub: one axiom, `completeness`, Stdlib `Raxioms` shape over `R -> HProp` with truncated boundedness and inhabitation; `is_upper_bound`, `bound`, `is_lub`, uniqueness) |
| `theories/Reals/Archimedean.v` | 96 | original (`INR` monotone, `Rinv_lt_contravar`, `Rinv_le_contravar`, `Rinv_involutive_pos`, `archimedes_inv` and `Rinv_INR_lt`: the terms `/ INR (S n)` eventually below any positive `eps`; Stdlib `RIneq`, `Rlimit` names) |
| `theories/Analysis/Exp.v` | 119 | original (stub: four axioms; the rest derived) |
| `theories/Analysis/Ln.v` | 121 | original (stub: two axioms; the rest derived) |
| `theories/Analysis/Rpower.v` | 53 | original (defined as exp (y * ln x)) |
| `theories/Analysis/Sqrt.v` | 89 | original (defined by cases on trichotomy; `sqrt_exp_ln`, `ln_sqrt`, `sqrt_mult` added 2026-10-18) |
| `theories/Analysis/Sequences.v` | 127 | original (`Un_cv` with the truncated existential, a proposition under Funext; constants, extensionality, shifts both ways and by one, `cond_eq`, `UL_sequence`; halves; Stdlib `Rseries`, `SeqProp` names) |
| `theories/Analysis/LimitAlgebra.v` | 121 | original (`CV_plus`, `CV_opp`, `CV_minus`, `cv_cvabs`, `CV_scal`, `Un_cv_bounded`, `CV_mult`; Stdlib `SeqProp` names) |
| `theories/Analysis/LimitOrder.v` | 76 | original (`Un_cv_le` and its constant forms, `Un_cv_squeeze`, `Un_cv_inv_INR`; Stdlib `SeqProp`, `Rlimit` shapes) |
| `theories/Analysis/Series.v` | 94 | original (`infinite_sum` as `Un_cv` of `sum_f_R0`; uniqueness, sums, scalars, opposites, differences, non-negativity, termwise comparison of sums, the terms tend to zero; Stdlib `Rfunctions`, `PartSum` names) |
| `theories/Analysis/PowLimit.v` | 89 | original (`pow_lt_1_zero` as `Un_cv`: a positive base below one through `a (1 + h) = 1`, Bernoulli's inequality and the squeeze against `/ h * / INR (S n)`; the general base through its absolute value; Stdlib `Rfunctions` name) |
| `theories/Analysis/GeometricSeries.v` | 60 | original (`GP_finite`, `GP_sum` off `x = 1`, `GP_infinite` for `Rabs x < 1`; Stdlib `Rfunctions`, `PartSum` (`tech3`), `Rseries` names) |
| `theories/Analysis/FunctionLimits.v` | 175 | original (`near`, the punctured neighbourhood with a truncated existential; `limit_pt` for Stdlib's `limit1_in` off the point; constants, identity, sums, opposites, differences, scalars, local bounds, products; `single_limit` through `near_point`) |
| `theories/Analysis/Continuity.v` | 105 | original (`continuity_pt` as the limit at the value, as in Stdlib; the full-neighbourhood form by `R_decidable_paths`; the algebra, `continuity_pt_comp`, `continuity_seq`; Stdlib `Ranalysis1` names) |
| `theories/Analysis/Derivatives.v` | 197 | original (`derivable_pt_lim` as `limit_pt` of the difference quotient at 0; `limit_ext_off`, `limit_shift`; extensionality, uniqueness, constants, identity, sums, opposites, differences, scalars, continuity from derivability, Leibniz's rule; Stdlib `Ranalysis1` names; `derivable_pt_lim_quadratic`, a derivative from an error bound quadratic in the increment) |
| `theories/Analysis/ChainRule.v` | 116 | original (`limit_comp_cont`; the Caratheodory `slope` by `R_decidable_paths`, its continuity and factorisation; `derivable_pt_lim_comp`, `derivable_pt_lim_pow`) |
| `theories/Analysis/CauchyComplete.v` | 82 | original (`Cauchy_crit`; `R_complete` from the completeness axiom applied to the reals eventually below the sequence, constructively) |
| `theories/Analysis/MonotoneConvergence.v` | 64 | original (`Un_growing`, `EUn`, `growing_cv` under `ExcludedMiddle` as a section hypothesis, the statement implying LPO) |
| `theories/Analysis/IntervalCover.v` | 102 | original (under `ExcludedMiddle`: `lub_approx`; `interval_cover`, local bounds of a class closed under maximum give a global bound, by the supremum argument) |
| `theories/Analysis/ExtremeValue.v` | 100 | original (`continuous_on`; under `ExcludedMiddle`: `continuity_ab_bound`, `continuity_ab_maj`, `continuity_ab_min`) |
| `theories/Analysis/Rolle.v` | 156 | original (`deriv_local_max`, `deriv_local_min`, `deriv_locally_const`; `Rolle` under `ExcludedMiddle` through the extreme value theorem) |
| `theories/Analysis/MeanValue.v` | 104 | original (under `ExcludedMiddle`: `MVT` through Rolle and the chord, `derive_increasing_interv`, `null_derivative_loc`) |
| `theories/Analysis/ExpDerivative.v` | 111 | original (`(1 - h) (exp h - 1 - h) ≤ h * h` from `exp_ineq1_le` at `h` and `- h`; `derivable_pt_lim_exp` through `derivable_pt_lim_quadratic`, `continuity_exp`, `derivable_pt_lim_exp_comp`; Stdlib `Exp_prop` names, proof different: Stdlib differentiates the power series) |
| `theories/Analysis/LnDerivative.v` | 127 | original (`(1 + t) (t - ln (1 + t)) ≤ t * t` from `ln_le_sub1` at `1 + t` and `/ (1 + t)`; `derivable_pt_lim_ln` for `x > 0` at `t = k / x`, `continuity_ln`, `derivable_pt_lim_ln_comp`; Stdlib `Rpower` names, proof different: Stdlib inverts the derivative of `exp`) |
| `theories/Analysis/UniformContinuity.v` | 148 | original (`modulus_upto`, `uniform_continuity_ab`; `modulus_extend`, a modulus on [a, x] and a radius of continuity at `c` give one on [a, min b (c + d / 2)]; `Heine_cor2` under `ExcludedMiddle` by the supremum of the points with a modulus; Stdlib `Rtopology`, `RiemannInt` names, proof different: Stdlib uses compactness) |
| `theories/Analysis/DarbouxSums.v` | 141 | original (`lower_sum`, `upper_sum` inductive over a partition with any bounding constant per piece; `upper_sum_ge_const`, `upper_sum_split` exact at a point, `lower_le_upper` by induction on the lower sum) |
| `theories/Analysis/Integral.v` | 154 | original (`Riemann_integrable` as the Darboux criterion; `RiemannInt` by `completeness` on the lower sums, `RiemannInt_is_integral`, `RiemannInt_unique`, `RiemannInt_P_indep`, `RiemannInt_glb`, constants; Stdlib `RiemannInt` names, proof different: Stdlib uses step functions) |
| `theories/Analysis/IntegralContinuous.v` | 140 | original (`equal_pieces`, constants `f x ± e` at the left end of each piece; `continuity_implies_RiemannInt` under `ExcludedMiddle` through `Heine_cor2` and `archimedes`; Stdlib `RiemannInt` name, proof different) |
| `theories/Analysis/DarbouxAlgebra.v` | 144 | original (`lower_sum_mono`, `upper_sum_mono`, extensionality, `lower_sum_opp`, `upper_sum_opp`, non-negative scalars, concatenation, `lower_sum_split`) |
| `theories/Analysis/DarbouxPlus.v` | 70 | original (`lower_sum_shift`; `lower_sum_plus` over two partitions by splitting one at the points of the other; `upper_sum_plus` by negation) |
| `theories/Analysis/IntegralLinear.v` | 197 | original (`approx`, `squeezed`, `squeeze_integrable`, `RiemannInt_squeeze`; sums, scalars by sign, opposites, differences, `RiemannInt_le`, `RiemannInt_bounds`; Stdlib `RiemannInt_P10`, `P13`, `P19` statements, proof different) |
| `theories/Analysis/IntegralAdditive.v` | 113 | original (`squeezed_concat`, `Riemann_integrable_concat`, `split_pair`, `Riemann_integrable_sub_l`, `_sub_r`, `RiemannInt_Chasles`; Stdlib `RiemannInt_P22`, `P23`, `P24`, `P26` statements, proof different) |
| `theories/Analysis/IntegralDerivative.v` | 121 | original (`bounds_to_abs`, `interval_dist`, `integral_near_const`; `increments_integral`, `increment_bound` on both sides of `x`, `derivable_pt_lim_of_increments`) |
| `theories/Analysis/Primitive.v` | 116 | original (`RiemannInt_degenerate`; under `ExcludedMiddle` for `f` continuous everywhere, `primitive` with sign by `Rle_lt_dec`, `primitive_increment` by Chasles in three cases, `derivable_pt_lim_primitive`; Stdlib `primitive`, `RiemannInt_P9`, `P28` statements, proof different) |
| `theories/Analysis/FTC.v` | 122 | original (under `ExcludedMiddle`: `increment_ge_const`, `increment_le_const` by `derive_increasing_interv`, `lower_le_increment`, `upper_ge_increment`, `FTC_Riemann`, `RiemannInt_exp`; Stdlib `FTC_Riemann` statement, proof different) |
| `theories/Analysis/Improper.v` | 125 | original (`tail_close`, `is_improper_from`, `past`; `improper_from_unique`, `improper_from_plus`, `improper_from_scal`, `improper_from_le`) |
| `theories/Analysis/ImproperComparison.v` | 109 | original (`RiemannInt_grows`, `integral_le_improper`; under `ExcludedMiddle`, `improper_from_comparison` as the least upper bound of the integrals over [a, b], with `lub_approx`) |
| `theories/Analysis/ImproperLine.v` | 105 | original (`is_improper_to`, `is_improper` as a joint limit; `improper_unique`, `integrable_around`, `improper_of_halves` by Chasles) |
| `theories/Analysis/ImproperExp.v` | 109 | original (`exp_decay`, its derivative and primitive; under `ExcludedMiddle`, `RiemannInt_exp_decay` by `FTC_Riemann`, `exp_decay_small`, `improper_exp_decay`) |
| `theories/Analysis/IntermediateValue.v` | 137 | original (`ivt_zero` by the least upper bound of the points where `f ≤ 0`, `ivt_value`, `ivt_value_rev`; no `ExcludedMiddle`) |
| `theories/Analysis/MonotoneInverse.v` | 175 | original (`strict_incr_on`, order reflection and injectivity; `finv` through `ivt_value` after clamping, `f_finv`, `finv_f`, `finv_incr`, `finv_continuous` at interior points by a bracket) |
| `theories/Analysis/IntegrationRules.v` | 123 | original (under `ExcludedMiddle`: `RiemannInt_by_parts` by the product rule and `FTC_Riemann`, its form for continuous derivatives; `RiemannInt_substitution` by the chain rule into the oriented `primitive`, and over `[phi a, phi b]`) |
| `theories/Analysis/TaylorPoly.v` | 132 | original (`Rfact` from the kernel's `factorial`, `derivs_upto`, `taylor_term`, `taylor`, `taylor_centre`, `derivable_pt_lim_pow_sub`, `derivable_pt_lim_taylor`: the derivative in the centre telescopes to `D (S n) t (x - t)^n / n!`) |
| `theories/Analysis/Taylor.v` | 119 | original (under `ExcludedMiddle`: `taylor_K`, `taylor_aux` and its derivative, `taylor_lagrange` by Rolle on the auxiliary function, for `a < x`) |
| `theories/Analysis/AbsoluteSeries.v` | 149 | original (`cv_cauchy`; `block_sum` and `sum_f_R0_block`, `Rabs_sum_range_le`, `partial_sums_dist_le`; the comparison test `sum_cv_compare` through the Cauchy criterion, `sum_cv_abs`, `sum_abs_le`; the geometric series absolutely) |
| `theories/Analysis/RatioTest.v` | 146 | original (`sum_term_le`; `ratio_geometric_bound` with `ratio_const` covering the first terms, `ratio_cauchy`, `ratio_test_bound`; the limit form `ratio_test` with `k = (L + 1) / 2`) |
| `theories/Analysis/Radius.v` | 118 | original (`ps_bounded`, `radius_set`; Abel's lemma `abel_lemma`, `abel_cv`; `ps_cv_bounded`; `is_radius`, `radius_exists` by completeness, `radius_outside`, `radius_inside` under `ExcludedMiddle`) |
| `theories/Analysis/CauchyProduct.v` | 160 | original (`cauchy_coef`, `cauchy_reindex`, `cauchy_defect_sum`, `cauchy_defect_cv` by a split at an index, Mertens' `cauchy_product`) |
| `theories/Analysis/UniformConvergence.v` | 118 | original (`cvu` on `[lo, hi]`, `cvu_pointwise`, `cvu_continuity` at interior points, `sum_le_limit`, `tail_bound`, the Weierstrass M-test `weierstrass_m`) |
| `theories/Analysis/UniformDerivative.v` | 158 | original (under `ExcludedMiddle`: `increment_bound` by the mean value theorem, `quotient`, `derivable_pt_lim_cvu` without continuity of the derivatives) |
| `theories/Analysis/PowerSeriesTerms.v` | 133 | original (`ps_partial`, `ps_deriv`, `dpow`, `derivable_pt_lim_ps_partial`; `sum_n_geometric` by the ratio test; `pow_inv`, `coef_bound`, `term_bound`, `deriv_term_bound`) |
| `theories/Analysis/PowerSeries.v` | 122 | original (`ps_rho`, `ps_continuity` by the M-test and Abel's lemma, `ps_deriv_cv`, `ps_derivative` under `ExcludedMiddle` through `derivable_pt_lim_cvu`) |
| `theories/Analysis/ExpSeries.v` | 108 | original (`exp_coef`, `exp_term`, `exp_term_S`; `exp_bounded` by the ratio test at every radius; `exps` and `exps_sum` by Abel's lemma, `exps_abs`, `exps_0`) |
| `theories/Analysis/ExpBinomial.v` | 108 | original (`INR_add`, `INR_split`; `exp_cc` and the recursion `exp_cc_rec`; `exp_cauchy_coef`, the binomial theorem divided by `n!`, without binomial coefficients) |
| `theories/Analysis/ExpModel.v` | 127 | original (`exps_plus` by Mertens' theorem, `exps_nonneg`, `exp_pair`, `exp_partial_pairs`, `Un_cv_subseq`, `exps_ineq1_le`; the record `ExpModel` of the four `Analysis/Exp` axioms and `exp_series_model`) |
| `theories/Analysis/LnModel.v` | 139 | original (`exps_mult_opp`, `exps_pos`, `exps_opp`, `exps_increasing`, `exps_inj`, `exps_continuity`; `exps_upper`, `exps_lower`, `ln_spec` by the intermediate value theorem, `lns`, `exps_lns`, `lns_exps`; the record `LnModel` of the two `Analysis/Ln` axioms and `ln_series_model`) |
| `theories/Analysis/ParamCover.v` | 93 | original (`radius_upto`, `tube_upto`, `tube_cover`: the tube lemma on [a, b] by the supremum argument of `IntervalCover`) |
| `theories/Analysis/ParamContinuity.v` | 181 | original (`cont2_at`, `box_close`, `slice_uniform`, `uniform_continuity_rect`, `Heine_rect`, `Riemann_integrable_minus`, `RiemannInt_abs_bound`, `param_continuity`) |
| `theories/Analysis/ParamDerivative.v` | 126 | original (`slice_quotient`, `integral_quotient`, `param_derivative`: Leibniz's rule) |
| `theories/Analysis/LipschitzIntegrable.v` | 74 | original (`uniform_continuity_integrable`, `lipschitz_on`, `lipschitz_uniform`, `lipschitz_integrable`) |
| `theories/Analysis/Pi.v` | 162 | original (`atan_density`, its Lipschitz bound on [0, 1], `atan_density_integrable`, `pi`, `RiemannInt_atan_density`, `pi_bounds`, `pi_pos`, `inv_dist_le`, `continuity_atan_density`) |
| `theories/Analysis/JointContinuity.v` | 130 | original (`near2`, `near2_mono`, `near2_and`, `cont2_const`, `cont2_fst`, `cont2_snd`, `cont2_plus`, `cont2_bounded`, `cont2_mult`, `cont2_scal`, `cont2_comp`, `cont2_opp`) |
| `theories/Analysis/GaussianDerivative.v` | 188 | original; outline from K. Conrad, "The Gaussian integral" (`gauss`, `gauss_param`, `gauss_dt`, `derivable_gauss_param`, `cont2_gauss_dt`, `RiemannInt_ext`, `gauss_G`, `gauss_B`, `RiemannInt_gauss_dt`, `derivable_gauss_B`, `derivable_gauss_sum`) |
| `theories/Analysis/Gaussian.v` | 205 | original; outline from K. Conrad, "The Gaussian integral" (`gauss_sum_const`, `gauss_B_bounds`, `gauss_G_nonneg`, `gauss_half`, `dist_sq_bound`, `gauss_G_limit`, `improper_gauss_from`, `RiemannInt_gauss_neg`, `improper_gauss_to`, `gaussian_integral`) |
| `theories/Probability/FiniteSpace.v` | 172 | original (`sum_fin_scal`, `sum_fin_le`, `sum_fin_const`, `fsum_scal`, `fsum_le`, `fsum_nonneg`; `FinProbSpace`, `event`, `prob`, `ev_not`, `ev_and`, `ev_or`, `prob_nonneg`, `prob_full`, `prob_empty`, `prob_le_1`, `prob_mono`, `prob_or_and`, `prob_disjoint`, `prob_not`, `uniform_space`) |
| `theories/Probability/Conditional.v` | 107 | original (`prob_ext`, `prob_split`, `prob_and_comm`, `cond_prob`, `cond_prob_mult`, `total_probability`, `bayes`, `independent`, `independent_sym`, `independent_cond`, `independent_not`) |
| `theories/Probability/Expectation.v` | 99 | original (`random_variable`, `expect`, `expect_plus`, `expect_scal`, `expect_const`, `expect_le`, `expect_nonneg`, `indicator`, `expect_indicator`, `pmf_space`, `expect_pmf_space`) |
| `theories/Probability/Markov.v` | 96 | original (`variance`, `variance_nonneg`, `ev_ge`, `le_div_of_mult`, `markov`, `sqr_le_of_abs`, `chebyshev`) |
| `theories/Probability/BinomialMoments.v` | 184 | original (`binp`, `binp_support`, `bin_expect`, `bin_expect_ext`, `bin_expect_plus`, `bin_expect_scal`, `bin_expect_succ`, `bin_total`, `bin_mean`, `bin_second`, `bin_variance`, `binp_nonneg`, `binp_sum`, `binomial_space`, `expect_binomial_space`) |
| `theories/Probability/WeakLaw.v` | 76 | original (`trials`, `proportion`, `proportion_mean`, `proportion_variance`, `weak_law`) |
| `theories/Analysis/IntegralPiecewise.v` | 175 | original (`squeezed_zero_open`: a function vanishing on an open interval integrates to zero over its closure; `squeezed_degenerate`, `squeezed_agree_open`, `Riemann_integrable_agree_open`, `RiemannInt_agree_open`) |
| `theories/Analysis/ExpPolyDecay.v` | 113 | original (`exp_nat_mult`, `exp_ge_pow`, `decay_rate`, `poly_exp_bound`, `poly_exp_decay`, `poly_plus_exp_decay`) |
| `theories/Analysis/ImproperPiecewise.v` | 172 | original (`zero_integrable`, `RiemannInt_zero_open`, `improper_to_unique`, `improper_to_zero`, `improper_to_shift`, `improper_from_agree`, `improper_from_vanish`, `improper_from_primitive`, `improper_compact`, `improper_compact_primitive`) |
| `theories/Probability/Density.v` | 112 | original (`Density`, `is_cdf`, `cdf_unique`, `cdf_increment`, `cdf_mono`, `is_expectation`, `expectation_unique`, `is_mean`, `is_variance`, `variance_unique`) |
| `theories/Probability/UniformDensity.v` | 205 | original (`unif`, `unif_total`, `uniform`, `unif_cdf`, `uniform_cdf`, `uniform_mean`, `uniform_variance`) |
| `theories/Probability/ExponentialDensity.v` | 183 | original (`expo`, `expo_total`, `exponential`, `expo_cdf`, `exponential_cdf`, `decay_lim`, `moment_from`, `exponential_mean`, `exponential_variance`) |
| `theories/Analysis/ImproperAlgebra.v` | 106 | original (`improper_ext`, `improper_plus`, `improper_scal`, `improper_le`: the whole-line counterparts of `Analysis/Improper`'s lemmas) |
| `theories/Probability/DiffEntropy.v` | 118 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only (`xlogx`, `xlogx_nonpos`, `xlogx_pos`, `is_diff_entropy`, `diff_entropy_unique`, `uniform_entropy`, `expo_entropy_integrand`, `exponential_entropy`) |
| `theories/Analysis/ImproperSubstitution.v` | 150 | original (`vanishes`, `vanishes_ext`, `vanishes_scal`, `Rabs_affine_ge`, `vanishes_affine`, `derivable_affine`, `affine_le`, `affine_ge`, `improper_affine` by `RiemannInt_substitution_le`, `improper_derivative_vanishing`) |
| `theories/Analysis/GaussianTail.v` | 85 | original (`gauss_pos`, `gauss_mul_le`, `abs_gauss_bound`, `abs_gauss_tail`, `id_gauss_vanishes`, `gauss_vanishes`) |
| `theories/Probability/NormalDensity.v` | 178 | original (`normal_scale`, `normal`, `normal_formula`, `normal_total` from `gaussian_integral`, `normal_density`, `derivable_normal`, `normal_tail_vanishes`, `normal_moment_vanishes`, `normal_mean`, `normal_variance`) |
| `theories/Probability/NormalEntropy.v` | 71 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statement only (`normal_entropy_integrand`, `normal_entropy_value`, `normal_entropy`) |
| `theories/Probability/DensityKL.v` | 125 | original; Cover and Thomas, *Elements of Information Theory*, chapter 8, statements only (`kl_integrand`, `is_kl`, `kl_unique`, `kl_self`, `kl_integrand_ge`, `kl_nonneg`, `exponential_kl_integrand`, `exponential_kl`) |
| `theories/Reals/Ring.v` | 180 | original (axiom-free since 2026-10-17: `Req` by decidable cases) |
| `theories/Algebra/OrbitStabiliser.v` | 123 | original (orbits an equivalence relation, `stabiliser` a subgroup, `orbit_stabiliser` the equivalence from the cosets of the stabiliser onto the orbit, `orbit_stabiliser_card` by Lagrange; shapes from Mathlib `MulAction.orbitEquivQuotientStabilizer`, `MulAction.card_orbit_mul_card_stabilizer_eq_card_group`) |
| `theories/Algebra/SymmetricGroup.v` | 172 | original (`perm`, `isgroup_perm`, `symmetric_group` under Funext; `swap` on a type with decidable paths, `swap_invol`, `swap_comm`, `swap_self`, `swap_mul_self`, `swap_conj`; shapes from Mathlib `Equiv.Perm`, `Equiv.swap`) |
| `theories/Algebra/Transpositions.v` | 110 | original (`transpose_last_with_swap`, `perm_extend` a homomorphism sending transpositions to transpositions, `transpositions_generate` by the kernel's `fin_equiv_hfiber`; shape from Mathlib `Equiv.Perm.closure_isSwap`) |
| `theories/Algebra/PairSums.v` | 176 | original (`nat_ltb` and its order laws, `fin_to_nat_bound`, `fin_to_nat_inj`, `sum_fin_zero`, `sum_fin_plus`, `sum_fin_swap`, `fold_pairs` in the two-element group) |
| `theories/Algebra/Sign.v` | 212 | original (`inversion`, `sign` the parity of inversions, `sign_compose`, `isgrouphom_sign`, `sign_last_two`, `sign_swap`; shapes from Mathlib `Equiv.Perm.sign`, `sign_mul`, `sign_swap`) |
| `theories/Algebra/NormalClosure.v` | 89 | original (`conjugate` an inductive family, `normal_closure` the subgroup generated by the conjugates, `isnormal_normal_closure`, `normal_closure_rec` into every normal subgroup containing the family, `normal_closure_vanish`; shapes from Mathlib `Subgroup.normalClosure`, `Subgroup.normalClosure_normal`, `Subgroup.normalClosure_le_normal`) |
| `theories/Algebra/CRingNormal.v` | 126 | original (`cexpr` commutative ring expressions over numbered variables, `to_poly` expansion into signed monomials, `cnormalize` by sorting monomials and terms and cancelling opposite neighbours; the shape of Rocq Stdlib `ring`'s Ring_polynom, nothing copied) |
| `theories/Algebra/CRingTactic.v` | 249 | original (`cdenote` in a commutative ring, `cnormalize_sound`, `cnorm_sound`, and the reflective `cring_paths` tactic proving ring identities without a decidable or Prop-valued equality; the method of Rocq Stdlib `ring`, nothing copied) |
| `theories/Algebra/FreeModuleRec.v` | 85 | original (`fvec_rec` the homomorphism from the free module of rank `n` given by `n` elements, `fvec_rec_basis`, `fvec_rec_unique`, `fvec_hom_ext`; shapes from Mathlib `Basis.constr`, `Basis.constr_basis`, `Basis.ext`) |
| `theories/Algebra/PolyList.v` | 111 | original (`coeff`, `padd`, `pneg`, `pscale`, `pshift`, the Horner product `pmul` on coefficient lists, and their coefficients; shapes from Mathlib `Polynomial.coeff_add`, `coeff_neg`, `coeff_smul`) |
| `theories/Algebra/PolyCongruence.v` | 96 | original (`peq` equality of coefficients, a congruence for sums, negatives, scalars, shifts and Horner products in each argument; shape from Mathlib `Polynomial.ext_iff`) |
| `theories/Algebra/Polynomial.v` | 175 | original (`poly` the set quotient of coefficient lists by `peq`, its operations, `isleftmodule_poly`, `pcoeff`, `poly_path`, `const`, `var`, the Horner identity; shapes from Mathlib `Polynomial`, `Polynomial.C`, `Polynomial.X`) |
| `theories/Algebra/PolyRing.v` | 157 | original (`iscommutativering_poly` by induction on lists through the Horner identity, `poly_ring`, `isringhom_const`, `const_mult`, `var_mult`, `horner_var`; shapes from Mathlib `Polynomial.commRing`, `Polynomial.C_mul'`, `Polynomial.X_mul`) |
| `theories/Algebra/PolyEval.v` | 126 | original (`leval` by Horner's rule, `peval` along a ring homomorphism, `isringhom_peval`, `peval_const`, `peval_var`, `peval_unique`, `eval`; shapes from Mathlib `Polynomial.eval₂`, `Polynomial.eval₂RingHom`, `Polynomial.ringHom_ext`) |
| `theories/Algebra/PolyDegree.v` | 131 | original (`deg_lt` degree bounds as vanishing coefficients, closure under sums, scalars, shifts, `deg_bound`, `pcoeff_mult_top`, `IsMonicDeg`, `pcoeff_mult_monic`; shapes from Mathlib `Polynomial.degree_lt_iff_coeff_zero`, `Polynomial.Monic`, `Polynomial.coeff_mul_degree_add_degree`) |
| `theories/Algebra/PolyDivision.v` | 143 | original (`monic_mult_vanish`, `division_unique`, `ishprop_division`, `division` for every polynomial by a monic one, `pdiv`, `pmod`, `pdiv_pmod`, `deg_lt_pmod`; shapes from Mathlib `Polynomial.divByMonic`, `Polynomial.modByMonic`, `Polynomial.div_modByMonic_unique`) |
| `theories/Algebra/FinQuotient.v` | 145 | original (`fin_join`, `fin_class`, `fin_quotient_ind_hprop`, `fin_quotient_lift`, `fin_quotient_rec` with its computation rule, `fin_merely_choice`: families of classes on `Fin n` by induction on `n`, without choice or Univalence; the shape of Coq-HoTT `Classes.theory.ua_quotient_algebra` `quotient_ind_prop_family_prod` and `Spaces.Finite.Finite` `finite_choice`) |
| `theories/Algebra/Divisibility.v` | 128 | original (divisibility as the principal-ideal predicate `multiples_of` of `IdealGenerated`, no second definition: `multiples_of_trans`, zero and one, multiples, `multiples_of_plus`, `multiples_of_neg_iff`, `multiples_of_plus_cancel_l`, `multiples_of_neg_l`, `multiples_of_zero_l`, `multiples_of_ringhom`; statement list from Stdlib `Znumtheory`, generalised to a commutative ring) |
| `theories/NumberTheory/IntAbs.v` | 108 | original (`int_abs : Int -> nat`, `int_abs_spec`, `int_abs_unit` with `int_abs_unit_mul`, `int_abs_eq` up to sign, `int_abs_mul`, `int_abs_nonneg`, `int_abs_pos`; statement list from Stdlib `Z.abs_nat`, `Zabs2Nat`) |
| `theories/NumberTheory/IntDivides.v` | 102 | original (`multiples_of_iff_nat`: integer divisibility is the kernel's `NatDivides` on absolute values; `decidable_multiples_of_int` by computation, `multiples_of_antisym_int`, `multiples_of_int_abs_le`, `multiples_of_one_r_int`; statement list from Stdlib `Zdivide_dec`, `Zdivide_antisym`, `Zdivide_bounds`) |
| `theories/NumberTheory/IntGcd.v` | 108 | original (`int_gcd` the kernel's `nat_gcd` of absolute values; `int_gcd_divides_l`, `int_gcd_divides_r`, `multiples_of_gcd`, commutativity, associativity, signs, zero and one, `int_gcd_zero_iff`, `int_gcd_unique`; statement list from Stdlib `Zis_gcd`, `Z.gcd_*`) |
| `theories/NumberTheory/IntBezout.v` | 127 | original (`int_bezout` from the kernel's `nat_bezout`, computing; `int_coprime`, `int_coprime_iff_bezout`, Gauss's lemma `int_gauss`, `int_coprime_mult_divides`; statement list from Stdlib `Zis_gcd_bezout`, `rel_prime_bezout`, `Gauss`, `rel_prime_mult`) |
| `theories/Combinatorics/PermutationCons.v` | 59 | original (`list_select` the other elements of a member, `perm_select` a list a permutation of the member followed by them, computing; statement from Stdlib `Permutation_cons_app` with `in_split`) |
| `theories/NumberTheory/PrimeDivides.v` | 89 | original (`prime_not_divides_one`, `prime_divides_prime`, Euclid's lemma for list products `prime_divides_list_prod`, `int_prime_divides_mult`, `int_coprime_prime`; statement list from Stdlib `prime_mult`, `prime_rel_prime`, `rel_prime_prime`, `prime_div_prime`) |
| `theories/NumberTheory/InfinitePrimes.v` | 47 | original (`prime_gt` a prime above every natural by a prime divisor of `n! + 1`, computing; `primes_unbounded`; Euclid, Elements IX.20) |
| `theories/NumberTheory/PrimeFactorization.v` | 81 | original (`prime_factorization_list` the kernel's existence over `list_prod`, `prime_list_prod_one`, `prime_factorization_unique` up to `Permutation`, axiom-free) |
| `theories/NumberTheory/IntMod.v` | 165 | original (`zmod n` the quotient ring by `multiples_of n`, with its operations named on `zmod n` for inference; `zmod_eqb` a Boolean test descended by `Quotient_rec2`; `zmod_path_iff` and `zmod_zero_iff` without Univalence; `decidablepaths_zmod`; shapes from Mathlib `ZMod.intCast_eq_intCast_iff_dvd_sub`) |
| `theories/NumberTheory/IntModUnits.v` | 73 | original (`cring_inverse_unique`, `zmod_bezout_inverse`, `zmod_unit_iff_coprime`; shape from Mathlib `ZMod.isUnit_iff_coprime`) |
| `theories/NumberTheory/IntModField.v` | 101 | original (`zmod_inv_rep` by Bézout, `inv_zmod` well defined on classes, `isdecfield_zmod` for a prime modulus, `isfield_zmod` under Funext for the apartness `x <> y`; inverses compute) |
| `theories/Algebra/FiniteAbelianPower.v` | 76 | original (`sum_fin_const_npow`, `translate_equiv`, `abgroup_pow_card`: in a finite abelian group `x ^ |G| = e`, by comparing the product of an enumeration with the product of its translates; statement from Mathlib `pow_card_eq_one`) |
| `theories/NumberTheory/IntResidue.v` | 110 | original (`int_abs_sub_lt`, `nat_residue_unique`, `nat_residue_spec`, `int_residue` computing, `int_residue_lt`, `int_residue_spec`, `int_residue_unique`; statement list from Stdlib `Z.mod_pos_bound`, `Z.mod_unique`) |
| `theories/NumberTheory/IntModFinite.v` | 107 | original (`zmod_residue` descended to classes, `equiv_zmod_finnat`, `equiv_fin_zmod`, `finite_zmod` with `fcard_zmod` by computation, `zmod_unit` a proposition, `decidable_zmod_unit`, `finite_zmod_units`; statement list from Mathlib `ZMod.card`) |
| `theories/NumberTheory/Totient.v` | 102 | original (`totient` by counting, computing; `fcard_zmod_units`, `sum_fin_indicator_pos`, `totient_pred_prime`, `totient_prime`; statement list from Mathlib `Nat.totient`, `ZMod.card_units_eq_totient`, `Nat.totient_prime`) |
| `theories/NumberTheory/Euler.v` | 116 | original (`isabgroup_units` the units of `zmod n`, `units_npow_pr1`, `zmod_class_npow`, `euler_zmod`, `euler`, `fermat`, `fermat_little`; statement list from Mathlib `ZMod.pow_totient`, `ZMod.pow_card_sub_one_eq_one`) |
| `theories/Combinatorics/ListNoDup.v` | 72 | original (`list_nodup`, `perm_nodup`, `nodup_select`, `inlist_select`, `length_select`; statement list from Stdlib `NoDup`, `Permutation_NoDup`) |
| `theories/Algebra/InversePairs.v` | 92 | original (`IsInverseOn`, `IsInverseClosed`, `IsFixedPointFree`, `inverse_pairs_step`, `inverse_pairs_prod`: a list without repetition closed under a fixed-point-free involutive inverse has product one; Gauss, Disquisitiones art. 77) |
| `theories/NumberTheory/WilsonResidues.v` | 124 | original (`residues` the classes of `m, ..., 1`, `residues_prod` the class of `m!`, `zmod_class_nonzero`, `inlist_residues`, `residues_inlist`, `residues_nonzero`, `residues_full`, `residues_nodup`; the product computes) |
| `theories/NumberTheory/Wilson.v` | 172 | original (`zmod_inv_unique`, `zmod_inv_inv`, `zmod_square_one` by Euclid's lemma, `zmod_pairs_rest`, `wilson_zmod`, `wilson`; statement from Mathlib `ZMod.wilsons_lemma`) |
| `theories/NumberTheory/IntCRT.v` | 94 | original, section 9's `ChineseRemainder` specialised (`int_ideal_coprime`, `int_crt_solution` the Bézout combination, `int_crt_solution_l`, `int_crt_solution_r`, `int_chinese_remainder`, `int_chinese_remainder_unique`; the solution computes; statement list from Stdlib `ZArith.Znumtheory`, Mathlib `Int.chineseRemainder`) |
| `theories/NumberTheory/IntModCRT.v` | 105 | original (`zmod_crt_map`, `isringhom_zmod_crt_map`, `zmod_crt_inv` by least residues, `zmod_crt_inv_map`, `zmod_crt_map_inv`, `zmod_crt_equiv`, `isringhom_zmod_crt_inv`; no Univalence; the inverse computes; statement from Mathlib `ZMod.chineseRemainder`) |
| `theories/LinearAlgebra/VectorSpace.v` | 170 | original over section 9's `FreeModuleRec` (`span` the image of `fvec_rec`, `issubmodule_span`, `span_in`, `submodule_sum_fin`, `span_least`, `lin_indep`, `fvec_rec_fbasis`, `span_fbasis`, `lin_indep_fbasis`, `scalar_cancel`, `scalar_inj`, `lin_indep_single` over a decidable field, `matrix_col`, `matrix_apply_columns`, `image_matrix_apply`; statement list from Mathlib `Submodule.span`, `LinearIndependent`, `Pi.basisFun`, `Matrix.mulVec`) |
| `theories/LinearAlgebra/LinearMap.v` | 153 | original over section 9's `MatrixRing` (`ishprop_ismodulehom`, `modulehom_injective`, `lin_indep_injective`, `matrix_of_hom_compose`, `matrix_of_hom_ext`, `equiv_matrix_hom`, `matrix_inverse`, `isequiv_matrix_apply`, `matrix_inverse_of_equiv`, `matrix_invertible_iff`; statement list from Mathlib `LinearMap.toMatrix'`, `Matrix.toLin'_mul`, `LinearMap.ker_eq_bot`) |
| `theories/LinearAlgebra/ClearColumn.v` | 127 | original over section 11's `LinearMap` (`matrix_mult_of_hom`, `matrix_inverse_mult`, `clear_map`, `clear_matrix`, `clear_matrix_inverse` when the pivot row's own multiple is zero, `clear_matrix_mult`; the clearing step of UniMath `gauss_clear_column` done by one matrix) |
| `theories/LinearAlgebra/Solutions.v` | 91 | original over section 11's `LinearMap` and `RowSwitch` (`solutions`, `kernel`, `matrix_apply_minus`, `equiv_solutions_kernel`, `contr_solutions_invertible`, `equiv_solutions_mult`; statement shapes from Mathlib `Matrix.mulVec`, `LinearMap.ker`) |
| `theories/LinearAlgebra/LinearSystem.v` | 223 | original over section 11's `Echelon` and `Elimination` (`search_fin`, `leading_last_dec`, `pivoted_init_nolast`, `pivoted_init_last`, `pivoted_solvable` by induction on columns peeling the last, `pivoted_unsolvable`, `solutions_dec` computing, checked over the two-element field) |
| `theories/LinearAlgebra/PermSum.v` | 177 | original over section 9's `Sign` and section 4's `FiniteSum`; statement shapes from Mathlib `Finset.prod_equiv`, `Finset.sum_eq_single`, `Equiv.Perm.sign_mul` |
| `theories/LinearAlgebra/Determinant.v` | 222 | original, the Leibniz formula as an `fsum` over the kernel's `finite_aut`; statement shapes from Mathlib `Matrix.det_apply`, `det_one`, `det_transpose`, `det_updateRow_add`, `det_zero_of_row_eq`, `det_permute` |
| `theories/Combinatorics/FinInjective.v` | 114 | original over the kernel's `fin_transpose_last_with` and `unfunctor_sum_l`; statement shape from Mathlib `Finite.injective_iff_bijective` |
| `theories/LinearAlgebra/FunSum.v` | 195 | original over section 4's `FiniteSum`; statement shapes from Mathlib `Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Finset.sum_comm`, `Finset.prod_univ_sum` |
| `theories/LinearAlgebra/DetMult.v` | 121 | original; statement shapes from Mathlib `Matrix.det_permute`, `Matrix.det_mul`; over any commutative ring |
