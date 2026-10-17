# Source ledger

Where every file in `theories/` came from. One section per source; one
row per file. Line counts are `wc -l` on 2026-10-16. Port kind:
`mechanical` (imports and tactic names changed only), `adapted` (same
proof shape with new helper lemmas), `reproved` (different proof),
`original` (no upstream proof).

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
| P163 (bf-trans) | `theories/StatsBook/BfTrans.v` | 21 | 20 | mechanical |
| P119 (cov-corr) | `theories/StatsBook/CovCorr.v` | 19 | 17 | mechanical |
| P158 (cov-ind) | `theories/StatsBook/CovInd.v` | 15 | 21 | mechanical |
| P118 (cov-mean) | `theories/StatsBook/CovMean.v` | 21 | 23 | mechanical |
| P353 (cov-symm) | `theories/StatsBook/CovSymm.v` | 14 | 16 | mechanical |
| P352 (cov-var) | `theories/StatsBook/CovVar.v` | 14 | 16 | mechanical |
| P53 (mean-lin) | `theories/StatsBook/MeanLin.v` | 25 | 23 | mechanical |
| P55 (mean-mult) | `theories/StatsBook/MeanMult.v` | 26 | 70 | mechanical |
| P52 (mean-nonneg) | `theories/StatsBook/MeanNonneg.v` | 15 | 17 | mechanical |
| P167 (momcent-1st) | `theories/StatsBook/MomcentFirst.v` | 13 | 15 | mechanical |
| P171 (momraw-1st) | `theories/StatsBook/MomrawFirst.v` | 17 | 19 | mechanical |
| P247 (prob-add) | `theories/StatsBook/ProbAdd.v` | 15 | 34 | mechanical |
| P245 (prob-comp) | `theories/StatsBook/ProbComp.v` | 13 | 34 | adapted |
| P244 (prob-emp) | `theories/StatsBook/ProbEmp.v` | 15 | 27 | mechanical |
| P242 (prob-exc) | `theories/StatsBook/ProbExc.v` | 15 | 27 | mechanical |
| P249 (prob-exh) | `theories/StatsBook/ProbExh.v` | 21 | 23 | mechanical |
| P319 (prob-exh2) | `theories/StatsBook/ProbExh2.v` | 14 | 16 | mechanical |
| P241 (prob-ind) | `theories/StatsBook/ProbInd.v` | 25 | 29 | adapted |
| P246 (prob-range) | `theories/StatsBook/ProbRange.v` | 16 | 23 | adapted |
| P248 (prob-tot) | `theories/StatsBook/ProbTot.v` | 14 | 16 | mechanical |
| (shared library) | `theories/StatsBook/StatsLibCov.v` | 16 | 18 | mechanical |
| P130 (var-add) | `theories/StatsBook/VarAdd.v` | 17 | 19 | adapted |
| P124 (var-const) | `theories/StatsBook/VarConst.v` | 14 | 16 | mechanical |
| P126 (var-inv) | `theories/StatsBook/VarInv.v` | 14 | 16 | mechanical |
| P104 (var-mean) | `theories/StatsBook/VarMean.v` | 20 | 24 | mechanical |
| P127 (var-scal) | `theories/StatsBook/VarScal.v` | 14 | 15 | mechanical |
| P128 (var-sum) | `theories/StatsBook/VarSum.v` | 15 | 17 | mechanical |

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
| UniMath.Combinatorics.Equivalence_Relations | `theories/Combinatorics/EquivRelClosure.v` | 35 | 68 | reproved |
| UniMath.Combinatorics.GraphPaths | `theories/Combinatorics/GraphPaths.v` | 79 | 109 | reproved |
| UniMath.Combinatorics.Maybe | `theories/Combinatorics/Maybe.v` | 43 | 73 | mechanical |
| UniMath.Combinatorics.DecSet | `theories/Combinatorics/DecSet.v` | 18 | 41 | adapted (record over DecidablePaths; Bool instance added) |
| UniMath.Combinatorics.BoundedSearch | `theories/Combinatorics/BoundedSearch.v` | 124 | 105 | adapted (minimality truncated, no Funext; Coq-HoTT has its own port, HoTT.Misc.BoundedSearch) |
| UniMath.OrderTheory.DCPOs.Core.Basics | `theories/OrderTheory/DCPOs.v` | 413 | 218 | reproved (the type of lubs is a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.DirectedSets | `theories/OrderTheory/DirectedSets.v` | 310 | 200 | reproved (directed sets are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.WayBelow | `theories/OrderTheory/WayBelow.v` | 194 | 129 | mechanical |
| UniMath.OrderTheory.Lattice.Lattice | `theories/OrderTheory/Lattice.v` | 1612 | 226 | reproved (partial: core laws, derived order, dual lattice) |
| UniMath.OrderTheory.Lattice.Bounded | `theories/OrderTheory/BoundedLattice.v` | 55 | 111 | adapted (record instead of sigma; Bool instance added) |
| UniMath.OrderTheory.Lattice.Lattice (`hProp_lattice`) and Lattice.Bounded (`hProp_bounded_lattice`) | `theories/OrderTheory/HPropLattice.v` | 55 | 123 | reproved (under Univalence) |
| UniMath.OrderTheory.Lattice.Complement | `theories/OrderTheory/Complement.v` | 35 | 83 | mechanical |
| UniMath.OrderTheory.Lattice.Distributive | `theories/OrderTheory/DistributiveLattice.v` | 109 | 127 | adapted (dual laws proved directly) |
| UniMath.OrderTheory.Lattice.Boolean | `theories/OrderTheory/BooleanAlgebra.v` | 83 | 99 | adapted (double complement added; the aborted Heyting lemma is proved in Heyting.v) |
| UniMath.OrderTheory.Preorders | `theories/OrderTheory/Preorders.v` | 132 | 136 | reproved (downward closed subtypes are a record, not a sigma type) |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 1-3) | `theories/OrderTheory/ScottContinuous.v` | 619 | 188 | adapted (is_monotone defined here; structure-identity, Scott-topology and apartness sections not ported) |
| UniMath.OrderTheory.DCPOs.Core.ScottContinuous (sections 5-7) | `theories/OrderTheory/ScottContinuousMaps.v` | 619 | 172 | adapted (record instead of sigma) |
| UniMath.OrderTheory.DCPOs.Examples.Unit | `theories/OrderTheory/UnitDCPO.v` | 149 | 127 | mechanical |
| UniMath.OrderTheory.DCPOs.Examples.Propositions | `theories/OrderTheory/HPropDCPO.v` | 82 | 92 | mechanical (under Univalence) |
| UniMath.OrderTheory.DCPOs.Examples.SubDCPO | `theories/OrderTheory/SubDCPO.v` | 132 | 159 | adapted (reuses sub_rel from Preorders; section 3, the DCPO transported along an equivalence of carriers, is original) |
| UniMath.OrderTheory.DCPOs.Examples.Fixpoints | `theories/OrderTheory/FixpointDCPO.v` | 60 | 55 | mechanical |
| UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (sections 1-2) | `theories/OrderTheory/LeastFixpoint.v` | 251 | 88 | mechanical (section 3 needs the unported exponentials of DCPOs) |
| UniMath.OrderTheory.Lattice.Heyting | `theories/OrderTheory/Heyting.v` | 30 | 148 | adapted (uniqueness, Bool and Boolean-algebra exponentials added) |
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
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 1-5) | `theories/OrderTheory/DCPOBasis.v` | 620 | 232 | adapted (basis data carries a small copy of way-below, after de Jong, in place of upstream's unchecked universes) |
| UniMath.OrderTheory.DCPOs.Basis.Basis (sections 6-8) | `theories/OrderTheory/DCPOBasisMaps.v` | 620 | 153 | adapted (transitivity chains replace rewriting along suprema) |
| UniMath.OrderTheory.DCPOs.Basis.Algebraic | `theories/OrderTheory/AlgebraicDCPO.v` | 250 | 165 | adapted (as ContinuousDCPO: the compact family one universe up) |
| UniMath.OrderTheory.DCPOs.Basis.CompactBasis | `theories/OrderTheory/CompactBasis.v` | 420 | 205 | adapted (record; the order is the small copy of way-below) |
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
| UniMath.OrderTheory.Posets.Basics | `theories/OrderTheory/PartialOrder.v` | 203 | 164 | adapted (record on any type; set-ness derived) |
| UniMath.OrderTheory.Posets.MonotoneFunctions (sections 1-3) | `theories/OrderTheory/MonotoneMaps.v` | 355 | 186 | adapted (record; preorder structures shown to be propositions for the equality of orders) |
| UniMath.OrderTheory.Posets.MonotoneFunctions (section 4) | `theories/OrderTheory/MonotoneMapOrder.v` | 355 | 80 | mechanical |
| UniMath.OrderTheory.Posets.PointedPosets (sections 1-5) | `theories/OrderTheory/PointedPartialOrder.v` | 529 | 192 | adapted (records) |
| UniMath.OrderTheory.Posets.PointedPosets (sections 6-8) | `theories/OrderTheory/PointedPartialOrderMaps.v` | 529 | 99 | mechanical |
| UniMath.OrderTheory.Posets.LiftPoset | `theories/OrderTheory/LiftPartialOrder.v` | 169 | 103 | mechanical |
| UniMath.OrderTheory.Posets.QuotientPoset (sections 1, 2, 4) | `theories/OrderTheory/QuotientPartialOrder.v` | 534 | 190 | reproved (one general quotient through Coq-HoTT's set quotient, the canonical one as an instance; univalence for the order) |
| UniMath.OrderTheory.Posets.QuotientPoset (section 3) | `theories/OrderTheory/SmashLowerSet.v` | 534 | 58 | adapted (the smash product named as the quotient) |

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

## Original

No upstream proof. `Reals/Axioms.v` follows the shape of Rocq Stdlib's
`Raxioms.v` (an Archimedean ordered field declared axiomatically) but is
written fresh against Coq-HoTT; `Ring.v` and `Order.v` are new.
`Experiments/SpecEquiv.v` is a demonstration written for the HoTT
experiment. `Reals/Construction/` is an unfinished attempt at
constructive rationals using Coq-HoTT's `natpair_integers` and
`field_of_fractions`.

| Quince file | Lines | Note |
| --- | --- | --- |
| `theories/Smoke.v` | 16 | original |
| `theories/Experiments/SpecEquiv.v` | 168 | original |
| `theories/Reals/Axioms.v` | 199 | original |
| `theories/Reals/Construction/Cauchy.v` | 58 | original |
| `theories/Reals/Construction/QOrder.v` | 170 | original |
| `theories/Reals/Construction/Rationals.v` | 72 | original |
| `theories/Reals/Order.v` | 65 | original |
| `theories/Reals/Ring.v` | 150 | original |
