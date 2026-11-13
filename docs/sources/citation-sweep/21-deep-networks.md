# Citation sweep, section 21: Theory of deep networks

The sweep's verdicts for the files of section 21 of the concept map
([../../concept-map/21-deep-networks.md](../../concept-map/21-deep-networks.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Leighton, "Notes on better master theorems for divide-and-conquer
recurrences", MIT, 1996-10-09 (batch 54):

- Bach, *Learning Theory from First Principles*, PDF of May 26, 2025, section 9.3.1, p. 257: piecewise affine functions approximate any function in `L₂` of the interval; the extension to dimension `d` through the Fourier transform and one-dimensional sine and cosine; section 21, ReLU networks in one dimension (b2), Universal approximation (b2).
  Sort: row (ReLU networks in one dimension (b3)) added.
- Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Lemma 2.2, p. 13: `F_cos,d` universal, the separating function `cos((z - x')ᵀ(x - x')/‖x - x'‖²)`; section 21, Universal approximation (b1).
  Sort: row (Universal approximation (b1b)) added.
- Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Remark 5.1, p. 34: `Δᴸ` replicates its input; parity on the hypercube of dimension `2ᴸ`, `∏ xᵢ = Δᴸ⁻¹((d + Σ xᵢ)/2d)`; section 21, Depth separation (a1).
  Sort: dropped, a remark without proof.
- The same, Lemma 5.2 (1), p. 36: `N_A(f + g) ≤ N_A(f) + N_A(g)`, the first of the combination rules for affine pieces; section 21, Depth separation (a2).
  Sort: present, DeepLearning/PiecewiseLinear (`pwl_plus_app`).
- The same, p. 90: the sanity checks `URad({u}) = 0`, `URad({±1}ⁿ) = n`, and `URad({(-1, …, -1), (1, …, 1)}) = Θ(√n)`; section 21, Generalisation of norm-bounded networks (a1).
  Sort: dropped, examples; the first is Learning/RademacherSet
  (`urad_singleton`).
- The same, Remark 14.2 (4), p. 100: the union bound holds for `URad` with absolute values directly; section 21, Generalisation of norm-bounded networks (a1).
  Sort: dropped, a remark without proof; (a1b) has Lemma 14.1's union bound.
- Bartlett and Mendelson, JMLR 3 (2002), Theorem 12 (2), (3), (5)-(7), p. 469: `R_n` of the convex and absolutely convex hulls, of `cF` for every real `c`, the bounded shift, the loss classes `L_{F,h,q}` and sums of classes; section 21, Generalisation of norm-bounded networks (a2).
  Sort: row (Generalisation of norm-bounded networks (a1c)) added.
- Golowich, Rakhlin and Shamir, arXiv 1712.06541v5, eq. (8), p. 6: the plain peeling inequality, whose factor `2` gives `2^d`; section 21, Generalisation of norm-bounded networks (b2b).
  Sort: in row (Generalisation of norm-bounded networks (a3)).
- The same, Remark 1, p. 8: Theorem 1's argument for vector-valued networks composed with a Lipschitz loss, by a variant of Lemma 1, details omitted; section 21, Generalisation of norm-bounded networks (b3).
  Sort: dropped, a remark whose details are omitted.
- Telgarsky, arXiv 1602.04485v2, Lemma 3.10, p. 9: `σ(2σ(z) - 4σ(z - 1/2))`, `min{σ(2z), σ(2 - 2z)}` and `4z(1 - z)` are `(1, [0, 1])`-triangle; section 21, Depth separation (d).
  Sort: in row (Depth separation (d)).
- Soudry, Hoffer, Nacson, Gunasekar and Srebro, JMLR 19 (2018), arXiv 1710.10345v7, footnote 1, p. 2: the loss need only be monotone decreasing and bounded below, a shift by its limit giving Assumption 2; section 21, Implicit bias (c1).
  Sort: dropped, a remark: shifting the loss by a constant leaves its
  derivative, so the iterates, unchanged.
- The same, footnote 2, p. 3: the exponential loss has no global smoothness parameter, but with `η < 1/L(w(0))` the iterates keep bounded local smoothness; section 21, Implicit bias (c1).
  Sort: row (Implicit bias (c1b)) added.
- The same, eq. (6), p. 4: the KKT conditions, `ŵ = Σ αₙ xₙ` with `αₙ ≥ 0` on the support vectors and `0` elsewhere; section 21, Implicit bias (b1).
  Sort: present, DeepLearning/MaxMarginKKT (`max_margin_kkt`).
- The same, proof of Lemma 17, p. 40: `E(s) = Σ βₙ exp(-Σⱼ sⱼ v_{j,n})` is strictly convex, its Hessian `Σ βₙ (qᵀvₙ)² exp(·)` positive when the `vₙ` span, and tends to `∞` in every direction when `Σ αₙ vₙ = 0` for some `α > 0`; section 21, Implicit bias (c3c1).
  Sort: dropped, a step of Lemma 17's proof; (c3c1) proves the lemma,
  DeepLearning/ExpSystem (`exp_comb_unique`).
- The same, proof of Lemma 18, p. 42: `rank(A Aᵀ) = rank A` for any real matrix; section 21, Implicit bias (c3c2).
  Sort: row (Dual spaces (b3)) added.
- The same, proof of Lemma 16, eqs. 77-78, p. 30: `∫_{t₁}^∞ (log t)^ν / t^{1+ε} dt < ∞` for `ε > 0`, by integrating by parts until the power of `log t` is negative; section 21, Implicit bias (c3b).
  Sort: dropped, a step of Lemma 16's proof, which (c3b) proves by sums.
- The same, p. 36: `e^{-x} ≤ 1 - x + x²/2` for `x > 0`; section 21, Implicit bias (c3d3a).
  Sort: dropped, a step of Lemma 14's proof, where (c3d3a) uses
  DeepLearning/StageGamma (`exp_neg_le_quad`).

Bryant, Woodcock and Foster, arXiv 2512.03635v1, and their AFP entry
*Sigmoid_Universal_Approximation*, document of October 26, 2026
(batch 170):

- the AFP entry, section 4.4, p. 23, `sigmoid-derivative-range`: `0 < σ'(x) ≤ 1/4` for the logistic function `σ`; section 21, Universal approximation (a).
- arXiv 2512.03635v1, section 4.1, p. 5: `σ'(x) → 0` at `-∞` and at `+∞` for the logistic function; section 21, Universal approximation (a).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/DeepLearning/PiecewiseLinear.v` | differs, says so | Bach, *Learning Theory from First Principles*, PDF of May 26, 2025, section 9.3.1, p. 256, rendered | the knot-list form, named; no remainder |
| `theories/DeepLearning/ReluPiecewiseLinear.v` | differs, says so | the same, p. 256, rendered | ReLU after any piecewise-linear function where Bach has a neuron, named; no remainder |
| `theories/DeepLearning/NetworkPiecewiseLinear.v` | differs, says so | the same, p. 256, rendered | any depth where Bach has one hidden layer, named; no remainder |
| `theories/DeepLearning/ReluRepresent.v` | differs, says so | the same, pp. 256-257, rendered | locator extended to p. 257, from the hint's record to the reading; the separate constant and interval `[a, b]` now named; no remainder |
| `theories/DeepLearning/ReluDensity.v` | differs, says so | the same, p. 257, rendered | interval `[a, b]` against `[-R, R]` now named; the hint's record is replaced by the reading; no remainder |
| `theories/Topology/CompactSubspace.v` | wrong result or page | Lebl, *Basic Analysis I*, version 6.3 (library's PDF of May 15, 2026), Proposition 7.1.10, Definition 7.1.11, p. 261, Proposition 7.2.11, p. 267, section 7.4, p. 282, text | cited section 7.2 for the subspace metric, which is section 7.1, Definition 7.1.11; corrected in the header and ledger; no remainder |
| `theories/DeepLearning/ExpSpan.v` | wrong result or page | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Lemma 2.3 and proof, pp. 13-14, rendered | the notes were said to separate points by a coordinate, from the hint's record: they separate by the same vector `x - x'`, normalised, as this file does without normalising; corrected in the header and ledger; version added; `[0, 1]`ᵈ against any box named; no remainder |
| `theories/DeepLearning/UniversalApproximation.v` | differs, says so | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Theorem 2.3, proof sketch, Remark 2.6, p. 14, rendered | any `IsUniversal1` activation and any box, named; bounded sigmoidal for continuous, named; Remark 2.6's route for ReLU against `ReluDensity`, now named; no remainder |
| `theories/DeepLearning/Feedforward.v` | differs, says so | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Basic setup, the shallow network and eq. (1), p. 4, rendered, 2026-11-08 | the last activation the identity was named; one coordinate-wise `σ` for every layer against eq. (1)'s `σ_j`, and `shallow`'s added constant, now named; no remainder |
| `theories/DeepLearning/Triangle.v` | differs, says so | the same, section 5.1, p. 34, Proposition 5.1, pp. 34-35, Remark 5.3 and Theorem 5.1, p. 35, rendered; Telgarsky, arXiv 1602.04485v2, Lemma 3.10 and proof of Theorem 1.1, p. 9, rendered | the grid values for the proposition's formula, one layer per `Δ` against the notes' two, now named; the hint's record is replaced by the reading; remainder (c) |
| `theories/DeepLearning/DepthSeparation.v` | differs, says so | the same, Theorem 5.1, p. 35, Lemma 5.1, p. 36, rendered; Telgarsky, arXiv 1602.04485v2, Theorem 1.1, p. 2, rendered | sup form and uniform widths were named; hidden layers for `L`, any `k`, and the univariate ReLU case now named; the hint's record is replaced by the reading; remainders (c), (d) |
| `theories/DeepLearning/DepthSeparationL1.v` | differs, says so | the same, Theorem 5.1, p. 35, proof, p. 38, rendered | any `Δᵏ⁺¹` for `Δ^{{L²+2}}` now named; remainder (c) |
| `theories/DeepLearning/CellIntegral.v` | wrong result or page | the same, proof of Theorem 5.1, p. 38, rendered | cited p. 35 for a plan that bounds the integral cell by cell: the proof is on p. 38 and counts triangles along each affine piece of the network, while this file counts knot-free cells; corrected in the header and ledger; no remainder |
| `theories/DeepLearning/PwlIntegral.v` | matches | none | cites no work |
| `theories/Learning/RademacherSet.v` | wrong result or page | Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d, Definition 13.1 and the sanity checks, p. 90, Lemma 14.1, p. 100, rendered | cited section 14, p. 100, for the definition, which is Definition 13.1, p. 90; corrected in the header, ledger and map row; the relational form named; no remainder |
| `theories/Learning/RademacherSetOps.v` | differs, says so | the same, Lemma 14.1, p. 100, proofs, pp. 100-101, rendered | `c > 0` and the shift separately, and the `ℓ¹` hull in place of (3), (4), named; remainder (a1b) added |
| `theories/Combinatorics/FinMember.v` | matches | none | cites no work |
| `theories/Learning/RademacherContract.v` | differs, says so | the same, Lemma 13.3 and proof, p. 95, rendered; Bartlett and Mendelson, JMLR 3 (2002), Theorem 12 (4), p. 469, rendered | `V` bounded was named; inhabited now named; a comparison of two maps in place of one coordinate's step, named; no remainder |
| `theories/DeepLearning/NetworkRademacher.v` | differs, says so | the same, Theorem 14.1, pp. 99-100, proof, p. 101, rendered | the class of nodes, `ln (d + 1)` and `r` were named; one activation and `ExcludedMiddle` now named; remainder (a3b) added |
| `theories/Learning/SignBoundedDiff.v` | differs, says so | Golowich, Rakhlin and Shamir, arXiv 1712.06541v5, Theorem 1, p. 7, end of proof, eqs. (9)-(10), p. 8, rendered | the sub-Gaussian step proved on the sign space and `D > 0` named; `ExcludedMiddle` now named; no remainder |
| `theories/Learning/RademacherConvex.v` | differs, says so | Golowich, Rakhlin and Shamir, arXiv 1712.06541v5, Lemma 1, p. 6, proof, pp. 6-7, rendered | general `G` and `φ`, bounded `V`, named; the two-point inequality the file's own; Ledoux and Talagrand (4.20) named as unread; proof now read rendered; no remainder |
| `theories/DeepLearning/FrobeniusLayer.v` | differs, says so | the same, Lemma 1, p. 6, rendered | bounded inhabited `V`, named; no remainder |
| `theories/DeepLearning/FrobeniusPeel.v` | differs, says so | the same, Lemma 1, p. 6, proof, pp. 6-7, rendered | bounded inhabited `V` and the supremum over `‖u‖ ≤ B` named; proof now read rendered; no remainder |
| `theories/DeepLearning/FrobeniusNetwork.v` | differs, says so | the same, Theorem 1, p. 7, proof, pp. 7-8, rendered | fixed widths and `2^k` for `2^d` were named; one activation, `ExcludedMiddle` and the second inequality now named; remainder (b3b) added |
| `theories/DeepLearning/LogisticSeparable.v` | matches | Soudry, Hoffer, Nacson, Gunasekar and Srebro, JMLR 19 (2018), arXiv 1710.10345v7, eq. (1), Assumptions 1 and 2, p. 2, logistic loss, p. 3, rendered, 2026-11-08 | the statements are as cited; no remainder |
| `theories/DeepLearning/LogisticSmooth.v` | differs, says so | the same, Assumption 2, p. 2, the smoothness note, p. 3, rendered | Assumption 2 instance; `β Σ ‖xᵢ‖²` against the paper's `β σ²_max(X)` and `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/LogisticTail.v` | differs, says so | the same, Lemma 1, Definition 2, Assumption 3, p. 3, Theorem 3, p. 4, Theorem 9, p. 15, rendered | locator of Lemma 1 added; step `1/L`, genericity as hypotheses, `ExcludedMiddle` and `HasTrChoice 0 nat` now named; remainders (c4), (c5) |
| `theories/Optimization/GradientDescent.v` | differs, says so | Garrigos and Gower, arXiv 2301.11235v3, Theorem 3.4, pp. 14-15, rendered p. 14, text p. 15; Nesterov (2018), closed | step `1/L` against any `γ ≤ 1/L`, any point `xs` against a minimiser, and `ExcludedMiddle` named; version added; Nesterov named as not read, backlog line added; remainder (a2) added |
| `theories/DeepLearning/MaxMargin.v` | differs, says so | Soudry, Hoffer, Nacson, Gunasekar and Srebro, JMLR 19 (2018), arXiv 1710.10345v7, eq. (4), Theorem 3, p. 4, rendered | the paper's problem taken as given, existence added here; `ExcludedMiddle` and `HasTrChoice 0 nat` now named; no remainder |
| `theories/DeepLearning/ImplicitBias.v` | differs, says so | the same, Theorem 3, p. 4, rendered | the limit from the residual bound, a step of Theorem 3, named; no remainder |
| `theories/DeepLearning/ResidualBound.v` | differs, says so | the same, Theorem 9, p. 15, eqs. 30-36, pp. 17-18, text, eq. 41, p. 21, eqs. 69, 73-76, pp. 28-29, rendered or text | step `1/L` and the shifted index named; Lemma 11 and Lemma 14 as hypotheses named; `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/LossRisk.v` | differs, says so | the same, eq. (1), Assumption 2, p. 2, eq. (2), p. 3, rendered | `β Σ ‖xᵢ‖²` against `β σ²_max(X)` and `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/LossDescent.v` | differs, says so | the same, Assumption 2, p. 2, Lemma 1 and proof, p. 3, rendered | the paper's `limsup` route named; step `1/L` against `η < 2 β⁻¹ σ_max⁻²(X)` and `ExcludedMiddle` now named; remainder (c4) |
| `theories/DeepLearning/TailBounds.v` | differs, says so | the same, eqs. 39-41, p. 21, rendered | the terms bounded point by point, named; no remainder |
| `theories/DeepLearning/TailResidual.v` | differs, says so | the same, Definition 2, Assumption 3, p. 3, Theorem 9, p. 15, eqs. 39-41, p. 21, rendered | the identity for `ŵ` in place of `P₁`, genericity as hypotheses, named; step `1/L` and `ExcludedMiddle` now named; remainders (c4), (c5) |
| `theories/Analysis/DiscreteGronwall.v` | differs, says so | the same, Lemma 15, p. 29, rendered, proof, pp. 42-43, p. 42 rendered, p. 43 text | sums from `0` and `φ(0)²` against the paper's `C₂`, `C₃`, named; no remainder |
| `theories/Analysis/IteratedLog.v` | matches | the same, Lemma 16, change of variables, pp. 29-30, rendered | cites no statement, only the proof it serves; no remainder |
| `theories/Analysis/IteratedLogSeries.v` | differs, says so | the same, Lemma 16's proof, pp. 29-30, rendered | by telescoping against the integral test, named; no remainder |
| `theories/Analysis/IteratedLogTerm.v` | differs, says so | the same, Lemma 16 and eq. 77, pp. 29-30, rendered | by telescoping, `ν` from `0`, the sum from a threshold, named; no remainder |
| `theories/DeepLearning/ExpSystem.v` | differs, says so | the same, Lemma 17, eq. 103, p. 39, rendered | uniqueness half; the span condition by `span`, monotonicity for the Hessian, named; no remainder |
| `theories/DeepLearning/ExpPotential.v` | wrong result or page | the same, Lemma 17's proof, pp. 39-40, rendered | header called `E(s₂, …, s_K)` this potential in coordinates; `E` has no linear term and leaves `s₁` to eq. 108, corrected; no remainder |
| `theories/DeepLearning/ExpSystemExists.v` | overstated, reworded | the same, Lemma 17's proof, eqs. 103-111, pp. 39-40, rendered | `lemma17`'s docstring said exactly one, the statement gives one; `⟨xₙ, ŵ⟩ = 1` unused and `ExcludedMiddle` now named; no remainder |
| `theories/Topology/CompactMin.v` | matches | no result of the work; serves Lemma 17's proof | cites no statement; `ExcludedMiddle` and `merely` now named; no remainder |
| `theories/Topology/MetricClosed.v` | matches | no result of the work; serves Lemma 17's proof | cites no statement; no remainder |
| `theories/DeepLearning/QuadSystem.v` | overstated, reworded | the same, Lemma 18, eqs. 112-118, pp. 41-42, rendered | header said exactly one for `quad_system` and `lemma18`, which state existence; uniqueness is `quad_comb_unique`; no remainder |
| `theories/DeepLearning/BlockProjection.v` | differs, says so | the same, eq. 61, p. 26, eqs. 113-116, p. 41, rendered | eq. 61 corrected, named; the printed factor misdescribed as onto the span, now its complement; no remainder |
| `theories/DeepLearning/MaxMarginKKT.v` | matches | the same, eqs. 4, 6, p. 4, eqs. 59-60, p. 26, rendered | eq. 6 added as the form stated; no remainder |
| `theories/Optimization/ConeFarkas.v` | matches | no result of the work; the conic form of `Optimization/Farkas` | cites no statement; no remainder |
| `theories/DeepLearning/MaxMarginDual.v` | matches | the same, eq. 60, p. 26, rendered | eq. 60's dual solutions for given points; no remainder |
| `theories/DeepLearning/MaxMarginStage.v` | differs, says so | the same, eqs. 59-61, p. 26, rendered | one stage; `S_m⁼` read over `S̄_{m-1}`, next stage's separability proved, named; no remainder |
| `theories/DeepLearning/MaxMarginStep.v` | differs, says so | the same, eqs. 59-61, p. 26, rendered | corrected eq. 61, indices into the data, named; no remainder |
| `theories/DeepLearning/MaxMarginStages.v` | differs, says so | the same, eqs. 59-61, stopping stage, pp. 26-27, rendered | `M ≤ N` added, `ExcludedMiddle` and `HasTrChoice 0 nat` named; no remainder |
| `theories/Combinatorics/FinSubsetEnum.v` | matches | Mathlib `Finset.orderEmbOfFin`, `Data/Finset/Sort.lean`, at the ledger's commit | after it, for `Fin k` and a map to `Bool`, named; no remainder |
| `theories/DeepLearning/StageTilde.v` | differs, says so | the same, eqs. 63-64, p. 27, C.4, p. 38, rendered | any positive weights, named; `ExcludedMiddle` now named; no remainder |
| `theories/DeepLearning/StageTildes.v` | differs, says so | the same, eqs. 63-64 and `w̃`, p. 27, rendered | `η > 0`, stages after `M`, `ExcludedMiddle` and choice named; no remainder |
| `theories/DeepLearning/StageBlocks.v` | differs, says so | the same, eqs. 112-116, p. 41, rendered | eq. 114 telescoped, C.5's block-by-block solution corrected to block-triangular, named; no remainder |
| `theories/DeepLearning/StageChecks.v` | differs, says so | the same, eqs. 65-66, p. 27, eqs. 112-118, pp. 41-42, rendered | by back-substitution, any weights, named; no remainder |
| `theories/DeepLearning/StageDecomp.v` | differs, says so | the same, eq. 67, p. 28, rendered | sums over the data, uniqueness of the parts, named; no remainder |
| `theories/Analysis/IteratedLogStep.v` | differs, says so | the same, p. 28, eqs. 79-83, p. 31, rendered | discrete scalar forms of eq. 82 and the `τ` bound, named; no remainder |
| `theories/Analysis/IteratedLogError.v` | differs, says so | the same, eqs. 79-83, p. 31, rendered | eq. 82's scalar part, named; no remainder |
| `theories/Analysis/IteratedLogRecip.v` | differs, says so | the same, eqs. 81, 84, p. 31, rendered | scalar part of `h_m`, named; no remainder |
| `theories/Analysis/IteratedLogRecipStep.v` | differs, says so | the same, eqs. 81, 85, p. 31, rendered | scalar part of eq. 85, by telescoping, named; no remainder |
| `theories/DeepLearning/StageH.v` | overstated, reworded | the same, eqs. 81, 84-85, p. 31, eqs. 90-92, p. 33, rendered | eq. 92's `ψ_m ≤ 1` replaced by a two-sided bound, named; `ExcludedMiddle` and choice now named; no remainder. Re-check (2026-11-11): was "differs, says so", but the header and two docstrings gave the forward increment `h_m(t+1) - h_m(t)` as eq. 85, which bounds `ḣ_m(t)`; now named, with ledger note 124 and the map row |
| `theories/DeepLearning/StageGamma.v` | differs, says so | the same, eqs. 93-100, pp. 33-38, rendered | cases of eqs. 96-100 replaced, named; the paper has five cases, not four, corrected; no remainder |
| `theories/DeepLearning/StagePoint.v` | differs, says so | the same, eqs. 88-95, pp. 32-35, rendered | one point at a time, named; no remainder |
| `theories/DeepLearning/StageResidual.v` | wrong result or page | the same, eqs. 79-87, p. 31, rendered | cited pp. 30-31, corrected to p. 31; `ḣ_m` as increment and step `1/L` named; no remainder |
| `theories/DeepLearning/StageMargins.v` | differs, says so | the same, eqs. 59-61, pp. 26-27, eqs. 87-88, pp. 31-32, rendered | margins the paper leaves implicit; it asserts the partition, now said; no remainder |
| `theories/DeepLearning/StageQPoint.v` | wrong result or page | the same, eq. 66, p. 27, eqs. 88, 90-91, pp. 32-33, rendered | block constraint cited as eq. 65, corrected to eq. 66; no remainder |
| `theories/DeepLearning/StageGradSplit.v` | wrong result or page | the same, eq. 67, p. 28, eqs. 87, 95, pp. 31, 35, rendered | regrouping cited as eq. 93, is eq. 95's step (2), corrected; no remainder |
| `theories/DeepLearning/StageGradBound.v` | differs, says so | the same, eqs. 88-93, pp. 32-33, rendered | at a time where the point conditions hold, named; `ExcludedMiddle` and choice now named; no remainder |
| `theories/DeepLearning/StageQLarge.v` | differs, says so | the same, eqs. 88, 90, pp. 32-33, rendered | `xₙᵀq(t) → ∞` proved from the margins, named; choice now named; no remainder |
| `theories/DeepLearning/StageGradLarge.v` | differs, says so | the same, eqs. 88-92, pp. 32-33, rendered | one tower threshold, named; choice now named; no remainder |
| `theories/DeepLearning/StageSuppSeries.v` | differs, says so | the same, eqs. 94-100, pp. 34-38, rendered | point-wise terms in place of the case analysis, named; choice now named; no remainder |
| `theories/DeepLearning/StagePlusSeries.v` | differs, says so | the same, eq. 88, p. 32, Lemma 16, p. 29, rendered | `θₙ` per point for the paper's `θ_m`; choice now named; no remainder |
| `theories/DeepLearning/StageResInner.v` | differs, says so | the same, Lemma 14, eq. 74, p. 29, pp. 30-38, rendered | past a threshold with explicit `κ₁`, `κ₂`, named; choice now named; no remainder |
| `theories/DeepLearning/StageIncrement.v` | wrong result or page | the same, eqs. 70-71, p. 28, eq. 73, p. 29, eqs. 82, 86, p. 31, rendered | cited pp. 30-31, corrected to p. 31; three squares for the cross term, named; no remainder |
| `theories/DeepLearning/StageKappa0.v` | differs, says so | the same, eqs. 72-73, p. 29, Lemma 10, rendered at p. 29, its statement in PDF text | `2 L f(w(0))` is this file's constant at step `1/L`, Lemma 10's is `< ∞`, now said; no remainder |
| `theories/DeepLearning/StageDecomposition.v` | differs, says so | the same, Theorem 13, eq. 62, p. 27, C.2, pp. 28-29, rendered | step `1/L` and tail hypotheses named; choice now named; remainder (c4) |
| `theories/DeepLearning/StageLogLog.v` | differs, says so | the same, Theorem 3, eq. 3, p. 4, pp. 26-27, rendered | step and tail named; nonempty dataset, `ExcludedMiddle` and choice named; remainder (c4) |
| `theories/DeepLearning/StageDirection.v` | differs, says so | the same, Theorem 3, p. 4, rendered | step and tail named; `ExcludedMiddle` and choice now named; remainder (c4) |
| `theories/DeepLearning/Sigmoidal.v` | wrong result or page | Bryant, Woodcock and Foster, arXiv 2512.03635v1, section 4.1, Listing 4, p. 5, Lemma 6.1 and Listing 9, p. 7, rendered; their AFP entry *Sigmoid_Universal_Approximation*, document of October 26, 2026, section 4.4, p. 23, and p. 25, rendered, 2026-11-13 | the paper's sigmoidal was cited at section 6, p. 7, corrected to section 4.1, p. 5; the February 2026 document no longer served, the October one read; `sigmoidal_step` as Lemma 6.1 for one shift and one weight, where the lemma has every weight past `w̄`, now named; no remainder: the density theorem needs one weight |
| `theories/DeepLearning/SigmoidalDensity.v` | differs, says so | the same, Lemma 6.1, p. 7, Theorem 6.2, pp. 7-8, rendered; the AFP entry, `sigmoidal-approximation-theorem`, p. 25, rendered | the network and bound as Theorem 6.2's, the paper's `N > 0` as `S N`; Theorem 6.2's locator extended to p. 8; `ExcludedMiddle` and the truncated existence now named; no remainder |
| `theories/DeepLearning/FeedforwardGradient.v` | differs, says so | Selsam, Liang and Dill, ICML 2017, PMLR 70, section 4.2, eq. (3), p. 5, rendered; Telgarsky's notes as for `Feedforward` | eq. (3)'s expectation and scalar parameter against a deterministic gradient at a point, now named; remainder section 16's absent Reverse-mode automatic differentiation (d), already a row |
