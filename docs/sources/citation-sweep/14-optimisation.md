# Citation sweep, section 14: Optimisation

The sweep's verdicts for the files of section 14 of the concept map
([../../concept-map/14-optimisation.md](../../concept-map/14-optimisation.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

`Analysis/Young` was swept with section 6, and
`Optimization/GradientDescent` and `ConeFarkas` with section 21.

## Candidates

Boyd and Vandenberghe, *Convex Optimization* (Cambridge, 2004, seventh
printing with corrections 2009; the authors' PDF, printed page = PDF page
− 14), sections read in batch 156:

- Section 2.1.4, p. 24: the convex hull `conv C` as the set of all convex
  combinations of points of `C`, the smallest convex set containing `C`;
  section 14, convex sets on `R`ⁿ.
- Section 3.1.4, p. 71: `∇²f ≻ 0` on `dom f` gives strict convexity, and
  the converse fails (`x⁴`); section 14, Convexity from derivatives.
- Section 3.1.4, p. 71, Remark 3.1: the convexity of `dom f` cannot be
  dropped from the first- and second-order conditions (`1/x²` on
  `x ≠ 0`); section 14, Convexity from derivatives.
- Section 4.2.3, p. 140, Example 4.5: the unconstrained quadratic
  `(1/2) xᵀ P x + qᵀ x + r` with `P ⪰ 0` is minimised exactly at the
  solutions of `P x + q = 0`, and is unbounded below when there are none;
  section 14, Convex functions on `R`ⁿ (least squares).

Garrigos and Gower, *Handbook of Convergence Theorems for (Stochastic)
Gradient Methods*, arXiv 2301.11235v3 (March 12, 2024), read in batch 156:

- Lemma 2.28, (10), p. 13: for `L`-smooth `f` and `γ > 0`,
  `f (x − γ ∇f x) − f x ≤ −γ (1 − γL/2) |∇f x|²`; section 14, Gradient
  descent (a).
- Lemma 2.29, (12) and (13), p. 13: for convex `L`-smooth `f`,
  `|∇f y − ∇f x|² / 2L ≤ f y − f x − ⟨∇f x, y − x⟩`, and co-coercivity;
  section 14, Gradient descent (a).
- Theorem 5.7, p. 28: SGD with `γ_t = γ₀ / √(t+1)` has the
  `O(log (T+1) / √T)` rate for sums of smooth convex functions;
  section 14, Stochastic gradient descent (a1).
- Remark 5.13, p. 34: Theorems 5.5, 5.7, 5.8 and 5.10 hold verbatim for
  `f = E_ξ f_ξ` with `σ_f*` the least `E |∇f_ξ (x*)|²` over minimisers;
  section 14, Stochastic gradient descent (a1).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Analysis/ConvexSet.v` | differs, says so | Boyd and Vandenberghe (2004, seventh printing 2009), section 2.1.4, p. 24, read 2026-11-12 | the closure of a convex set under finite convex combinations, for subsets of `R`, as the header says; the book states it in `R`ⁿ, with its converse; the `R`ⁿ form is a new absent row |
| `theories/Analysis/ConvexFunction.v` | differs, says so | the same, sections 3.1.1, p. 67, 3.1.5, pp. 71–72, 3.2.1, p. 79, read 2026-11-12 | the definition, affine maps, `x²` and `\|x\|` (powers of `\|x\|`, norms) and non-negative weighted sums on subsets of `R`, as the header says; the book's other operations are not claimed |
| `theories/Optimization/Jensen.v` | differs, says so | the same, section 3.1.8, pp. 77–78, rendered 2026-11-12 | the finite form on `R`, as the header says; the `R`ⁿ form joins ConvexSet's in the new absent row |
| `theories/Analysis/ConvexTangent.v` | differs, says so | the same, section 3.1.3, p. 69, and section 4.2.3, (4.21) and (4.22), pp. 139–140, read 2026-11-12 | (3.2) on `R` in both directions, the supported direction for any slope function; of 4.2.3 only that a stationary point minimises, as the header says; (4.21) and the converse of (4.22) are a new absent row |
| `theories/Optimization/SecondDerivative.v` | differs, says so | the same, section 3.1.4, p. 71, read 2026-11-12 | on `R`, `f'' ≥ 0` gives convexity on any convex subset; the converse only at points `x` with `x + t` in the set for `t ∈ (0, 1]`, and so on the whole line, as the header says; the book's iff on an open convex domain in `R`ⁿ (`∇²f ⪰ 0`) is a new absent row |
| `theories/Optimization/ConvexVec.v` | differs, says so | the same, sections 2.1.4, p. 23, 3.1.1, p. 67, 3.1.3, (3.2), p. 69, 4.2.3, (4.22), p. 140, read 2026-11-12 | (3.2) in both directions on `R`ⁿ; of 4.2.3 only that a stationary point minimises, as the header says; remainder in the (4.21) row |
| `theories/Optimization/LeastSquaresConvex.v` | differs, says so | the same, section 3.1.3, p. 69, and section 4.2.3, Example 4.5, p. 140, read 2026-11-12 | least squares as Example 4.5's quadratic with `P = 2 AᵀA`: convex, and a solution of the normal equations minimises; the converse and the unbounded case are not proved, nor claimed; header now points at Example 4.5 |
| `theories/Optimization/Smooth.v` | matches | Garrigos and Gower, arXiv 2301.11235v3, Definition 2.24 and Lemma 2.25, (9), p. 12, rendered 2026-11-12 | the descent lemma for `L ≥ 0`, the source asking `L > 0`; Lipschitz on squared norms, equivalent; Nesterov's Lemma 1.2.3 not read (backlog line of 2026-11-08) |
| `theories/Optimization/GradientDescentLinear.v` | differs, says so | the same, Lemma 2.18, p. 10, Theorems 3.6, p. 17, and 3.9, p. 18, rendered; Karimi, Nutini and Schmidt, arXiv 1608.04636v4, Theorem 1, p. 2, read 2026-11-12 | step `1/L` only, as the header says; the remainder is row Gradient descent (b2) |
| `theories/Optimization/StochasticStep.v` | overstated, reworded | the same Garrigos and Gower, Lemma 2.28, (11), p. 13, the proofs of Theorems 5.3, p. 26, and 5.8, p. 29, Lemma 4.20, p. 25, rendered 2026-11-12 | cited "for the statements", with no locator: only `\|g x\|² ≤ 2L (f x − f xs)` is stated there (Lemma 2.28); the one-step bounds are steps of the proofs of Theorems 5.3 and 5.8, there through the variance transfer Lemma 4.20; the recursions are not there |
| `theories/Optimization/StochasticGradient.v` | overstated, reworded | the same, Theorems 5.3, p. 26, and 5.8, pp. 28–29, Remark 5.13, p. 34, rendered 2026-11-12 | cited for "the rates of SGD ... in their bounded-variance form": the paper has no bounded-variance form; its rates are for a sum of `L_max`-smooth functions with the noise `σ_f*` at a minimiser. The file proves the bounded-variance analogues by the same expansion, constant step only; the paper's theorems are a new absent row |
| `theories/Measure/CondExpRealFactor.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/StochasticUnbiased.v` | overstated, reworded | the same Garrigos and Gower, Remark 5.2, p. 25, and the proof of Theorem 5.3, p. 26, rendered 2026-11-12 | cited "for the statements": the paper notes the unbiasedness for uniform sampling from a finite sum (Remark 5.2) and uses the orthogonality without stating it; here the unbiasedness is a hypothesis on a filtration |
| `theories/Analysis/RobbinsSiegmundPath.v` | source unread | Robbins and Siegmund (1971), not read; 2026-11-12 | the paper, in a 1971 Academic Press volume, is not in the library; backlog line added |
| `theories/Probability/RobbinsSiegmund.v` | source unread | the same; 2026-11-12 | the statement's differences (deterministic perturbations, no multiplicative factor) are named from the header's account, not checked; backlog line added |
| `theories/Optimization/StochasticSets.v` | overstated, reworded | the same Garrigos and Gower, proofs of Theorems 5.3, p. 26, and 5.8, p. 29, Lemma 4.20, p. 25, rendered 2026-11-12 | cited "for the statements": the conditional bound is a step of those proofs, conditioned on `x^t` and with the variance transfer, not a result of the paper |
| `theories/Optimization/StochasticAlmostSure.v` | overstated, reworded | the same, the whole text searched for almost-sure convergence; Lemma 10.3, p. 59, rendered 2026-11-12 | cited "for the statements": the paper proves rates in expectation only; its one almost-sure result is the Fejér monotonicity of the stochastic Polyak step (Lemma 10.3). The citation now names Garrigos and Gower for the setting and Robbins and Siegmund, unread, for the method |
| `theories/Optimization/LinearCone.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/ListBounds.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/FourierMotzkinStep.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/FourierMotzkinExtend.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/Farkas.v` | matches | Mathlib at `56a00585`, `Analysis/Convex/Cone/Dual.lean`, lines 33, 118, 2026-11-12 | original; `ProperCone.hyperplane_separation` exists, the topological form, as the header says |
| `theories/LinearAlgebra/BlockVector.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/LPStacked.v` | matches | none; 2026-11-12 | original, cites no result |
| `theories/Optimization/LPDuality.v` | matches | Mathlib at `56a00585`, `Analysis/Convex/Cone/Basic.lean`, lines 21–36, 2026-11-12 | original; Mathlib lists the duality of cone programs as a TODO, so has none, as the header says |
