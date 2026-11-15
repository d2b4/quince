# Citation sweep, section 26: Fourier and harmonic analysis

The sweep's verdicts for the files of section 26 of the concept map
([../../concept-map/26-fourier.md](../../concept-map/26-fourier.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, pp. 241, 340, 344 and 355; Lebl, *Basic Analysis II*, version 6.3, pp. 199, 202 and 204; and C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021), complete notes from OCW, pp. 81, 83, 85 and 87 (batch 33; p. 81 read 2026-11-15):

- Axler, p. 355, before 11.30: the Fourier series of a function in
  `L² (∂D)` converges to it almost everywhere (Carleson), named and not
  proved there; section 26, Fourier series (c2). Sort: dropped, named without
  proof there; Carleson's theorem is far beyond the section.
- the same, p. 355, the proof of 11.30: twice continuously differentiable
  functions are dense in `L² (∂D)`; section 26, Fourier series (b3). Sort:
  present, Fourier/CircleDense (`trig_poly_dense`), for real `f`;
  trigonometric polynomials are smooth.
- Lebl, p. 202, after Theorem 11.8.10: `f` continuously differentiable at
  `x` gives convergence at `x` (an exercise); section 26, Fourier series
  (c1). Sort: dropped, differentiability at `x` gives `Pointwise`'s
  `fourier_pointwise_lipschitz` its local bound; a trivial restatement.
- the same, p. 204, the proof of Theorem 11.8.13 through Exercise 11.7.8:
  trigonometric polynomials approximate a continuous `2π`-periodic
  function uniformly, by Stone–Weierstrass; section 26, Fourier series
  (b2). Sort: present, Fourier/Fejer (`fejer`), with Fourier/MeanPolynomial
  (`fejer_mean_trig`).
- the notes, p. 85, after Theorem 174: a continuous periodic function
  whose Fourier series diverges at a point; section 26, Fourier series
  (c1). Sort: row (Fourier series (c1b)) added.
- the notes, p. 87, the proof of Theorem 177 through Proposition 176:
  `‖σ_N f‖₂ ≤ ‖f‖₂`; section 26, Fourier series (b2). Sort: in row (Fourier
  series (b4)).

Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, pp. 171, 205 and 363–376 (batch 34):

- Axler, pp. 363–364, Example 11.48: the transforms of `χ_[b, c]` and of
  `e^{−2π|x|}`, the latter `1 / (π (t² + 1))`; section 26, Fourier
  transform (a2). Sort: row (Fourier transform (a2c)) added.
- the same, p. 378, Exercises 11C, Exercise 8 (the locator corrected in
  the sort): a formula for the `n`th derivative of `f̂`; section 26, Fourier transform (a3). Sort: row (Fourier
  transform (a3b)) added.
- the same, p. 367, 11.56–11.58: the transform of `e^{−2πy|t|} e^{2πixt}`
  is `y / (π ((t − x)² + y²))`; section 26, Fourier transform (a3). Sort: row
  (Fourier transform (a2c)) added.
- the same, p. 374, after 11.76: if `f` and `f̂` are in `L¹ (R)`, `f`
  agrees almost everywhere with a uniformly continuous function; and
  Example 11.78, the transform of `P_y` is `e^{−2πy|x|}`; section 26,
  Fourier transform (a4b). Sort: row (Fourier transform (a2c)) added.
- the same, p. 375, 11.81: convolution on `L¹ (R)` is associative, by
  injectivity of the transform; section 26, Fourier transform (a4b). Sort: row
  (Fourier transform (a4b2)) added.
- the same, p. 171, Exercise 14 (c): the extension can fail when the
  target is only a normed space; and Exercise 13, the completion of a
  normed space is a Banach space; section 26, Fourier transform (b2). Sort:
  row (Fourier transform (b3b)) added.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/LinearAlgebra/Orthonormal.v` | differs, says so | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 8.57, p. 241, rendered, 2026-11-07 | Bessel's inequality for the partial sums of a sequence, over an ordered field, where Axler sums over any orthonormal family, as the header says; the rest is row (a1b) |
| `theories/Fourier/TrigIntegrals.v` | matches | the same, 11.1 and the paragraph after it, p. 340, rendered | the computations Axler leaves to the product formulas, cited as such |
| `theories/Fourier/CircleMeasure.v` | differs, says so | the same, 11.1, p. 340, rendered | the header names `[-π, π)` for Axler's `(-π, π]` |
| `theories/Fourier/TrigFunctions.v` | matches | the same, 11.1, p. 340, rendered | Axler's family `e_k`, enumerated |
| `theories/Fourier/TrigSystem.v` | matches | the same, 11.1 and the paragraph after it, p. 340, rendered | the family orthonormal, which Axler leaves to the product formulas |
| `theories/Fourier/RiemannLebesgue.v` | differs, says so | the same, 8.57, p. 241, and 11.10 and its proof, p. 344, rendered; Lebl, *Basic Analysis II*, version 6.3, Theorem 11.8.9, p. 199, rendered | the real system's coefficients where Axler's 11.10 is on the unit circle, as the header says, and truncations for his 3.44; Lebl's 11.8.9 is for Riemann integrable functions, as it says; the complex form is row (b4) |
| `theories/Fourier/FejerKernel.v` | matches | C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021), complete notes from OCW, Proposition 170, p. 81, and Proposition 173, p. 83, rendered | the Dirichlet kernel's closed form (170) and the Fejér kernel's (173), with a different proof, as the header says (header narrowed 2026-11-15, S26-10) |
| `theories/Fourier/KernelProperties.v` | matches | the same, Proposition 173, (1) and (2), p. 83, rendered | the Fejér kernel non-negative, even and of period `2π`; the header calls the Dirichlet kernel's evenness and periodicity and both kernels' continuity original steps (narrowed 2026-11-15, S26-10) |
| `theories/Fourier/FejerIntegral.v` | differs, says so | the same, Proposition 173, (3) and (4), p. 83, and its proof, p. 85, rendered | the header names the integral over a period where the notes write it over `R`; the tail bound matches |
| `theories/Fourier/Periodic.v` | differs, says so | the same, the proof of Theorem 174, p. 85, rendered | the first steps of the proof, cited as such |
| `theories/Fourier/KernelProduct.v` | differs, says so | the same, Proposition 173, p. 83, rendered | a step toward the means, cited as such |
| `theories/Fourier/PartialSums.v` | differs, says so | the same, Proposition 173, p. 83, rendered | the header names the Fejér mean as a convolution for a continuous `f`, where the notes take any `f` in `L²`; the rest is row (b4) |
| `theories/Fourier/MeanPolynomial.v` | matches | none | cites no work |
| `theories/Fourier/Fejer.v` | matches | the notes, Theorem 174 and its proof, p. 85, rendered | the theorem for a continuous `f` of period `2π`, uniformly on any interval, as the header says |
| `theories/Fourier/PeriodicExtend.v` | matches | the notes, p. 85, rendered | the extension the notes assert, for a `g` with zero ends; no numbered result |
| `theories/Fourier/CircleDense.v` | matches | the notes, p. 85, rendered | the density the notes use; no numbered result |
| `theories/Fourier/Parseval.v` | overstated, reworded | Lebl, *Basic Analysis II*, version 6.3, Theorem 11.8.13, p. 204; Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 11.30, p. 355; the notes, Theorem 177 and its proof, p. 87; all rendered | named Lebl's complex Riemann integrable functions but not that Axler's 11.30 is for the complex system `zⁿ` in `L² (∂D)`; header and ledger now say so; the rest is row (b4) |
| `theories/Fourier/DirichletQuotient.v` | differs, says so | Lebl, *Basic Analysis II*, version 6.3, the proof of Theorem 11.8.10, p. 202, rendered | the argument of the proof, with its two changes, as the header says |
| `theories/Fourier/Pointwise.v` | overstated, reworded | the same, Theorem 11.8.10 and Corollary 11.8.11, p. 202, rendered | named Lebl's Riemann integrable `f` but not that it is complex; Corollary 11.8.11's piecewise smooth `f` was unnamed. Header, docstring and ledger now say so; the complex case is row (c3) |
| `theories/Measure/RealSign.v` | matches | none | cites no work |
| `theories/Fourier/CircleWindow.v` | matches | none | cites no work |
| `theories/Fourier/CircleReflect.v` | differs, says so | Lebl, *Basic Analysis II*, version 6.3, the proof of Theorem 11.8.10, p. 202, rendered | the substitution of the proof, done there for Riemann integrals, as the header says |
| `theories/Fourier/SquareWave.v` | matches | none | cites no work |
| `theories/Fourier/QuotientBound.v` | matches | none | cites no work |
| `theories/Measure/ComplexIntegral.v` | matches | none | cites no work |
| `theories/Measure/MeasurableSqrt.v` | matches | none | cites no work |
| `theories/Measure/L1Subsequence.v` | differs, says so | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 7.23 and its proof, p. 205, rendered, 2026-11-07 | 7.23 at `p = 1`, as the header says; the rest is row (a1b) |
| `theories/Fourier/Transform.v` | matches | the same, 11.47, 11.49 and 11.55, pp. 363–364 and 367, rendered | the definition, the bound and the three formulas as Axler's |
| `theories/Fourier/TransformUniform.v` | matches | the same, 11.49 and its proof, p. 364, rendered | uniform continuity as Axler's; the row of `Fourier/TransformDecay`, split on 2026-11-14 |
| `theories/Fourier/RiemannLebesgueLine.v` | matches | the same, 11.49 and its proof, p. 364, rendered | the limit `0` as Axler's; the proof is not his, as the header says; the row of `Fourier/TransformDecay`, split on 2026-11-14 |
| `theories/Measure/ComplexFubini.v` | matches | none | cites no work |
| `theories/Fourier/Multiplication.v` | matches | Axler, 11.59, p. 367, rendered | Axler's statement |
| `theories/Fourier/TransformDerivative.v` | differs, says so | the same, 11.50, p. 365, rendered | the derivative by real and imaginary parts, and its continuity in `Fourier/TransformUniform`, as the header says; the ledger row now says so too |
| `theories/Fourier/Gaussian.v` | matches | the same, 11.51, p. 365, rendered | `e^{−πx²}` its own transform; the proof is not his, as the header says |
| `theories/Measure/MeasurableTrig.v` | matches | none | cites no work |
| `theories/Fourier/GaussKernel.v` | differs, says so | Axler, 11.76 and its proof, p. 374, rendered; Mathlib's `Analysis.Fourier.Inversion` | the identity in place of Axler's 11.77, with the Gaussian for his Poisson kernel, as the header says |
| `theories/Fourier/GaussApprox.v` | matches | the same, 11.74, p. 373, rendered; Mathlib's `Analysis.Fourier.Inversion`, `tendsto_integral_gaussian_smul'` | the shape of Mathlib's, at a continuity point; 11.74 is named as another form |
| `theories/Fourier/Inversion.v` | matches | the same, 11.76, p. 374, rendered; Mathlib's `Analysis.Fourier.Inversion`, `Integrable.fourierInv_fourier_eq` | Mathlib's statement at a continuity point; Axler's almost-everywhere form is named as `Fourier/InversionAE`'s |
| `theories/Fourier/GaussL1.v` | differs, says so | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 11.74 and its proof, p. 373, rendered | the argument of 11.74 at `p = 1`, the Gaussian for the Poisson kernel, as the header says; the rest is row (a4c) |
| `theories/Measure/ShearedPlane.v` | differs, says so | the same, 11.74 and its proof, p. 373, rendered | the steps of 11.74's proof on the plane that name no kernel; the row of `Fourier/GaussL1`, split on 2026-11-14 |
| `theories/Measure/ShearedPlaneLimit.v` | differs, says so | the same, 11.74 and its proof, p. 373, rendered | sections 2 and 3 of `Measure/ShearedPlane`, split from it on 2026-11-15; its row's reading carries over |
| `theories/Fourier/InversionAE.v` | matches | the same, 11.76 and 11.80, pp. 374–375, rendered | both statements as Axler's; the Gaussian in his proof's place, as the header says |
| `theories/Fourier/TranslatePairing.v` | differs, says so | the same, 11.74, p. 373, and the proof of 11.82, pp. 375–376, rendered | a step, the role of 11.74 at `p = 2`, as the header says |
| `theories/Fourier/GaussPlane.v` | matches | none | cites no work |
| `theories/Fourier/GaussL2.v` | differs, says so | Axler, 11.74, p. 373, and the proof of 11.82, pp. 375–376, rendered | a step, with the Gaussian and the pairing in place of the norm of the smoothing, as the header says |
| `theories/Fourier/PlancherelDamped.v` | matches | none | cites no work |
| `theories/Fourier/PlancherelLimit.v` | matches | none | cites no work |
| `theories/Fourier/Plancherel.v` | matches | Axler, *Measure, Integration & Real Analysis*, GTM 282 (2020), author's PDF dated 12 June 2026, 11.82 and its proof, pp. 375–376, rendered | Axler's statement, with `f ∈ L²` as its two real parts; the proof is not his, as the header says |
| `theories/Topology/IsometricExtension.v` | differs, says so | the same, Exercise 14 of section 6C, p. 171, text, and p. 376, rendered | an isometry of metric spaces where Axler's exercise extends a bounded linear map, as the header says; the rest is row (b3) |
| `theories/Measure/L2Complex.v` | matches | none | cites no numbered result |
| `theories/Measure/L2Truncate.v` | matches | Axler, after 11.86, p. 376, rendered | the truncations and the density Axler states there |
| `theories/Fourier/PlancherelL2.v` | differs, says so | the same, 11.86, p. 376, rendered | the isometry and the agreement with `f̂`, not linearity, as the header says; the rest is row (b3) |
