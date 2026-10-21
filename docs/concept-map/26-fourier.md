# 26. Fourier and harmonic analysis (`theories/Fourier/`)

Long-run. Each node is split into sub-nodes before work starts. Real
Fourier series need section 5's trigonometric row; the Fourier transform
needs section 5's complex exponential. References are in
[../literature/functional-analysis.md](../literature/functional-analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| Fourier series (a): the trigonometric system orthonormal in `L² (−π, π)`; Bessel's inequality; the Riemann–Lebesgue lemma | absent | Original, following Axler, *Measure, Integration & Real Analysis* (2020), chapter 11; Paulson's Isabelle AFP entry `Fourier` (from HOL Light) for shapes; needs section 5's trigonometric row and section 6's `L²` |
| Fourier series (b): Fejér's theorem; the trigonometric system complete; Parseval's identity | absent | Original, following Axler, chapter 11; needs (a) and section 12's Stone–Weierstrass rows |
| Fourier series (c): pointwise convergence for piecewise C¹ functions, through the Dirichlet kernel | absent | Original, following Stein and Shakarchi, *Fourier Analysis*, chapter 2; needs (a) |
| Fourier transform (a): on `L¹ (R)`; the Riemann–Lebesgue lemma; the transform of the Gaussian; inversion through the Gaussian approximate identity | absent | Original, following Axler, chapter 11; Mathlib's `Analysis.Fourier.Inversion` for shapes; needs section 5's complex numbers (b) and Gaussian row |
| Fourier transform (b): the Plancherel theorem on `L² (R)` | absent | Original, following Axler, chapter 11; needs (a) |
