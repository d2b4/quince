# 26. Fourier and harmonic analysis (`theories/Fourier/`)

Long-run. Each node is split into sub-nodes before work starts. Real
Fourier series need section 5's trigonometric row; the Fourier transform
needs section 5's complex exponential. References are in
[../literature/functional-analysis.md](../literature/functional-analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| Fourier series (a1): orthonormal families in an inner product space, Bessel's inequality, the partial sum as best approximation; the period of `sin` and `cos`, the product formulas, `∫ cos (k x)` and `∫ sin (k x)` over `[−π, π]` (split 2026-11-06) | present | Quince `LinearAlgebra/Orthonormal`, `Fourier/TrigIntegrals`; original, following Axler, *Measure, Integration & Real Analysis* (2020), 8.57; [hint](../hints/26-fourier.md) |
| Fourier series (a2): the trigonometric system orthonormal in `L² (−π, π)`; Bessel's inequality for it; the Riemann–Lebesgue lemma (split 2026-11-06) | absent | Original, following Axler (2020), 11.1 and 11.10, and Lebl, *Basic Analysis II*, v6.3, 11.8.9; Paulson's Isabelle AFP entry `Fourier` (from HOL Light) for shapes; needs (a1), section 6's `L²` and section 13's (e3); [hint](../hints/26-fourier.md) |
| Fourier series (b): Fejér's theorem; the trigonometric system complete; Parseval's identity | absent | Original, following MIT OCW 18.102 (2021), lecture 16 (Fejér), Axler, chapter 11 (11.30), and Lebl, *Basic Analysis II*, v6.3, 11.8.13; needs (a), section 5's Integration (a) and section 13's density in `Lᵖ`; section 12's Stone–Weierstrass rows only on Lebl's route; [hint](../hints/26-fourier.md) |
| Fourier series (c): pointwise convergence for piecewise C¹ functions, through the Dirichlet kernel | absent | Original, following Lebl, *Basic Analysis II*, v6.3, Theorem 11.8.10 and Corollary 11.8.11; Stein and Shakarchi, *Fourier Analysis*, chapter 2 (not read); needs (a) and (b)'s Dirichlet kernel; [hint](../hints/26-fourier.md) |
| Fourier transform (a): on `L¹ (R)`; the Riemann–Lebesgue lemma; the transform of the Gaussian; inversion through the Gaussian approximate identity | absent | Original, following Axler, chapter 11 (11.47–11.59, 11.76; his inversion uses the Poisson kernel); Mathlib's `Analysis.Fourier.Inversion` for shapes and the Gaussian route; needs section 5's complex numbers (b) and Gaussian row, section 13's Fubini (f4), Lebesgue measure on `R` (c1), (c2), density in `Lᵖ`; [hint](../hints/26-fourier.md) |
| Fourier transform (b): the Plancherel theorem on `L² (R)` | absent | Original, following Axler, chapter 11 (11.82, 11.86); needs (a) and section 6's `L²`; [hint](../hints/26-fourier.md) |
