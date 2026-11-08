# 27. Functional analysis and operator theory (`theories/Functional/`)

Long-run. Each node is split into sub-nodes before work starts. Normed
spaces start here; section 12's Hilbert spaces and `R`ⁿ become their
instances. Choice principles are hypotheses, named where used.
References are in
[../literature/functional-analysis.md](../literature/functional-analysis.md);
how much choice each theorem needs is in
[../literature/choice-principles.md](../literature/choice-principles.md).

| Node | State | Sources |
| --- | --- | --- |
| Normed spaces (a1): normed modules over scalars with an absolute value, the real case over section 9's modules; their metric; Banach spaces; `R`, section 12's Hilbert spaces (so `R`ⁿ and `L²`) and `C` as instances (split 2026-11-06) | present | Quince `Functional/Normed`, `NormedInstances`; original, following Axler, *Measure, Integration & Real Analysis* (2020), 6.33–6.37; Mathlib's `Analysis.Normed` for shapes; [hint](../hints/27-functional.md) |
| Normed spaces (a2): bounded linear maps and the operator norm; a linear map continuous exactly when bounded (bounded ⇒ continuous over any scalars, the converse when the absolute value takes every positive value, as on `R` and `C`); agreement with `Topology/LinearFunctional`'s `IsBounded` (split 2026-11-06) | present | Quince `Functional/BoundedLinear`, `OperatorNorm`; original, following Axler, 6.42, 6.43 and 6.48; Mathlib's `opNorm` for the shape; [hint](../hints/27-functional.md) |
| Normed spaces (a3): `L(E, F)`, a normed module under the operator norm, complete for complete `F` (split 2026-11-06) | present | Quince `Functional/BoundedLinearSpace`, `BoundedLinearComplete`; original, following Axler, 6.46 and 6.47; [hint](../hints/27-functional.md) |
| `C(K, F)`: continuous maps from a compact metric space into a Banach space, with the sup norm, a Banach space; the real and complex `C(K)` as cases | present | Quince `Functional/ContinuousNormed`, `ContinuousMaps` (`sup_norm`), `ContinuousMapsComplete` (`isbanachmodule_cmap`; `R`, `C` and `C([a, b])` as cases); original, following Axler (2020), 6.38, and Lebl, *Basic Analysis II* (v6.3), Corollaries 11.2.8–11.2.9; no choice |
| Normed spaces (b): bounded multilinear maps; `L(E, L(E, F))` and the bilinear maps; finite-dimensional normed spaces complete, and all norms on `R`ⁿ equivalent | absent | Original, following Wang's *Banach Calculus* notes (2011–12), 1.2, Lebl's *Basic Analysis II*, 8.2 (Exercises 8.2.12–13), and Dieudonné, *Foundations of Modern Analysis*, chapter V; needs (a), section 12's Heine–Borel for `R`ⁿ and section 16's multilinear maps; [hint](../hints/27-functional.md) |
| Hahn–Banach (a): for separable normed spaces, with dependent choice | absent | Original, following Bishop and Bridges, *Constructive Analysis* (1985), chapter 7, and Axler, 6.63–6.69; needs normed spaces (a); [hint](../hints/27-functional.md) |
| Hahn–Banach (b): for any normed space, with the Boolean prime ideal theorem as a hypothesis | absent | Original, following Axler, 6.69; the theorem follows from that principle (Luxemburg, 1962) and is strictly weaker (Pincus, 1974); needs (a) and section 12's Stone row (its prime filter class); [hint](../hints/27-functional.md) |
| The uniform boundedness principle; the open mapping and closed graph theorems | absent | Original, following Axler, 6.76–6.86; needs normed spaces (a) and section 12's Baire row; [hint](../hints/27-functional.md) |
| Compact operators; the spectral theorem for compact self-adjoint operators; the Fredholm alternative | absent | Original, following Axler, 10.66–10.106, and MIT OCW 18.102 (2021), lecture 22; needs normed spaces (a) and section 12's Hilbert spaces; [hint](../hints/27-functional.md) |
| Bounded self-adjoint operators: the continuous functional calculus by polynomial approximation; the spectral theorem | absent | Original, following Sørensen's LMU notes (2011/12) and Schnaubelt's KIT notes (2025), Theorems 4.11 and 4.19; needs section 12's Weierstrass approximation, the compact operators row and the `C(K, F)` row; [hint](../hints/27-functional.md) |
| Banach algebras: the spectrum nonempty and compact; Gelfand's spectral radius formula | absent | Original, following Shapiro's Princeton MAT520 notes (2025), 6.1–6.25; Mathlib's `GelfandFormula` for shapes; needs section 25's Liouville row and Hahn–Banach (b); [hint](../hints/27-functional.md) |
| Gelfand duality for commutative C*-algebras; the holomorphic functional calculus. Far targets | absent | Original, following Shapiro's MAT520 notes, 6.33 and 8.22–8.36, and Schnaubelt, chapter 5; needs the row above, the `C(K, F)` row, and section 12's Tychonoff (b) and Stone-Weierstrass (c); [hint](../hints/27-functional.md) |
