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
| Normed spaces (a): normed real vector spaces over section 9's modules; Banach spaces; section 12's Hilbert spaces, `R`ⁿ and `C` as instances; bounded linear maps and the operator norm; `L(E, F)` complete for complete `F` | absent | Original, following Axler, *Measure, Integration & Real Analysis* (2020), chapter 6; Mathlib's `Analysis.Normed` for shapes |
| Normed spaces (b): bounded multilinear maps; `L(E, L(E, F))` and the bilinear maps; finite-dimensional normed spaces complete, and all norms on `R`ⁿ equivalent | absent | Original, following Dieudonné, *Foundations of Modern Analysis*, chapter V; needs (a), section 12's compact metric spaces and section 16's multilinear maps |
| Hahn–Banach (a): for separable normed spaces, with dependent choice | absent | Original, following Bishop and Bridges, *Constructive Analysis* (1985), chapter 7, and Axler, chapter 6; needs normed spaces (a) |
| Hahn–Banach (b): for any normed space, with the Boolean prime ideal theorem as a hypothesis | absent | Original; the theorem follows from that principle (Luxemburg, 1962) and is strictly weaker (Pincus, 1974); needs (a) |
| The uniform boundedness principle; the open mapping and closed graph theorems | absent | Original, following Axler, chapter 6; needs section 12's Baire row |
| Compact operators; the spectral theorem for compact self-adjoint operators; the Fredholm alternative | absent | Original, following Axler, chapter 10, and MIT OCW 18.102 (2021), lecture 22; needs section 12's Hilbert spaces |
| Bounded self-adjoint operators: the continuous functional calculus by polynomial approximation; the spectral theorem | absent | Original, following Sørensen's LMU notes (2011/12) and Schnaubelt's KIT notes (2023); needs section 12's Weierstrass approximation |
| Banach algebras: the spectrum nonempty and compact; Gelfand's spectral radius formula | absent | Original, following Shapiro's Princeton MAT520 notes (2025); Mathlib's `GelfandFormula` for shapes; needs section 25's Liouville row and Hahn–Banach |
| Gelfand duality for commutative C*-algebras; the holomorphic functional calculus. Far targets | absent | Original, following Schnaubelt; needs the row above |
