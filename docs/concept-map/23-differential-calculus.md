# 23. Differential calculus in normed spaces (`theories/Differential/`)

Long-run. Each node is split into sub-nodes before work starts. Section 5
has the derivative as a linear map on `R`ⁿ and section 16 its higher
derivatives as multilinear forms; this section replaces `R`ⁿ by a normed
space, so `R`ⁿ becomes a case. It covers the inverse and implicit
function theorems, the calculus of variations and infinite-dimensional
calculus. References are in
[../literature/analysis.md](../literature/analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| The Fréchet derivative between normed spaces; the chain rule; derivatives of bounded linear and bilinear maps; agreement with section 5's derivative on `R`ⁿ | absent | Original, following Dieudonné, *Foundations of Modern Analysis*, chapter VIII; Coquelicot's `filterdiff` and Mathlib's `FDeriv` for shapes; needs section 27's normed spaces (a) |
| The mean value inequality; the inverse and implicit function theorems in Banach spaces by the contraction principle; `R`ⁿ as the case | absent | Original, following Dieudonné, chapter X, and Lebl, *Basic Analysis II*; needs the row above and section 12's Banach fixed-point row |
| Higher derivatives as bounded multilinear maps; Schwarz's symmetry; Taylor's formula with integral remainder | absent | Original, following Cartan, *Differential Calculus*, part I; needs section 27's normed spaces (b); section 16's tensor calculus is the `R`ⁿ case |
| Faà di Bruno's formula for the derivatives of a composite, indexed by set partitions | absent | Original; needs the row above and set partitions, in `Combinatorics/` so that section 30's labelled classes share them |
| Calculus of variations (a): Gâteaux and Fréchet derivatives of functionals; `C¹ [a, b]` as a Banach space; the first variation; the fundamental lemma; the Euler–Lagrange equation | absent | Original, following Gelfand and Fomin, *Calculus of Variations*, chapters 1–2; needs the Fréchet row and section 5's parametric integrals |
| Calculus of variations (b): the second variation and Legendre's condition; Lagrange multipliers; the `L²` gradient of a functional as a Riesz representative | absent | Original, following Gelfand and Fomin, chapters 2 and 5; needs (a), the implicit function row and section 12's Riesz representation |
| The direct method: minimising sequences; bounded sets of a separable Hilbert space weakly sequentially compact; a weakly lower semicontinuous coercive functional has a minimiser | absent | Original, following Schmidt's Hamburg lecture notes (2020) and Garguichevich et al. (2006); needs section 12's Hilbert spaces and countable choice as a hypothesis |
| Operators: the Neumann series; the invertible operators open, and inversion differentiable with derivative `H ↦ -A⁻¹ H A⁻¹` | absent | Original, following Lang, *Real and Functional Analysis*, chapter IV; needs the Fréchet row |
| Picard–Lindelöf in `C [a, b]`; differentiable dependence on initial data; flows of vector fields | absent | Original, following Dieudonné, chapter X; needs the inverse function row |
| Infinite-dimensional geometry: Banach manifolds; Fréchet spaces, convenient calculus and mapping spaces; the Nash–Moser theorem. Far targets | absent | Original, following Lang, *Fundamentals of Differential Geometry*, Kriegl and Michor, *The Convenient Setting of Global Analysis* (1997), and Hamilton, Bull. AMS 7 (1982) |
