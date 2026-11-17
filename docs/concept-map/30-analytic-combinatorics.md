# 30. Analytic combinatorics (`theories/AnalyticCombinatorics/`)

Long-run. Each node is split into sub-nodes before work starts. The
symbolic method and the real asymptotics need no complex analysis, so
they come first. General reference: Flajolet and Sedgewick, *Analytic
Combinatorics* (2009). References are in
[../literature/analytic-combinatorics.md](../literature/analytic-combinatorics.md).

| Node | State | Sources |
| --- | --- | --- |
| Formal power series (f1): over a commutative ring, the series as its coefficients; sum, the convolution product, the commutative ring; constants a ring map, `z·f` the shift, `f = f₀ + z·tail f` | present | Quince `AnalyticCombinatorics/FormalPowerSeries`, `FpsRing`; original, following Flajolet and Sedgewick, appendix A.5, (11), pp. 730–731, and (9), p. 19; split 2026-11-17; [hint](../hints/30-analytic-combinatorics.md) |
| Formal power series (f2): order as "all coefficients below `d` vanish", equality below an index; the quasi-inverse `Q(h)(1 − h) = 1` for `h₀ = 0`; `f` invertible exactly when `f₀` is a unit | present | Quince `AnalyticCombinatorics/FpsOrder`, `FpsInverse`; original, following Flajolet and Sedgewick, appendix A.5, p. 731; needs (f1); [hint](../hints/30-analytic-combinatorics.md) |
| Formal power series (f3): composition `f∘g` for `g₀ = 0`, a ring map in `f`, `z` its unit on both sides, associative | absent | Original, following Flajolet and Sedgewick, appendix A.5, p. 731; needs (f2); [hint](../hints/30-analytic-combinatorics.md) |
| Formal power series (f4): the formal derivative; sums, Leibniz, powers, inverses and the chain rule | absent | Original, after Flajolet and Sedgewick, appendix A.5, p. 731, which names it without a formula; needs (f3); [hint](../hints/30-analytic-combinatorics.md) |
| Formal power series (f5): over a field of characteristic zero, uniqueness for `X' = a·X`; `exp` and `lg`, `exp∘(a + b) = (exp∘a)(exp∘b)`, `exp∘lg = geom`, and the book's `log(exp(zf)) = zf`, `exp(log(1 + zf)) = 1 + zf` | absent | Original, following Flajolet and Sedgewick, appendix A.5, p. 731; needs (f4); [hint](../hints/30-analytic-combinatorics.md) |
| Combinatorial classes (a): a class as a type with a size map and finitely many objects of each size; the counting sequence and ordinary generating function; sum, product and sequence | absent | Original, following Flajolet and Sedgewick, chapter I; needs section 4's finite types and counting; [hint](../hints/30-analytic-combinatorics.md) |
| Combinatorial classes (b): labelled classes and exponential generating functions; the labelled product; set as `exp` and cycle as `log`; permutations, set partitions, surjections | absent | Original, following chapter II; Yorgey, *Combinatorial Species and Labelled Structures* (PhD thesis, 2014), for finite sets in HoTT; needs (a), section 4's binomials and section 2's rationals; [hint](../hints/30-analytic-combinatorics.md) |
| Combinatorial classes (c): unlabelled multiset, powerset and cycle through the Pólya exponential; integer partitions | absent | Original, following chapter I; needs (a) and section 10's totient; [hint](../hints/30-analytic-combinatorics.md) |
| Lagrange inversion; Catalan trees and Cayley's `nⁿ⁻¹` labelled trees | absent | Original, following appendix A.6; needs the formal power series row and (b); [hint](../hints/30-analytic-combinatorics.md) |
| Parameters and bivariate generating functions: the mean and variance of a parameter from derivatives at `u = 1` | absent | Original, following chapter III; needs (a); [hint](../hints/30-analytic-combinatorics.md) |
| Real asymptotics: exponential growth as the inverse radius (Cauchy–Hadamard); saddle-point bounds `[zⁿ] f ≤ f (r) / rⁿ` for non-negative coefficients | absent | Original, following chapters IV and VIII; needs section 5's power series (a); [hint](../hints/30-analytic-combinatorics.md) |
| Meromorphic asymptotics: Pringsheim's theorem; rational and meromorphic generating functions; Fibonacci, derangements, surjections | absent | Original, following chapters IV–V; needs section 25's residue row; [hint](../hints/30-analytic-combinatorics.md) |
| Singularity analysis: Δ-domains, the Hankel contour, the coefficients of `(1 - z)^(-α)`, the transfer theorems; Catalan numbers `~ 4ⁿ / (√π n^(3/2))` | absent | Original, following chapter VI and Flajolet and Odlyzko, SIAM J. Discrete Math. 3 (1990); needs section 5's Gamma function and section 25; [hint](../hints/30-analytic-combinatorics.md) |
| The saddle-point method; limit laws by the quasi-powers theorem. Far targets | absent | Original, following chapters VIII–IX; needs section 5's Gaussian row and section 6's convergence in distribution; [hint](../hints/30-analytic-combinatorics.md) |
