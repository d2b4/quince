# 30. Analytic combinatorics (`theories/AnalyticCombinatorics/`)

Long-run. Each node is split into sub-nodes before work starts. The
symbolic method and the real asymptotics need no complex analysis, so
they come first. General reference: Flajolet and Sedgewick, *Analytic
Combinatorics* (2009). References are in
[../literature/analytic-combinatorics.md](../literature/analytic-combinatorics.md).

| Node | State | Sources |
| --- | --- | --- |
| Formal power series over a commutative ring: the ring, coefficients, order; the inverse when the constant term is a unit; composition when the inner series has none; the formal derivative | absent | Original, following Flajolet and Sedgewick, appendix A.5; Chaieb's Isabelle formal power series for shapes; section 9's polynomials as the pattern |
| Combinatorial classes (a): a class as a type with a size map and finitely many objects of each size; the counting sequence and ordinary generating function; sum, product and sequence | absent | Original, following Flajolet and Sedgewick, chapter I; needs section 4's finite types and counting |
| Combinatorial classes (b): labelled classes and exponential generating functions; the labelled product; set as `exp` and cycle as `log`; permutations, set partitions, surjections | absent | Original, following chapter II; Yorgey, *Combinatorial Species and Labelled Structures* (PhD thesis, 2014), for finite sets in HoTT; needs (a), section 4's binomials and section 2's rationals |
| Combinatorial classes (c): unlabelled multiset, powerset and cycle through the Pólya exponential; integer partitions | absent | Original, following chapter I; needs (a) and section 10's totient |
| Lagrange inversion; Catalan trees and Cayley's `nⁿ⁻¹` labelled trees | absent | Original, following appendix A.6; needs the formal power series row and (b) |
| Parameters and bivariate generating functions: the mean and variance of a parameter from derivatives at `u = 1` | absent | Original, following chapter III; needs (a) |
| Real asymptotics: exponential growth as the inverse radius (Cauchy–Hadamard); saddle-point bounds `[zⁿ] f ≤ f (r) / rⁿ` for non-negative coefficients | absent | Original, following chapters IV and VIII; needs section 5's power series (a) |
| Meromorphic asymptotics: Pringsheim's theorem; rational and meromorphic generating functions; Fibonacci, derangements, surjections | absent | Original, following chapters IV–V; needs section 25's residue row |
| Singularity analysis: Δ-domains, the Hankel contour, the coefficients of `(1 - z)^(-α)`, the transfer theorems; Catalan numbers `~ 4ⁿ / (√π n^(3/2))` | absent | Original, following chapter VI and Flajolet and Odlyzko, SIAM J. Discrete Math. 3 (1990); needs section 5's Gamma function and section 25 |
| The saddle-point method; limit laws by the quasi-powers theorem. Far targets | absent | Original, following chapters VIII–IX; needs section 5's Gaussian row and section 6's convergence in distribution |
