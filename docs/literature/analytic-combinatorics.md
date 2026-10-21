# Analytic combinatorics

For section 30 of the concept map.

## Works

- † Flajolet and Sedgewick, *Analytic Combinatorics* (Cambridge, 2009),
  free online from the book's site (ac.cs.princeton.edu): the symbolic
  method (chapters I–III), complex asymptotics (IV–V), singularity
  analysis (VI–VII), saddle points (VIII), limit laws (IX); formal power
  series and Lagrange inversion (appendix A), complex analysis and the
  Gamma function (appendix B).
- † Yorgey, *Combinatorial Species and Labelled Structures* (PhD thesis,
  University of Pennsylvania, 2014): species ported to a constructive type
  theory, with homotopy type theory handling finiteness and equality.
- † Eberl, "Stirling's formula", Isabelle AFP (2016).
- † Chaieb, formal power series in Isabelle/HOL.
- Flajolet and Odlyzko, "Singularity analysis of generating functions",
  SIAM J. Discrete Math. 3 (1990).

## Proof ideas

- The symbolic method: each construction is a type former (sum, product,
  lists, quotients by symmetry), and its generating function follows by
  counting the fibres of the size map.
- Cauchy–Hadamard: the radius is `1 / limsup |aₙ|^(1/n)`, so the
  coefficients grow like `ρ⁻ⁿ` up to subexponential factors.
- Saddle-point bound: for non-negative coefficients, `aₙ rⁿ ≤ f (r)` for
  every `r` inside the radius; minimise over `r`.
- Singularity analysis: integrate on a Hankel contour around the dominant
  singularity, where the scale `(1 - z)^(-α)` has known coefficients
  `nᵅ⁻¹ / Γ (α)`.
- Stirling's formula: Laplace's method on `Γ (n + 1) = ∫ xⁿ e⁻ˣ`, around
  its maximum at `x = n`, with the Gaussian integral.
