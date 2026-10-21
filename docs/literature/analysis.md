# Analysis, topology, linear algebra and geometry

For sections 5, 11, 12, 13, 23, 24 and 25 of the concept map.

## Free texts

- † Axler, *Linear Algebra Done Right*, 4th ed. (Springer, 2024). Open
  access, CC BY-NC 4.0, on OAPEN. Rank–nullity and duality (chapter 3),
  the spectral theorem and the singular value decomposition (chapter 7),
  and a new chapter on multilinear algebra.
- † Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020). Open
  access on OAPEN. Product measures, Radon–Nikodym, Banach and Hilbert
  spaces; used again in [functional-analysis.md](functional-analysis.md).
- † Lebl, *Basic Analysis I* and *II*, free under a Creative Commons
  licence (jirka.org/ra). Sequences and Bolzano–Weierstrass, metric
  spaces and compactness, several-variable differentiation, the
  multivariable Riemann integral and a basic Green's theorem.
- † Sjamaar, *Manifolds and Differential Forms* (Cornell, 2017), free for
  personal copies. Forms, pullback, the exterior derivative, Stokes's
  theorem, the Poincaré lemma.
- Beck, Marchesi, Pixton and Sabalka, *A First Course in Complex
  Analysis*, free online. Holomorphic functions through the residue
  theorem.

## Standard texts

- Dieudonné, *Foundations of Modern Analysis*: normed spaces (chapter V),
  the derivative in Banach spaces (VIII), the inverse function theorem and
  differential equations (X).
- Cartan, *Differential Calculus*: higher derivatives and Taylor's formula
  in Banach spaces.
- Lang, *Real and Functional Analysis* and *Fundamentals of Differential
  Geometry*: operators, Banach manifolds.
- Gelfand and Fomin, *Calculus of Variations*: the first and second
  variation, Euler–Lagrange, constraints.
- Spivak, *Calculus on Manifolds*: integration in `R`ⁿ (chapter 3), forms
  and Stokes for chains (chapter 4).
- Lee, *Introduction to Smooth Manifolds*: manifolds, Stokes, Frobenius.
- Bott and Tu, *Differential Forms in Algebraic Topology*: de Rham
  cohomology.
- Munkres, *Topology*: Tychonoff, Urysohn, Tietze.
- Ahlfors, *Complex Analysis*.
- Tao, *An Introduction to Measure Theory* (AMS, 2011): the Carathéodory
  extension theorem.
- Rudin, *Real and Complex Analysis*, chapter 6: Radon–Nikodym.
- Kriegl and Michor, *The Convenient Setting of Global Analysis* (AMS,
  1997), † author-hosted PDF; Hamilton, "The inverse function theorem of
  Nash and Moser", Bull. AMS 7 (1982).
- † Lecture notes on the direct method: Schmidt, *Calculus of Variations*
  (Hamburg, 2020); Garguichevich, Gariboldi, Marangunic and Pallara,
  *Direct Methods in the Calculus of Variations* (2006).

## Proof ideas

- Radon–Nikodym (von Neumann): `f ↦ ∫ f dν` is a bounded functional on
  `L² (μ + ν)`; its Riesz representative gives the density.
- Inverse function theorem: near `x₀`, `y ↦ x + Df(x₀)⁻¹ (y - f x)` is a
  contraction, and its fixed point inverts `f`.
- Change of variables: true for linear maps by determinants, then for
  `C¹` maps locally, by the inverse function theorem and small boxes.
- Stokes for chains: pull the form back to the unit cube, then Fubini and
  the fundamental theorem of calculus; no change of variables is needed.
- Poincaré lemma: a homotopy operator built from the contraction of a
  star-shaped set to its centre.
- Direct method: a minimising sequence, a weakly convergent subsequence,
  and lower semicontinuity at the limit. †
- FTA, constructively (Kneser): a sequence of approximate roots, each
  shrinking `|p|` by a fixed factor, with no minimum of `|p|` chosen. †
- Bolzano–Weierstrass: bisect the interval, keeping a half with
  infinitely many terms; deciding which half needs excluded middle.
