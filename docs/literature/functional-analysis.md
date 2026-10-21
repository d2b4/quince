# Functional analysis, Fourier analysis and PDE

For sections 26, 27 and 28 of the concept map.

## Free texts and notes

- † Axler, *Measure, Integration & Real Analysis* (GTM 282, 2020), open
  access: Banach spaces and Hahn–Banach (chapter 6), Hilbert spaces,
  compact operators with their spectral theorem and singular value
  decomposition (chapter 10), Fourier series and the Fourier transform
  (chapter 11).
- † MIT OCW 18.102, *Introduction to Functional Analysis* (2021),
  lecture 22: the Fredholm alternative and the spectral theorem for
  compact self-adjoint operators.
- † Schnaubelt, *Spectral Theory* (KIT lecture notes, 2023): the Fredholm
  alternative, spectral theorems for self-adjoint operators, holomorphic
  functional calculi.
- † Sørensen, *Functional Analysis 2* (LMU Munich, 2011/12), lecture log:
  Riesz–Schauder theory and the continuous functional calculus.
- † Shapiro, *MAT520 Lecture Notes* (Princeton, 2025): Banach algebras,
  C*-algebras, the continuous functional calculus.
- † Clément and Martin, *The Lax–Milgram Theorem: a detailed proof to be
  formalized in Coq*, Inria RR-8934 (2016), arXiv 1607.03618.
- † Warnick, *Cauchy–Kovalevskaya* (Cambridge Part III PDE notes); and
  Gantumur, *The method of majorants* (McGill MATH 580, lecture 3).

## Standard texts

- Bishop and Bridges, *Constructive Analysis* (1985): Hahn–Banach for
  separable spaces, constructively.
- Stein and Shakarchi, *Fourier Analysis*: convergence of Fourier series
  (chapter 2), the heat equation (chapter 4).
- Evans, *Partial Differential Equations*: Cauchy–Kowalevski (section
  4.6), Sobolev spaces (chapter 5), elliptic regularity (chapter 6),
  evolution equations (chapter 7).

## Proof ideas

- Uniform boundedness, open mapping, closed graph: each from the Baire
  category theorem.
- Bounded self-adjoint spectral theorem: define `p (A)` for polynomials,
  bound `‖p (A)‖` by the supremum of `|p|` on the spectrum, and extend to
  continuous functions by Weierstrass approximation.
- Fredholm alternative: for compact `K`, `I - K` has finite-dimensional
  kernel and closed range, and is injective exactly when surjective.
- Gelfand's formula: the resolvent is holomorphic outside the spectrum,
  and its power series at infinity converges exactly beyond the spectral
  radius; Liouville makes the spectrum nonempty.
- Parseval: Fejér means converge uniformly for continuous functions, so
  the trigonometric polynomials are dense and the system is complete.
- Fourier inversion: smooth by a Gaussian of shrinking width, whose
  transform is again a Gaussian, and let the width go to zero.
- Weak solutions: the Dirichlet form is coercive on `H¹₀` by the Poincaré
  inequality, so Lax–Milgram gives existence and uniqueness.
- Cauchy–Kowalevski: compute the Taylor coefficients from the equation,
  and dominate them by a majorant problem solved in closed form. †
