# 24. Calculus on manifolds (`theories/Differential/`)

Long-run. Each node is split into sub-nodes before work starts.
Differential forms, Stokes's theorem in its forms (Green, divergence,
generalised), manifolds, Frobenius and de Rham. References are in
[../literature/analysis.md](../literature/analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| Calculus on open subsets of `R`ⁿ: section 5's and section 16's rows restated on an open set; smooth maps closed under composition | absent | Original; section 16's tensor calculus (b) covers all of `R`ⁿ only; needs section 23's Fréchet row |
| Integration on `R`ⁿ (b): change of variables for a C¹ diffeomorphism between open sets | absent | Original, following Lebl, *Basic Analysis II*; needs section 13's integration on `R`ⁿ (a) and section 23's inverse function row |
| Differential forms on `R`ⁿ: forms as fields of alternating maps; the wedge product; the exterior derivative, `d ∘ d = 0`; pullback, commuting with `d` | absent | Original, following Sjamaar, *Manifolds and Differential Forms* (2017), and Spivak, *Calculus on Manifolds*, chapter 4; needs the row above and section 16's alternating maps and exterior algebra |
| Stokes's theorem for chains: singular cubes; the integral of a form over a chain; Stokes; Green's theorem and the divergence theorem on boxes as cases | absent | Original, following Spivak, chapter 4; arXiv 2605.01028 (Lean, Stokes for singular cubes) for shapes; needs section 13's integration on `R`ⁿ (a) and section 5's FTC |
| The Poincaré lemma on star-shaped open sets | absent | Original, following Spivak, chapter 4; needs the forms row |
| Smooth manifolds: charts and atlases; smooth maps; tangent and cotangent spaces; vector fields; partitions of unity | absent | Original, following Lee, *Introduction to Smooth Manifolds*; the Isabelle AFP entry `Smooth_Manifolds` (Immler and Zhan) for shapes; needs the open-subsets row and section 12's topological spaces |
| Stokes's theorem on compact oriented manifolds with boundary; the divergence theorem | absent | Original, following Lee, chapter 16; needs partitions of unity and the integration on `R`ⁿ (b) row |
| The Frobenius theorem | absent | Original, following Lee, chapter 19; needs section 23's flows row |
| De Rham cohomology and its homotopy invariance; the de Rham theorem a far target | absent | Original, following Bott and Tu, *Differential Forms in Algebraic Topology*; needs the Poincaré lemma |
