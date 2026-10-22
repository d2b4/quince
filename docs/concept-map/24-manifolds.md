# 24. Calculus on manifolds (`theories/Differential/`)

Long-run. Each node is split into sub-nodes before work starts.
Differential forms, Stokes's theorem in its forms (Green, divergence,
generalised), manifolds, Frobenius and de Rham. References are in
[../literature/analysis.md](../literature/analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| Calculus on open subsets of `R`ⁿ: section 5's and section 16's rows restated on an open set; smooth maps closed under composition | absent | Original, following Lebl, *Basic Analysis II* (v6.3), 8.3.7, 8.4.6, 8.6.1, and Sjamaar, *Manifolds and Differential Forms* (2017), B.2; needs section 16's tensor calculus (b′) and section 5's calculus on `R`ⁿ; [hint](../hints/24-manifolds.md) |
| Integration on `R`ⁿ (b): change of variables for a C¹ diffeomorphism between open sets | absent | Original, following Sjamaar, B.9, and Lebl, *Basic Analysis II* (v6.3), 10.7.2; needs section 13's integration on `R`ⁿ (a), section 12's compact metric spaces and the open-subsets row; [hint](../hints/24-manifolds.md) |
| Differential forms on `R`ⁿ: forms as fields of alternating maps; the wedge product; the exterior derivative, `d ∘ d = 0`; pullback, commuting with `d` | absent | Original, following Sjamaar, *Manifolds and Differential Forms* (2017), 2.1, 2.6, 3.10, 3.11, 7.16, and Spivak, *Calculus on Manifolds*, chapter 4; needs the open-subsets row and section 16's alternating maps; [hint](../hints/24-manifolds.md) |
| Stokes's theorem for chains: singular cubes; the integral of a form over a chain; Stokes; Green's theorem and the divergence theorem on boxes as cases | absent | Original, following Sjamaar, 5.11 and Exercise 5.6, and Spivak, chapter 4; arXiv 2605.01028 (Lean, Stokes for singular cubes) for shapes; needs the forms row, section 13's integration on `R`ⁿ (a) and section 5's FTC; [hint](../hints/24-manifolds.md) |
| The Poincaré lemma on star-shaped open sets | absent | Original, following Sjamaar, 10.7, 10.8, 10.17, Exercise 10.3, and Spivak, chapter 4; needs the forms row and section 5's parametric integrals; [hint](../hints/24-manifolds.md) |
| Smooth manifolds: charts and atlases; smooth maps; tangent and cotangent spaces; vector fields; partitions of unity | absent | Original, following Lee, *Introduction to Smooth Manifolds*, and Michor, *Topics in Differential Geometry*, 1.1–1.8, 3.1–3.4; the Isabelle AFP entry `Smooth_Manifolds` (Immler and Zhan) for shapes; needs the open-subsets row and section 12's topological spaces; [hint](../hints/24-manifolds.md) |
| Stokes's theorem on compact oriented manifolds with boundary; the divergence theorem | absent | Original, following Lee, chapter 16, Sjamaar, 9.9, and Michor, 10.11; needs partitions of unity and the integration on `R`ⁿ (b) row; [hint](../hints/24-manifolds.md) |
| The Frobenius theorem | absent | Original, following Lee, chapter 19, and Michor, 3.16–3.20; needs section 23's flows and inverse function rows; [hint](../hints/24-manifolds.md) |
| De Rham cohomology and its homotopy invariance; the de Rham theorem a far target | absent | Original, following Bott and Tu, *Differential Forms in Algebraic Topology*, and Michor, 11.1, 11.4, 11.11; Sjamaar, 10.8; needs the Poincaré lemma, and the smooth manifolds row for manifolds; [hint](../hints/24-manifolds.md) |
