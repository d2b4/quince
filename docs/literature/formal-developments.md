# Formal developments in other provers, for statement shapes

None of these is ported. A row that names one uses it for the shape of a
statement only, unless a batch passes it through the license gate
([../standards/licensing.md](../standards/licensing.md)). No Rocq
development was found on 2026-10-21 for complex analysis, analytic
combinatorics, the central limit theorem, Fourier analysis or synthetic
differential geometry, apart from a small repository, `bollu/diffgeo`,
whose scope was not checked.

## Rocq and Coq

- † Boldo, Clément, Faissole, Martin and Mayero, "A Coq formal proof of
  the Lax–Milgram theorem", CPP 2017.
- † The FTA project (Geuvers, Wiedijk, Zwanenburg and others, Nijmegen):
  a constructive fundamental theorem of algebra, the origin of C-CoRN.
- Coquelicot (Boldo, Lelay and Melquiond): differentiation over normed
  modules (`filterdiff`).

## Isabelle

- † Avigad, Hölzl and Serafin: the central limit theorem (JAR 2017).
- † Li and Paulson: the residue theorem, the argument principle and
  Rouché's theorem (ITP 2016).
- † Paulson: AFP entry `Fourier`, ported from HOL Light.
- † Eberl: AFP entry `Stirling_Formula`.
- † Immler and Zhan: AFP entry `Smooth_Manifolds`.
- † Chaieb: formal power series.

## Lean

- † Mathlib: `Analysis.Calculus.FDeriv`, `Analysis.Fourier.Inversion`,
  `Analysis.Normed.Algebra.GelfandFormula`.
- † Degenne: `testing_lower_bounds`.
- † Brasca and Clemente: synthetic differential geometry, arXiv
  2603.17457.
- † Stokes's theorem for singular cubes, arXiv 2605.01028 (a preprint).
- † Armstrong and Kempe: De Giorgi–Nash–Moser with Sobolev spaces, arXiv
  2604.05984; the Gagliardo–Nirenberg–Sobolev inequality, ITP 2024.
