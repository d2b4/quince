# 28. Partial differential equations and geometric analysis (`theories/PDE/`)

Long-run. Each node is split into sub-nodes before work starts. The
one-dimensional cases come first, because section 12's Hilbert spaces (c) row (Lax–Milgram)
and section 6's `L²` already exist. References are in
[../literature/functional-analysis.md](../literature/functional-analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| Sobolev spaces on an interval: weak derivatives; `H¹ (0, 1)` and `H¹₀`, Hilbert spaces; the Poincaré inequality; `H¹ ⊂ C [0, 1]` | absent | Original, following Evans, *Partial Differential Equations*, chapter 5, and Clément and Martin, Inria RR-8934 (2016); needs section 6's `L²` and section 12's Hilbert spaces |
| The Dirichlet problem on an interval: weak solutions by Lax–Milgram; regularity, `u ∈ C²` for continuous `f` | absent | Original, following Evans, chapter 6; Boldo, Clément, Faissole, Martin and Mayero's Coq Lax–Milgram (CPP 2017) for shapes; needs the row above and section 12's Hilbert spaces (c) row (Lax–Milgram) |
| The heat equation on an interval by Fourier series: existence; uniqueness by an energy estimate | absent | Original, following Stein and Shakarchi, *Fourier Analysis*, chapter 4; needs section 26's Fourier series (b) |
| The Cauchy–Kowalevski theorem by majorants | absent | Original, following Warnick's Cambridge Part III notes and Evans, section 4.6; needs power series in several variables |
| Sobolev spaces on domains of `R`ⁿ; the Gagliardo–Nirenberg–Sobolev inequality; elliptic regularity; semigroups and evolution equations. Far targets | absent | Original, following Evans, chapters 5–7; the Lean formalisations of the inequality (ITP 2024) and of De Giorgi–Nash–Moser (arXiv 2604.05984) for shapes |
