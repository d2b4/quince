# 25. Complex analysis (`theories/Complex/`)

Long-run. Each node is split into sub-nodes before work starts. The
complex numbers and the complex exponential are section 5's rows, in
`Analysis/`; this section starts at holomorphic functions. References are
in [../literature/analysis.md](../literature/analysis.md).

| Node | State | Sources |
| --- | --- | --- |
| Holomorphic functions (a): limits in `C`, the complex derivative and its rules, polynomials, the Cauchy–Riemann equations both ways (split 2026-11-05) | present | Quince `Complex/CLimit`, `CDerivative`, `CauchyRiemann` (the converse under `ExcludedMiddle`); original, following Beck, Marchesi, Pixton and Sabalka, edition 1.6, Definition 2.2.1, Proposition 2.2.5, Theorem 2.3.1; [hint](../hints/25-complex.md) |
| Holomorphic functions (b): power series differentiable inside their radius, termwise; `exp` entire (split 2026-11-05) | present | Quince `Complex/CSeriesAlgebra`, `CPowerRemainder`, `CPowerDerivative`; original, following Beck, Theorem 8.1.2; [hint](../hints/25-complex.md) |
| Holomorphic functions (c): complex integrals; integrals along piecewise C¹ paths; the primitive and the bound; the circle (split 2026-11-05) | present | Quince `Complex/CIntegral`, `CPath`, `CPathIntegral`, `CPathPrimitive`, `CCircle` (existence, the primitive and the circle under `ExcludedMiddle`); original, following Beck, sections 4.1–4.2; reversing a path is not stated; [hint](../hints/25-complex.md) |
| Cauchy's theorem for a disc (Goursat) and the integral formula; holomorphic functions analytic; Cauchy's estimates | absent | Original, as above (Beck, Theorems 4.4.1 and 8.1.8, Corollary 8.1.13); Goursat following Tao, Math 246A Notes 3 (2016), Theorem 8; Li and Paulson, ITP 2016 (Isabelle), for shapes; needs the row above; [hint](../hints/25-complex.md) |
| Liouville's theorem; the identity theorem; the maximum modulus principle | absent | Original, as above (Beck, Corollary 5.3.4, Theorems 8.2.2 and 8.2.4); needs the row above; [hint](../hints/25-complex.md) |
| The fundamental theorem of algebra: by Liouville; and constructively, by Kneser's proof | absent | Original; the first proof following Beck, Theorem 5.3.2; the constructive proof following Geuvers, Wiedijk and Zwanenburg's Coq FTA project (C-CoRN), TYPES 2000, Lemmas 3–5; needs the row above for the first proof, section 5's intermediate value theorem for the second, section 9's polynomials for both; [hint](../hints/25-complex.md) |
| Laurent series; the residue theorem on a circle; the argument principle and Rouché's theorem | absent | Original, following Beck, Theorems 8.3.5, 9.2.2, 9.3.2 and 9.3.3; Li and Paulson for shapes; needs the Cauchy row and the identity theorem (row 3); [hint](../hints/25-complex.md) |
