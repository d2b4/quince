# 29. Synthetic and categorical differential geometry (`theories/Synthetic/`)

Long-run. Each node is split into sub-nodes before work starts. The
Kock–Lawvere axiom contradicts excluded middle and needs nonzero
nilsquares, so no file here takes `ExcludedMiddle`, and its line is not
section 2's reals (row (0) proves why). The axiom is a section hypothesis
on a commutative ring; rows (c) to (e) give it models and a second axiom
system that implies it. The abstract categorical rows land in
`Categories/`, their instances in `Differential/`. References are in
[../literature/synthetic-and-categorical.md](../literature/synthetic-and-categorical.md).

| Node | State | Sources |
| --- | --- | --- |
| SDG (0): the constructed reals have no nonzero nilsquare: `x² = 0` gives `¬ (x # 0)`, so `x = 0` by tightness; so the line of the Kock–Lawvere axiom is a larger ring | absent | Original; needs section 2's cuts and section 9's constructive ordered field; [hint](../hints/29-synthetic-geometry.md) |
| SDG (a): the Kock–Lawvere axiom as a hypothesis on a commutative ring `R`; the derivative as the unique coefficient; the sum, product and chain rules; Taylor's formula on higher infinitesimal neighbourhoods | absent | Original, following Kock, *Synthetic Differential Geometry*, 2nd ed. (2006), part I; Brasca and Clemente, arXiv 2603.17457 (Lean), for shapes; needs section 1's ring predicates; [hint](../hints/29-synthetic-geometry.md) |
| SDG (b): microlinear types; tangent bundles as maps out of `D`; vector fields as infinitesimal flows | absent | Original, following Kock, sections I.6 to I.8, and Appendix D for microlinearity; needs (a), and section 9's Weil algebras for microlinearity; [hint](../hints/29-synthetic-geometry.md) |
| SDG (c): a model: presheaves on finitely presented commutative rings, as a category of presentations; the line the forgetful presheaf and `D` the representable of `Z[ε]`; `R × R ≅ R^D` by the Yoneda lemma, and likewise for every Weil algebra | absent | Original; Kock, part III, for such models; needs section 7's presheaves and Yoneda, section 9's Presented commutative rings, Finitely presented algebras and Weil algebras; [hint](../hints/29-synthetic-geometry.md) |
| SDG (d): smooth models, from C^∞-rings: the line is the forgetful functor on Weil algebras over the reals, then on germ-determined C^∞-rings with sheaves; it is an Archimedean local C^∞-ring and has a local map to the Dedekind reals; a far target | absent | Original, following Dubuc, Cahiers 20 (1979), Bunge and Dubuc, Cahiers 27 (1986), Kock, part III, and Joyce, arXiv 1001.0023, section 2; needs (c); [hint](../hints/29-synthetic-geometry.md) |
| SDG (e): synthetic algebraic geometry: a local ring, synthetic quasi-coherence and Zariski-local choice as hypotheses; the Kock–Lawvere axiom for Weil algebras as a case of synthetic quasi-coherence | absent | Original, following Cherubini, Coquand and Hutzler, MSCS 34 (2024), arXiv 2307.00073, and Myers, arXiv 2205.15887, Remark 4.1.6, for the Kock–Lawvere case; needs (a) and section 9's Presented commutative rings and Weil algebras; [hint](../hints/29-synthetic-geometry.md) |
| Modal differential geometry over the kernel's `Modalities`: formal disks; étale maps | absent | Original, following Wellen (Cherubini), PhD thesis (KIT, 2017), Cherubini, arXiv 1806.05966, Cherubini and Rijke, arXiv 2003.09713, and Myers, arXiv 2205.15887; needs only section 0's kernel; [hint](../hints/29-synthetic-geometry.md) |
| Cartesian differential categories; smooth maps between Euclidean spaces an instance; section 16's reverse-mode rows as a reverse derivative | absent | `Categories/`, the instance in `Differential/`. Original, following Blute, Cockett and Seely, TAC 22 (2009), and Cockett et al., arXiv 1910.07065, for the reverse derivative; needs section 7's products and section 24's open-subsets row; [hint](../hints/29-synthetic-geometry.md) |
| Tangent categories; smooth manifolds an instance; Cartesian differential categories give tangent categories | absent | `Categories/`, the instance in `Differential/`. Original, following Cockett and Cruttwell, ACS 22 (2014); needs the row above and section 24's manifolds; [hint](../hints/29-synthetic-geometry.md) |
