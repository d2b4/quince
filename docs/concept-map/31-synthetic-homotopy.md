# 31. Synthetic homotopy theory (`theories/SyntheticHomotopy/`)

Added by the owner's decision of 2026-10-22 on synthetic homotopy
theory. The algebraic top of Coq-HoTT's `Homotopy` (`HomotopyGroup`,
`ClassifyingSpace`, `EMSpace`, `Hopf`, `PiSpheres`,
`WhiteheadsPrinciple`, `Bouquet`) is re-proved here onto Quince's
groups; the rest of the kernel line stays (known defect S0-1 moved the
line on 2026-10-22: [kernel.md](../standards/kernel.md)). Rows are
in dependency order; each is marked "synthetic homotopy decision
2026-10-22", which [selecting-sources.md](../process/selecting-sources.md)
orders after the rows of the owner decision of 2026-10-22 (21 when made, 23 since Group structure (b) split).

| Node | State | Sources |
| --- | --- | --- |
| Homotopy groups (a): `π_n` of a pointed type, a pointed set for `n = 0`, a group on `Hierarchy/AlgebraStructures`' `Group` for `n ≥ 1`, abelian (its `AbGroup`) for `n ≥ 2`; functoriality; (a2), the long exact sequence, split off 2026-10-23 | present | Quince `SyntheticHomotopy/LoopsFunctor`, `Pi1`, `HomotopyGroup`; re-proved from Coq-HoTT `Homotopy/HomotopyGroup`; commutativity from the kernel's `eckmann_hilton` (`Basics/PathGroupoids`), not re-proved; synthetic homotopy decision 2026-10-22 |
| Homotopy groups (a2): the long exact sequence of a fibration, exact as pointed sets at every place and as groups at `π_(n+1)` of the total space; (a3), the connecting map a homomorphism, split off 2026-10-23 | present | Quince `SyntheticHomotopy/HomotopyLES`, `HomotopyLESGroups`; re-proved from Coq-HoTT `Homotopy/HomotopyGroup` (section `PiLES`) over the kernel's `Homotopy/ExactSequence`; synthetic homotopy decision 2026-10-22 |
| Homotopy groups (a3): the connecting map `π_(n+2) Y -> π_(n+1) F` a homomorphism, the connecting map being the loops of the one below; exactness as groups at `π_(n+1) F` and `π_(n+2) Y` | present | Quince `SyntheticHomotopy/HomotopyLESGroups` (original), with `LoopsFunctor`'s unfolding (Coq-HoTT `Pointed/Loops`) and `HomotopyLES`'s connecting map; synthetic homotopy decision 2026-10-22 |
| Homotopy groups (b): the classifying space `B G` of a group, built from the kernel's higher inductive types; its eliminators, connectedness, `loops (B G) <~> G` and `π_1 (B G) ≅ G`; `B G` as a higher group (`Algebra/OoGroup`); (b2), split off 2026-10-23 | present | Quince `SyntheticHomotopy/ClassifyingSpace`, `ClassifyingSpaceLoops`; re-proved from Coq-HoTT `Homotopy/ClassifyingSpace/Core` (773 lines), the construction original; synthetic homotopy decision 2026-10-22 |
| Homotopy groups (c): Whitehead's principle for truncated types; `π_k` of spheres below their dimension, `π_1 S¹ = ℤ`; `π_k X` trivial below the connectivity and above the truncation level of `X` | present | Quince `SyntheticHomotopy/WhiteheadsPrinciple`, `PiSpheres`; re-proved from Coq-HoTT `Homotopy/WhiteheadsPrinciple` (114 lines), `PiSpheres` (143, `Pi1S1` and the vanishing in `Pi3S2`); `π_n S^n`, `n ≥ 2`, and `π_3 S²` moved to (d); synthetic homotopy decision 2026-10-22 |
| Homotopy groups (b2): maps between classifying spaces, `B` a functor; pointed maps `B G ->* B H` as homomorphisms; a pointed connected 1-type as `B (π_1 X)`, the node's coherence check with `Algebra/OoGroup` | absent | Coq-HoTT `Homotopy/ClassifyingSpace/Core` (from `pClassifyingSpace_rec`), `Maps` (241 lines), re-proved; needs (b), and Whitehead's principle from (c); synthetic homotopy decision 2026-10-22 |
| Homotopy groups (d): Eilenberg–Mac Lane spaces `K(G, n)`, the Hopf fibration, `π_n S^n ≅ ℤ` for `n ≥ 2` and `π_3 S² ≅ ℤ` (from (c), 2026-10-23), bouquets of circles and free groups | absent | Coq-HoTT `Homotopy/EMSpace` (425 lines), `Hopf` (181), `PiSpheres` (sections `Pi2S2` to `Pi3S2`), `Bouquet` (76, `FreeGroup`), re-proved; needs (b), (b2), (c); synthetic homotopy decision 2026-10-22 |
| Eckmann–Hilton 3-loops: for `s : Ω² A`, the 3-loop of `Ω³ A` that `eckmann_hilton s s` gives through `Ω (Ω A, s @ s) ≃ Ω³ A`; the argument itself is the kernel's (known defect S31-2, fixed 2026-10-23) | absent | agda-unimath `eckmann-hilton-argument`, `double-loop-spaces` (`pointed-equiv-2-loop-pointed-identity`); over the kernel's `Basics/PathGroupoids` (`eckmann_hilton`, `concat_concat2`) and `Homotopy/Syllepsis` (`eh`, `eh_V`); synthetic homotopy decision 2026-10-22 |
| Descent for the circle and its universal cover | absent | agda-unimath `descent-circle`, `universal-cover-circle`; HoTT Book §8.1; needs the kernel only; synthetic homotopy decision 2026-10-22 |
| Descent and the flattening lemma for pushouts and sequential colimits | absent | agda-unimath `descent-pushouts`, `flattening-lemma-pushouts`, `descent-sequential-colimits`; HoTT Book §6.12; needs the kernel only; synthetic homotopy decision 2026-10-22 |
| Cofibers of maps and coequalizers | absent | agda-unimath `cofibers-of-maps`, `coequalizers`; needs the kernel only; synthetic homotopy decision 2026-10-22 |
| Acyclic maps and types; Hatcher's acyclic type | absent | agda-unimath `acyclic-types`, `hatchers-acyclic-type`; needs Homotopy groups (a)–(d); synthetic homotopy decision 2026-10-22 |
| Prespectra and spectra | absent | agda-unimath `prespectra`, `spectra`; needs Homotopy groups (a)–(d); synthetic homotopy decision 2026-10-22 |
