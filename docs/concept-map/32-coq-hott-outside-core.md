# 32. Coq-HoTT outside the closed core (by subject, under `theories/`)

Added by the owner's decision of 2026-10-23 on the kernel line: the
kernel is the closed core of Coq-HoTT, and a module of a kernel
directory that the core does not use is re-proved
([kernel.md](../standards/kernel.md), "The closed core"). The modules,
with their lines and Quince's use, are `scripts/kernel_outside_core.txt`
(134 at the pin `fd312335`, 125 besides aggregators, 25,813 non-blank
lines, after the owner's decision of 2026-10-23 on the seeds, which
added `HIT/Interval` and exempted `Utf8` and `Utf8Minimal`). Each row is marked "closed-core decision 2026-10-23", which
[selecting-sources.md](../process/selecting-sources.md) orders after
section 31's rows. Rows whose modules no Quince file uses come first,
in dependency order; rows holding a module Quince imports (`imported`
in the list) come last, since their batch also switches the files that
import it. A module of a later row stays importable from the kernel
while the list marks it `imported`. A row's files go in the directory
its subject belongs to, and its batch first checks which statements a
Quince file already has, as the Coq-HoTT inventory did, and records
those as covered rather than proving them twice. Line counts are
non-blank lines at `fd312335`.

| Node | State | Sources |
| --- | --- | --- |
| Syllepsis: the syllepsis of 2-loops and its coherences, beyond the `eh`, `eh_V` that section 31's Eckmann–Hilton 3-loops (b) re-proves | present | Quince `SyntheticHomotopy/SyllepsisNatConcat`, `SyllepsisConcat`: `eh_V p (q @ r)` as the composite of `eh_V p q` and `eh_V p r`; adapted from Coq-HoTT `Homotopy/Syllepsis` (926; lines 1–528 in section 31's files), with its earlier Ltac1 `generalize_goal`; closed-core decision 2026-10-23 |
| Diagrams and limits (a): diagrams over a graph, diagram maps and equivalences, dependent diagrams, cocones and their functoriality, spans, parallel pairs, sequences; (b) split off 2026-10-23 | present | Quince `SyntheticHomotopy/Diagram`, `DiagramEquiv`, `DDiagram`, `Cocone`, `CoconeFunctor`, `DiagramShapes`; adapted from Coq-HoTT `Diagrams/` (`Diagram`, `DDiagram`, `Cocone`, `ParallelPair`, `Sequence`, `Span`); `Graph` is Combinatorics/Graph's `PreGraph`; closed-core decision 2026-10-23 |
| Diagrams and limits (b): cones, constant diagrams, limits, equalizers | absent | Coq-HoTT `Diagrams/` (`Cone`, `ConstantDiagram`), `Limits/Equalizer`, `Limit`, re-proved; needs (a); closed-core decision 2026-10-23 |
| Equivalences of relations, groupoid laws of equivalences, functorish maps, idempotents and their splitting | absent | Coq-HoTT `Equiv/Relational`, `EquivGroupoids`, `Functorish`, `Idempotents` (984), re-proved; closed-core decision 2026-10-23 |
| Colimits of diagrams: colimits and their universal property, coequalizers and pushouts as colimits, flattening, sequential colimits, quotients and choice | absent | Coq-HoTT `Colimits/` (`Colimit`, `CoeqUnivProp`, `Colimit_Coequalizer`, `Colimit_Pushout`, `Colimit_Flattening`, `Colimit_Pushout_Flattening`, `Colimit_Prod`, `Colimit_Sigma`, `Sequential`, `Quotient/Choice`; 2125), re-proved; needs Diagrams and limits (a) and (b); closed-core decision 2026-10-23 |
| Injective types, the Kan extension of type families, covering spaces, encode–decode | absent | Coq-HoTT `Homotopy/InjectiveTypes/` (`InjectiveTypes`, `InjectiveSigma`, `TypeFamKanExt`), `Homotopy/Cover`, `EncodeDecode` (959), re-proved; closed-core decision 2026-10-23 |
| Joins, their associativity and suspensions, the tri-join, smash products, wedges, cofibers | absent | Coq-HoTT `Homotopy/Join/` (`JoinAssoc`, `JoinSusp`, `TriJoin`), `Smash`, `Wedge`, `Cofiber` (2191; its definition and eliminators in `SyntheticHomotopy/Cofiber` since 2026-10-23), re-proved over the kernel's `Join/Core` until its row lands; closed-core decision 2026-10-23 |
| H-spaces: coherent and pointwise H-spaces, the moduli of H-structures, the circle as an H-space, the Cayley–Dickson construction, evaluation fibrations | absent | Coq-HoTT `Homotopy/HSpace/` (`Core`, `Coherent`, `Pointwise`, `Moduli`), `HSpaceS1`, `CayleyDickson`, `EvaluationFibration` (870), re-proved; needs Joins; closed-core decision 2026-10-23 |
| The interval as the suspension of the unit type: `interval_ind`, `interval_rec` and their computation rules, the points' rules judgmental and `seg`'s propositional, `contr_interval` | absent | Coq-HoTT `HIT/Interval` (37), re-proved as `Susp Unit` over the kernel's `Colimits/Pushout` (Coq-HoTT's `Susp` being that pushout); seeds decision 2026-10-23 (the private inductive leaves the seeds); closed-core decision 2026-10-23 |
| Metatheory: varieties of function extensionality and univalence and what implies them, impredicative propositional truncation, the naturals' metatheory | absent | Coq-HoTT `Metatheory/` (`Core`, `FunextVarieties`, `UnivalenceVarieties`, `UnivalenceImpliesFunext`, `IntervalImpliesFunext`, `TruncImpliesFunext`, `ImpredicativeTruncation`, `PropTrunc`, `Nat`; 1489), re-proved; closed-core decision 2026-10-23 |
| Binary integers and positive binary numbers, the free integers, loop powers over binary integers | absent | Coq-HoTT `Spaces/BinInt/` (`Core`, `Equiv`, `LoopExp`, `Spec`), `Spaces/Pos/` (`Core`, `Spec`), `Spaces/FreeInt` (1509), re-proved, against Quince's `Numbers/BinNat`; closed-core decision 2026-10-23 |
| Cantor space, the surreals' addition and negation, `BAut Bool` and `BAut` of Cantor space, the torus as two circles and its homotopy groups | absent | Coq-HoTT `Spaces/Cantor`, `No/Addition`, `No/Negation`, `BAut/Bool` (with `IncoherentIdempotent`), `BAut/Cantor`, `Torus/TorusEquivCircles`, `TorusHomotopy` (1263), re-proved; closed-core decision 2026-10-23 |
| Modalities: lex, open, closed, double-negation and topological modalities, nullification, meets, separated types, fracture squares, coreflective subuniverses, the identity modality | absent | Coq-HoTT `Modalities/` (`Lex`, `Open`, `Closed`, `Notnot`, `Topological`, `Nullification`, `Meet`, `Separated`, `Fracture`, `CoreflectiveSubuniverse`, `Identity`; 1642), re-proved; `Identity` imported; closed-core decision 2026-10-23 |
| HITs outside the core: the free integers as a quotient, set cones, epimorphisms and isomorphisms of sets, unique choice | absent | Coq-HoTT `HIT/FreeIntQuotient`, `SetCone`, `epi`, `iso`, `unique_choice` (337), re-proved; `unique_choice` imported; closed-core decision 2026-10-23 |
| Universes: universe levels, decidable propositions, rigid types, automorphisms, `BAut`, the object classifier, smallness | absent | Coq-HoTT `Universes/` (`UniverseLevel`, `DProp`, `Rigid`, `Automorphisms`, `BAut`, `ObjectClassifier`, `Smallness`; 1255), re-proved; `BAut`, `Smallness` imported; closed-core decision 2026-10-23 |
| Constant maps and truncations, projective types, excluded middle, spectra | absent | Coq-HoTT `Truncations/Constant`, `Projective`, `ExcludedMiddle`, `Spectra/Spectrum` (419), re-proved; all but `Spectrum` imported; closed-core decision 2026-10-23 |
| Pointed maps, fibres, sections, suspensions, truncations and modalities of pointed types | absent | Coq-HoTT `Pointed/` (`pMap`, `pFiber`, `pSect`, `pSusp`, `pTrunc`, `pModality`; 914), re-proved; `pMap`, `pTrunc` imported; `loop_susp_adjoint` at a pointified type is already SyntheticHomotopy/Bouquet's `equiv_bouquet_loops`; closed-core decision 2026-10-23 |
| Suspensions, the join, exact sequences and successor structures, the Blakers–Massey theorem, spheres | absent | Coq-HoTT `Homotopy/Suspension`, `Join/Core`, `ExactSequence`, `SuccessorStructure`, `BlakersMassey`, `Spaces/Spheres` (3060), re-proved; all but `Join/Core`, `BlakersMassey` imported (sections 9 and 31); may split; closed-core decision 2026-10-23 |
| Arithmetic of the naturals: arithmetic lemmas, division and remainders, factorials, binomial coefficients, paths | absent | Coq-HoTT `Spaces/Nat/` (`Arithmetic`, `Division`, `Factorial`, `Binomial`, `Paths`; 1713), re-proved, against Quince's `Numbers/Nat`; `Division`, `Factorial`, `Binomial` imported; closed-core decision 2026-10-23 |
| Finite types: `Fin`, induction on it, `Fin` and the naturals, finite sequences, finite types and their cardinality | absent | Coq-HoTT `Spaces/Finite/` (`Fin`, `FinInduction`, `FinNat`, `FinSeq`, `Finite`, `Tactics`), `Spaces/Card` (1603), re-proved; `Fin`, `FinNat`, `Finite`, `Card` imported; closed-core decision 2026-10-23 |
| Lists and sequences of naturals: lists, their paths and theory; sequences of naturals and their uniform structure | absent | Coq-HoTT `Spaces/List/` (`Core`, `Paths`, `Theory`), `Spaces/NatSeq/` (`Core`, `UStructure`; 1542), re-proved; all but `UStructure` imported; closed-core decision 2026-10-23 |
