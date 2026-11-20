# Kernel boundary

**Quince imports a fixed lower part of Coq-HoTT and re-proves the
rest.** The imported part is the kernel: the modules that cannot be
re-proved in user code because they need private inductive types or the
universe settings, plus the basic homotopy theory built directly on
them. Everything above the line is mathematics Quince defines in its own
hierarchy, per [hierarchy.md](hierarchy.md), even where Coq-HoTT has a
version.

## The line

| Coq-HoTT directory | Status | Reason |
| --- | --- | --- |
| `Basics`, `Types`, `Tactics`, `Axioms`, `Metatheory` | Kernel | Paths, equivalences, universe settings, the axioms as typeclasses |
| `Truncations`, `HIT`, `Colimits`, `Limits`, `Diagrams`, `Modalities`, `Cubical` | Kernel | Higher inductive types and what is built on their private inductives |
| `Universes`, `Equiv`, `Pointed`, `Homotopy`, `Spectra` | Kernel | Synthetic homotopy theory built directly on the higher inductive types (`Homotopy` except the modules of the next row) |
| `Homotopy/HomotopyGroup`, `ClassifyingSpace` (with `ClassifyingSpace/Core`, `Maps`), `EMSpace`, `Hopf`, `PiSpheres`, `WhiteheadsPrinciple`, `Bouquet` | Re-prove | Homotopy groups and the spaces built from them carry Coq-HoTT's groups; Quince re-proves them onto its own (section 31 of the concept map; owner, 2026-10-22) |
| `Spaces` | Kernel | `Nat`, `Int`, `Finite`, the circle and spheres; arithmetic Quince builds on |
| `Classes`, `Algebra` | Re-prove | Set-level algebra and order; this is the hierarchy Quince owns |
| `Categories`, `WildCat` | Re-prove | Category theory lands in Quince's tower when the concept map reaches it |
| `Sets`, `Analysis`, `Misc` | Re-prove | Set-level mathematics |

The modules at the root of the library (`HFiber`, `Extensions`,
`Factorization`, `Idempotents`, `Projective`, `ExcludedMiddle`,
`EquivGroupoids`, `Functorish`, `Utf8`) are kernel too; the root
facades `Categories` and `WildCat` are not.

The line is drawn inside the kernel directories too: a module outside
the closed core of Coq-HoTT is re-proved
([below](#the-closed-core)).

A Quince file imports only from kernel directories. A kernel module may
load re-prove directories internally (for example `Pointed` loads
`WildCat`, and `Spaces/Torus/TorusHomotopy` loads `HomotopyGroup`); that is Coq-HoTT's business and does not make the loaded
names part of Quince's interface. A Quince file never names a
declaration from a re-prove directory.

## What re-proving a Coq-HoTT module means

The content is translated onto Quince's hierarchy, not copied. The
ledger row records the Coq-HoTT module as the source, with a port kind
from the ledger's legend (`mechanical`, `adapted` or `reproved`, which
describe the proof), and a note beginning `restated:` when the
statement changed shape to fit the tower. Where Coq-HoTT's proof is better
than another source's, Quince keeps Coq-HoTT's and says so in the row.

## The closed core

The owner's words (2026-10-23): "if something is not used by a closed
core of hott let's reprove it and make this the policy, quince can
confirm where the line is". So the kernel is the closed core of
Coq-HoTT, and a module of a kernel directory that the core does not use
is re-proved like the directories above the line.

**Where the line falls.** The closed core is the smallest set of
Coq-HoTT modules closed under `Require` that contains every module of
`Basics`, `Types`, `Tactics` and `Axioms` (paths, equivalences, the
universe and axiom settings) and every module of a kernel directory
that declares a `Private Inductive` (a higher inductive type's trusted
encoding, which user code cannot declare again: `Truncations/Core`,
`Modalities/Localization`, `Colimits/GraphQuotient`, `HIT/Flattening`,
`V`, `quotient`, `Spaces/Circle`, `TwoSphere`, `No/Core`,
`Torus/Torus`). `HIT/Interval` is not a seed, though it declares one
(owner, 2026-10-23): no core module
loads it, and it is re-proved as the suspension of the unit type
(section 32's interval row). `Utf8` is exempt from the rule, holding
only notations, and so is `Utf8Minimal`, which `Utf8` re-exports and
which holds only notations too: the two are neither core nor listed,
and a Quince file may import them. `scripts/kernel_core.py`
(`make kernel-core`, with the lists `EXCLUDED_SEEDS` and `EXEMPT`)
computes the core from the `rocq dep` graph of the Coq-HoTT installed
in the switch and writes the modules of the kernel directories outside
it to `scripts/kernel_outside_core.txt`, with their non-blank lines and
Quince's use; rerun it after a new pin, and read the counts from its
output. The list's third column is kept current as rows switch their
importers.

The core loads some modules of re-prove directories (`Pointed/Core`
loads `WildCat`); as before, that is Coq-HoTT's business and does not
make their names part of Quince's interface.

**What moves.** Each module outside the core is re-proved onto the
tower, as rows of section 32 of the concept map
([32-coq-hott-outside-core.md](../concept-map/32-coq-hott-outside-core.md)),
ordered after section 31's rows, by their own dependencies, with the
modules Quince already imports last, since re-proving those means
switching the files that import them. Until a row lands, its modules
stay importable only where the list marks them `imported`.

**Checked by:** `scripts/check_standards.py` reads the list and rejects
a dependency on a listed module that is not marked `imported`, and a
module marked `imported` that no file imports any longer (test case
`kernel-outside-core`).

## Why

A library that imports its algebra from one place and defines more of
it in another has two hierarchies by construction. The only way to have
one is to own it. The kernel is excluded from this rule because it is
not mathematics a user library can own: private inductive types and the
universe machinery are the prover's, and re-implementing them would
mean forking Coq-HoTT rather than building a library on it.

**Checked by:** `scripts/check_standards.py` rejects every Stdlib
import, and its kernel-line check rejects every dependency on Coq-HoTT
outside the kernel directories. It reads the dependencies dune
resolved, so it sees every `Require`, including continuation lines, and
needs a build first. It also rejects the re-proved modules of
`Homotopy`, listed as `REPROVE_MODULES` beside `KERNEL_MODULES`.
