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
| `Homotopy/HomotopyGroup`, `ClassifyingSpace` (with `ClassifyingSpace/Core`, `Maps`), `EMSpace`, `Hopf`, `PiSpheres`, `WhiteheadsPrinciple`, `Bouquet` | Re-prove | Homotopy groups and the spaces built from them carry Coq-HoTT's groups; Quince re-proves them onto its own (section 31 of the concept map; owner decision of 2026-10-22) |
| `Spaces` | Kernel | `Nat`, `Int`, `Finite`, the circle and spheres; arithmetic Quince builds on |
| `Classes`, `Algebra` | Re-prove | Set-level algebra and order; this is the hierarchy Quince owns |
| `Categories`, `WildCat` | Re-prove | Category theory lands in Quince's tower when the concept map reaches it |
| `Sets`, `Analysis`, `Misc` | Re-prove | Set-level mathematics |

The modules at the root of the library (`HFiber`, `Extensions`,
`Factorization`, `Idempotents`, `Projective`, `ExcludedMiddle`,
`EquivGroupoids`, `Functorish`, `Utf8`) are kernel too; the root
facades `Categories` and `WildCat` are not.

Since 2026-10-23 the line is drawn inside the kernel directories too: a
module outside the closed core of Coq-HoTT is re-proved
([below](#the-closed-core-owner-decision-of-2026-10-23)).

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

## The closed core (owner decision of 2026-10-23)

The owner's words: "if something is not used by a closed core of hott
let's reprove it and make this the policy, quince can confirm where the
line is". So the kernel is the closed core of Coq-HoTT, and a module of
a kernel directory that the core does not use is re-proved like the
directories above the line.

**Where the line falls.** The closed core is the smallest set of
Coq-HoTT modules closed under `Require` that contains every module of
`Basics`, `Types`, `Tactics` and `Axioms` (paths, equivalences, the
universe and axiom settings) and every module of a kernel directory
that declares a `Private Inductive` (a higher inductive type's trusted
encoding, which user code cannot declare again: `Truncations/Core`,
`Modalities/Localization`, `Colimits/GraphQuotient`, `HIT/Flattening`,
`V`, `quotient`, `Spaces/Circle`, `TwoSphere`, `No/Core`,
`Torus/Torus`). By the owner's decision of 2026-10-23 on the seeds,
`HIT/Interval` is not a seed, though it declares one: no core module
loads it, and it is re-proved as the suspension of the unit type
(section 32's interval row). `Utf8` is exempt from the rule, holding
only notations, and so is `Utf8Minimal`, which `Utf8` re-exports and
which holds only notations too: the two are neither core nor listed,
and a Quince file may import them. `scripts/kernel_core.py`
(`make kernel-core`, with the lists `EXCLUDED_SEEDS` and `EXEMPT`)
computes the core from the `rocq dep` graph of the Coq-HoTT installed
in the switch and writes the modules of the kernel directories outside
it to `scripts/kernel_outside_core.txt`, with their non-blank lines and
Quince's use; rerun it after a new pin. At the pin `fd312335`
(computed 2026-10-23, after the seed decision): 221 modules in the
kernel directories, 54,315 non-blank lines; 85 in the core; 2 exempt;
134 outside, 125 besides the nine aggregators of `Require Export`
lines, 25,813 lines. Of the 134, 26 were imported by a Quince file, 11
only loaded by a kernel module Quince imports, and 97 unused; the
list's third column is kept current as rows switch their importers
(`Homotopy/SuccessorStructure`, switched by section 32's Suspensions
(b4b1), is now only loaded).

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

## Migration

On 2026-10-16, thirty-five files import from `Classes` (a grep of
`From HoTT` lines), almost all for
`canonical_names` (the operation classes `Le`, `Plus`, `Mult`, and their
notations) and a few for `orders`, `abstract_algebra`, `rings`,
`naturals`, `integers`, `premetric`, and the constructions
`natpair_integers` and `field_of_fractions`. The migration order:

1. Define Quince's operation classes and notations
   (`theories/Hierarchy/`), matching `canonical_names` where the names
   are good, so the thirty-odd files that only want notation switch by
   changing one import line. Landed 2026-10-17: `Hierarchy/Operations.v`
   and `Notations.v`, with thirty-one files switched;
   `Combinatorics/EquivRelClosure.v` followed the same day once
   `Hierarchy/Orders.v` defined `IsEquivRel`. The three files of
   `Reals/Construction/` remained until step 3.
2. Move the ordered-field interface in `Reals/` onto the Quince tower.
   Landed 2026-10-17: `Reals/Axioms.v` has one structure axiom,
   `IsArchimedeanField R` of `Hierarchy/OrderedRing.v`, and projects
   the named laws from it.
3. Re-prove the integer and fraction-field constructions that
   `Reals/Construction/` uses. Landed 2026-10-17: `Numbers/Int`,
   `IntOrder`, `Rationals`, `RationalsRing`, `RationalsField`,
   `RationalsOrder` and `RationalsOrderedField` give the integers and
   the rationals as a decidable ordered field on the kernel's `Int` and
   `Colimits.Quotient`; `Reals/Construction/` was retired the same day
   with nothing imported from it.

The standards script rejects every `From HoTT` import outside the
kernel directories; no file in `theories/` has one.

## Why

A library that imports its algebra from one place and defines more of
it in another has two hierarchies by construction. The only way to have
one is to own it. The kernel is excluded from this rule because it is
not mathematics a user library can own: private inductive types and the
universe machinery are the prover's, and re-implementing them would
mean forking Coq-HoTT rather than building a library on it.

**Checked by:** the Stdlib allow-list in `scripts/check_standards.py`
limits Stdlib imports; the kernel-line check in the same script rejects
every dependency on Coq-HoTT outside the kernel directories (an error
since 2026-10-17, when `Reals/Construction/` was retired). Since
2026-10-20 it reads the dependencies dune resolved, so it sees every
`Require`, including continuation lines, and needs a build first.
Since 2026-10-22 it also rejects the re-proved modules of `Homotopy`,
listed as `REPROVE_MODULES` beside `KERNEL_MODULES`.
