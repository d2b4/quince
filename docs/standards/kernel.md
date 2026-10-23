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
