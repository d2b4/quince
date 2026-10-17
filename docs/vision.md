# Vision

Quince is one coherent library of univalent mathematics in Rocq, built
by re-proving the best existing formalizations into a single hierarchy,
with every theorem's assumptions audited and its provenance recorded.
It aims to surpass each of its sources on coherence, on trust, and on
the completeness of its record, not on raw size.

## Why re-prove instead of import

The existing univalent libraries each hold something the others lack
and each carry a flaw the others avoid. Coq-HoTT has the sound kernel
(universe polymorphism, higher inductive types, axioms tracked as
hypotheses) and synthetic homotopy theory, but its set-level mathematics
is thin and split across three partly overlapping hierarchies. UniMath
has breadth in category theory, algebra, and constructive reals, but
builds on `-type-in-type`, has no higher inductive types, and repeats
several notions in parallel developments. TypeTopology and agda-unimath
are better organized than either but live in Agda. No library in Rocq
combines a sound kernel, univalence, set-level breadth, and one
organization. That empty intersection is where Quince stands. The literature behind
this assessment is reviewed in [literature.md](literature.md).

Importing would inherit the sources' incoherence. Re-proving onto one
hierarchy is the only way to get one library, and it is the work that
agents do well: faithful translation, comparison of alternatives, and
relentless uniformity.

The bet is on the substrate, not on the reasoner. Homotopy type theory
does not make an agent prove better; what it offers a library that
agents grow is that sameness is enforced by the type theory (equivalent
structures are equal, so one theorem serves every presentation), proofs
carry programs an agent can run, and transport replaces re-proving.
Those are the properties that keep an agent-built library from decaying
into duplicates. The evidence that agents can build in this foundation
at all is recent and direct: a coding agent formalized a homotopy group
calculation in agda-unimath in three weeks with no human-written code,
and its authors credit the libraries it could read. Section 10 of the
[literature review](literature.md) has the reference.

## What surpassing means

Quince commits to four properties. Each is measurable, and each is one
that no source library has in full.

1. **One hierarchy.** Every mathematical structure is defined exactly
   once, in one style, as a refinement of one tower that runs from the
   kernel up. There are no parallel developments of the same notion.
   The rule is [standards/hierarchy.md](standards/hierarchy.md).
2. **Audited assumptions.** Every theorem's assumption set (function
   extensionality, univalence, propositional resizing, excluded middle,
   choice, the ordered-field axioms) is explicit at the statement,
   reproducible with `Print Assumptions`, and published in a generated
   table. Coq-HoTT tracks axioms but publishes no map; UniMath cannot
   audit at all.
3. **Provenance as content.** Every result names the sources it was
   proved from, and where two sources prove the same thing, Quince
   records the comparison and which proof it kept. The library is both
   the merged canonical copy and a map of the formal literature. The
   record is `sources/ledger.md`.
4. **Computational content.** Definitions compute. Data ends in
   `Defined`, propositions in `Qed`, and every definition carries an
   example that reduces. The library is usable for extraction and for
   applied work, not only for checking.

## Large, efficient, flexible, coherent

The four words the library is measured by, and which commitment carries
each:

- **Large** means the concept map, not the file count. The map is
  written ahead of the content and coverage is counted against it.
- **Efficient** means build cost stays flat as the tree grows: opaque
  proofs for propositions, acyclic layers so `make -j` scales, a
  per-file time budget, and no instance chains whose resolution cost
  depends on unrelated imports. Commitment 4 and `standards/portability.md`.
- **Flexible** means a theorem proved once applies everywhere it
  should: unbundled classes over an explicit carrier, so a result about
  `IsLattice A` reaches every lattice-shaped thing in the tree, and
  transport along equivalences for the rest. Commitment 1.
- **Coherent** means one definition per concept, one tower, one record
  of where everything came from. Commitments 1 and 3.

Two further properties are methods rather than commitments: agent-native
uniformity (a concrete example for every definition, canonical statement
forms, a machine-readable index, and a continuous coherence pass that
refactors toward the hierarchy), and reach into applied mathematics
(probability, statistics, optimization), which is the long-run direction
the library grows toward and which no univalent library serves today.

## The trusted kernel

Quince does not re-prove everything. Higher inductive types need
Coq-HoTT's private-inductive construction and the universe machinery
needs its settings, so a fixed lower part of Coq-HoTT is imported and
trusted. Everything above that line is Quince's to re-prove into its own
hierarchy. The line is drawn in [standards/kernel.md](standards/kernel.md);
the standards script will reject imports from above it once the current
files are migrated.

## How work is chosen

The library's table of contents is written before its content. The
[concept map](concept-map.md) lists the subjects Quince intends to cover,
the state of each, and the sources each draws on. Work is a gap in the
map, never a source. A source is reference material for a gap. This
replaces selecting by source, which rewards whatever is cheapest to
translate next; the process is [process/selecting-sources.md](process/selecting-sources.md).

## Measures of progress

A session has made progress when one of these numbers moved, and not
otherwise:

| Measure | Method |
| --- | --- |
| Concept-map coverage | Nodes marked present, over nodes listed |
| Single definitions | Structures with exactly one definition in the tree, over structures; the target is all of them |
| Assumption audit coverage | Theorems whose `Print Assumptions` output is in the generated table |
| Computing examples | Definitions with an `Example` that reduces, over definitions |
| Build cost | Seconds per file and per subject under `make -j`, against the budget in `standards/portability.md` |

Files landed is not a measure. It is what the first day of automated
work optimized, and it produced forty files of order theory (the
OrderTheory files added on 2026-10-16, per the batch log in `GOAL.md`)
against a lattice definition the hierarchy rule retires.

## Non-goals

- Being a drop-in replacement for Coq-HoTT or UniMath. Quince shares
  the kernel with Coq-HoTT and nothing else; results do not transfer
  back.
- Classical mathematics by default. Excluded middle and choice are
  hypotheses, named where used, never global.
- Tactic engineering beyond what the ring and field bridge needs. A
  decision procedure for the ordered field is a gap in the map, not a
  side project.

## Status on 2026-10-16

The library holds about ninety files (`find theories -name '*.v'` on
2026-10-16): an axiomatic Archimedean ordered
field, twenty-seven statistics theorems, and a large order-theory
development translated from UniMath, including DCPOs, bases, Scott
topology, and fixpoint theorems. The order-theory development is sound
content, but its lattice layer duplicates a structure the hierarchy rule
says to define once, and its monotone maps keep the source's sigma-type
packaging. The first coherence pass is to refound those on the hierarchy
standard. The concept map records both as gaps.
